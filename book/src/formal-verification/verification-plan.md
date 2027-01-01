# Formalizing the Hinoki Verifier, Recovery Circuits, and Ledger Security

This chapter sketches a rough plan for a Lean 4 formalization of the Hinoki verifier; the recovery
circuits from each shielded pool; and the high-level ledger security properties: Multi-pool
Balance Integrity, Spend Authority, and Spendability. It follows the approach taken for
[Ironwood](https://github.com/zcash/ironwood), and gives the targets and a checklist.
It is a rough plan to agree on before work starts, not a schedule.

## Sources

The plan is drawn from the three pull requests below, from the formal-verification conventions of
[zcash/ironwood](https://github.com/zcash/ironwood), and from the Lean scaffold already in this
repository.

| Component        | Pull request                                                    | Branch                   |
| ---------------- | --------------------------------------------------------------- | ------------------------ |
| Hinoki backend   | [zcash/halo2#1021](https://github.com/zcash/halo2/pull/1021)    | `bitz-backend`           |
| Recovery gadgets | [zcash/halo2#1019](https://github.com/zcash/halo2/pull/1019)    | `complete-addition-chip` |
| Recovery circuit | [zcash/orchard#605](https://github.com/zcash/orchard/pull/605)  | `ironwood-recovery`      |

### Hinoki in zakura-core/common

The S1 verifier in zakura-core/common at
[a71b2fe4](https://github.com/zakura-core/common/tree/a71b2fe4381f7d80ca62083b8b0bb8b1fc1c08a6/crates/hinoki)
has a separate Lean entry point, `PQZcash.Hinoki.Common.verify`. It takes a compiled key,
public inputs, proof bytes and an optional first-level fold raise (zero by default).
The caller supplies a trusted key. The S1 loader sets `Relation.upperLimbs` after reading
the circuit. For gate degree at most 256, a 16-byte sample contributes 126 bits to the
Pallas gate coordinate. The concrete verifier uses BLAKE2s and BLAKE2Xs. It passes the
digest of the completed BitZ exchange to ring switch.

The fixed layout in [common#1431](https://github.com/zakura-core/common/pull/1431)
puts the binding evaluations immediately after the root. The decoder fixes the old seed
slot of the shared arithmetic record to zero. No seed appears on the wire. The first
3,072 words include 1,280 reserved pads and 112 groups of 15 homes and one independent
pad each. Before final-fold block 88, each group of 16 masked words shares a pad.
Starting at block 88, each final-fold block shares a pad. `Common.Fixed.group_home`
and `Common.Fixed.home_injective` establish that different groups use distinct,
in-range homes.
`Common.dot_extend` proves that extending weights preserves the unmasked claim.

The opening rejects a zero challenge at any first-level fold. The first tree uses
unsalted leaves and the second uses salted leaves. The final message omits its trailing
zero words. The policy derives the fold work and sample counts from each level's
occupied dimension. An explicit raise must fit within the first level's existing query
budget. It enters both the v3 key digest and the binding and opening transcripts.

`Common.of_verify` establishes the shape and canonical encoding of an accepted proof.
`Common.of_opening` shows that the opening authenticated both trees, checked the final
equation and consumed all remaining bytes. `Common.relation_of_verify` recovers the BitZ
layout and ring-switch setup and proves the length of the padded final message. It assumes
the key's indices are in range and its products, selection equations and slots pass the
key checks.

Under those key checks, `Common.extract_of_verify` gives a message computed from the proof
and the verifier's query log. It satisfies the compiled equations and binary constraints
unless a Merkle collision or an exceptional challenge occurs. The straight-line extractor
uses the original classical random-oracle log, including the verifier's two binding queries.
It reads the unsalted leaves of the first tree, decodes the lanes, checks both binding
evaluations and discards the zero suffix before unmasking. It never rewinds the prover
or asks a fresh query.

`Common.Accepted.header_fixes_claim` proves that the compact transcript fixes the dense
weights. The proof uses the point, the 128 coefficients of the bit-linear map and the mask
weights. The list bound covers the full padded code. Each round uses the actual S1 sample
count and work factor. Lean checks the following profiles in `Common.compact_error_bound`
and `Common.default_error_bound`.

| Data words | First tree queries | Second tree queries | Opening rounds |
| ---------: | -----------------: | ------------------: | -------------: |
|     29,076 |                 37 |                  28 |             27 |
|     33,427 |                 39 |                  34 |             30 |

The checked upper bounds per round, including work, are $2^{-125}$ for the first
profile and $2^{-128}$ for the second. The proof uses the full padded code for
its list and agreement estimates, even when the final message omits trailing zeros.

**Correlated agreement.** The shorter sampling schedule uses the Johnson-regime bound
of [DKT26](https://eprint.iacr.org/2026/2056). For a code of length $n$ and dimension
$2 \le k < n$, put $D = k - 1$ and let $a$ be the required number of agreeing rows.
When [the integer search](https://github.com/zakura-core/common/blob/a71b2fe4381f7d80ca62083b8b0bb8b1fc1c08a6/crates/hinoki/src/pcs/beep/mod.rs)
succeeds, Lean proves that it found $m \ge 3$ with $(2m+1)^2 Dn \le (2ma)^2$.
Taking the slack to be $\sqrt{D/n}/(2m)$ lets `Common.dkt26_interleaved` apply
ArkLib's [exact agreement theorem](https://github.com/Verified-zkEVM/ArkLib/blob/59e5b779beff22f833a19c6bf2097f7d3e82e875/ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/Johnson/Agreement.lean)
and [interleaving theorem](https://github.com/Verified-zkEVM/ArkLib/blob/59e5b779beff22f833a19c6bf2097f7d3e82e875/ArkLib/Data/CodingTheory/ReedSolomon/Interleaved/PowerAgreement.lean).
One exceptional set of at most $\lceil n^2(2m+1)^3/(3D)\rceil + 1$ challenges covers
all lanes and all candidate polynomials for a given pair of input words.

Outside that set, whenever a folded codeword agrees on at least $a$ rows, both input
words agree with codewords on those same rows. `Common.support_of_ranges` reconstructs
the two messages in the encoder's novel basis using the full padded dimension. It
proves `Common.ExceptionalSupport` for every policy passing the range checks. For
levels without explicit slack or a successful integer search, the bound uses the
field cardinality. `Common.ExceptionalSupport.points` then bounds the number of
exceptional tuples of out-of-domain samples.

The only direct ArkLib imports are in `Common.JohnsonAgreement`. Lake pins
the dependency to `59e5b779`. ArkLib supplies the scalar and interleaving proofs.
The integer search, the conversion of its certificate to the Johnson bound,
the substitution $f=u$, $g=v-u$ for the line $f+zg$, and the application to the
Hinoki encoder are local. The scalar theorem allows a single exceptional set
chosen before the candidate polynomial. Interleaving preserves its size bound.

**DEEP sampling in the payment schedules.** `Common.payment_two_deep_bound` and
`Common.payment_five_deep_bound` prove that a fresh uniform tuple of DEEP
points leaves too many consistent challenges with probability at most
$2^{-138}$ for 2×2 and $2^{-185}$ for 5×5. These bounds hold for every
state before each fold, even if the prover chooses evaluations after seeing
the points. They cover sampling alone, before accounting for oracle queries.

`Common.payment_two_deep` and `Common.payment_five_deep` also check the
128-bit sampling inequality used for
[parameter selection](https://github.com/zakura-core/common/pull/1476) on the
occupied dimensions with the lossless agreement increase. The table gives
the separate bounds used in the end-to-end proof, which retains the full
padded dimension and the original agreement threshold. Each entry $b$ in
the last column means the proved upper bound lies in $(2^{-(b+1)},2^{-b}]$.

| Payment (data words) | Level | Fold work bits | Samples by fold | Proved bits by fold |
| --- | ---: | ---: | --- | --- |
| 2×2 (60,599) | 1 | 14 | 3, 3, 3, 3 | 190, 193, 196, 199 |
| 2×2 (60,599) | 2 | 13 | 3, 3, 2, 2 | 251, 254, 138, 140 |
| 5×5 (97,792) | 1 | 14 | 3, 3, 3, 3 | 185, 188, 191, 194 |
| 5×5 (97,792) | 2 | 12 | 3, 3, 3, 3 | 247, 250, 253, 256 |

**Counting exceptional tuples.** Put $T=n-a+2$. A tuple is exceptional if
some choice of evaluations leaves at least $T$ challenges consistent with
pretenders. On any line of messages with pretenders at more than $n/2$
challenges, both endpoints must agree with their respective received words
on at least $a-1$ common rows. Otherwise each challenge would need at least
two additional rows, and distinct challenges cannot use the same additional
row. Let $L'$ be the Johnson list bound at $a-1$. This gives at most
$(L')^2$ possible endpoint pairs. If the endpoints evaluate to the prover's
claims, at most $T-1$ challenges can have a pretender on that line. At
least one consistent pretender must then lie off the line, and its nonzero
difference from the line vanishes at the sampled points.

Let $P$ be the exceptional challenge bound times the list bound at $a$.
For $u$ samples and folded message length $2^\ell$, a nonzero difference
vanishes on at most $E=(2^\ell-1)^u$ tuples. `Coding.card_le_of_close_lists`
counts the endpoint pairs and the off-line pretender separately from the
remaining tuples, for which any consistent line has at most $\lfloor n/2\rfloor$
pretender challenges. Counting triples in the latter case gives a combined
upper bound of

$$
(L')^2 P E +
\left\lfloor \frac{P^3 E}{T(T-1)(T-\lfloor n/2\rfloor)} \right\rfloor.
$$

`Setting.pointBound` takes the smaller of this count and the original
$\lfloor P^3 E/(T-1)^2\rfloor$ when $(a-1)^2 > n(k-1)$ and
$T>\lfloor n/2\rfloor$. Otherwise it keeps the original count.

`Common.History.reads_parse` recovers the earlier messages from the history at each opening
challenge. `Common.Accepted.exchange_hit` relates every exceptional opening challenge to a
test on the oracle log or a Merkle or work exception. `Common.Accepted.stable` proves that
the arithmetic stages read the same message as the extractor outside the first tree's
exceptional events. The proofs account for asking both binding queries before using a
commitment. The extractor still uses the original log.

**Adaptive oracle queries.** Each BEEP round has its own error bound, including
its work factor. The two row tests use their respective probabilities of sampling
without replacement. There is no fixed allocation of a sampling budget between
the levels. The prover can choose its next query after seeing all previous answers.

`Common.Trace.nonceCount` locates a round by counting eight-byte nonces after the
opening header. The binding context and the 32-byte second root identify the two
blocks that start without a nonce. Outside the separately bounded digest events,
`Common.Touch.unique` shows that a sample or a work query identifies a single
block. `Schedule.slot_queries` proves that each row test has a block to itself.
`Schedule.slot_points` puts each batch and its following DEEP points in the
same block, so the proof adds their rates. It takes the maximum across distinct
blocks. This argument uses no independence assumption.

`Common.routedWay_charged` bounds each test's contribution when a fresh query
first touches its block. `Common.routed_prob_le` bounds the probability of any
opening hit by the query count times the largest block rate.
`Common.Schedule.openingRate_le_sum` compares this rate with the previous sum.
The table gives upper bounds in bits per query, before multiplying by the query
limit or adding digest events. Lean checks both schedules with
`Common.payment_two_opening_bound` and `Common.payment_five_opening_bound`.

| Payment | First row test | Second row test | Sum of all round rates | Largest block rate |
| --- | ---: | ---: | ---: | ---: |
| 2×2 | 128 | 129 | 121 | 124 |
| 5×5 | 122 | 125 | 119 | 122 |

These use the same row counts, work factors and padded-code estimates as the
individual round proofs. The DEEP sampling exponents above apply only to the
point tests. In particular, the first row test limits the 5×5 opening bound.

The S1 proof accounts for every modulus that passes the BitZ primality test, including
possible composites. If the integer equation fails, each of the three moduli must divide
the same nonzero difference of absolute value below $2^{280}$. That difference is fixed
before sampling. `Bitz.Fingerprint.count` proves that at most 32,373 divisors of such a
difference can pass the test in the interval $[2^{63},2^{64})$.

For each base, all prime factors of a passing modulus agree on the step where Miller–Rabin
reaches 1 or −1. This groups the prime factors of the difference by their seven steps.
The kernel checks the contribution of factors below 8,192, including the exclusion of
repeated small factors. A passing divisor uses at most six factors from a single group,
counted with multiplicity. Within a group no two different divisors in the interval
divide one another, so their sets of factor positions form an antichain.

The integer base-two logarithms of the group products sum to less than 280. A group
needs a logarithm of at least 63 to contribute a divisor. If every logarithm is below
217, the Lubell–Yamamoto–Meshalkin inequality gives at most 90 divisors per unit of
logarithm, hence fewer than 25,200 in all. Otherwise only one group can contribute.
For that group, `Bitz.Fingerprint.count_branches` splits the count according to
whether each possible small prime is used. Including a prime reduces the remaining
product limit. All remaining factors are at least 8,192, so the limit bounds the
number of factors in each set. Applying the antichain inequality separately in
each branch gives the 32,373 upper bound. The proof makes no claim that this
many passing divisors can occur.

Every prime in the interval passes the test. The proved lower bound on their count
gives a probability of at least $1/50$ of taking a fresh candidate even after excluding
the two earlier moduli. `Common.samples_le` accounts for retries, giving a term of
$(50 \cdot 32373 / 2^{62})^3$ for the three moduli together. This replaces the
four-prime count that relies on `Bitz.BasesSuffice` in the Halo 2 proof. The general
claim that the seven bases suffice remains unproved in this repository.

`Common.soundness_prob_le` bounds the probability of accepting a false statement.
`Common.extract_prob_le` gives the same bound for accepting without extracting a satisfying
message. Both include Pallas, bit sumcheck, BitZ, ring switch and the opening. The prover
can choose the statement and proof adaptively. The bounds assume ideal random oracles
on logical transcript queries, the key checks, a domain shorter than $2^{64}$ bytes
and work factors of at most 64 bits. The deterministic extraction theorem applies
to the concrete BLAKE2s and BLAKE2Xs tables.

**Extraction work.** `Common.Decode.select` uses CompPoly's Guruswami–Sudan
decoder and ArkLib's correctness theorem. It decodes one lane at a time at the
first tree's full padded agreement threshold. After each join it keeps distinct
prefixes that agree on enough rows in common. For Johnson list bound $L$, each
join examines at most $(L+1)L$ pairs. Lean proves that every eligible message
survives and that the decoder makes exactly the same choice as the exhaustive
specification, even if the two evaluations admit several messages
(`Common.Decode.select_eq`).

`Common.Decode.straightLine` returns the recovered message and the work charged
to one run of the extractor. For a prepared verification key, `straightLine_eq`
proves that the answer agrees with `Common.extract` on every proof and log,
including malformed proofs. `straightLine_bound` proves a polynomial bound in
the expanded code and layout sizes, proof length and log volume. The model
charges for parsing, reading the log, decoding, basis conversion, joining and
checking candidates, both binding evaluations and unmasking.

**Decoder costs.** `Common.Decode.packedBackend_bound` discharges the generic
`BackendBound` hypothesis in this weighted arithmetic model. The proof accounts
for work done before the decoder filters the candidates.

- Dense interpolation uses the actual matrix dimensions, pivot count and free
  column count. `Dense.solve_bound` bounds the elimination charge for $r$ rows
  and $c$ columns by $(r+c+1)^3$.
- In the Roth–Ruckenstein search, the decoder branches once per distinct field
  root. The next equation's degree is at most the multiplicity of that root.
  Counting a constant equation as one visit, the sum of child weights is at
  most the parent weight (`RR.sum_mass`). For interpolation degree bound $D$
  and message dimension $k>1$, `visits_le` bounds all visits, including failed
  branches, by $(k+1)\max(1,\lfloor D/(k-1)\rfloor)$. The $X$ degree grows by
  at most the $Y$ degree per step.
- Shoup's field-root routine partitions factors by 128 binary trace coordinates.
  At each split the two gcds are coprime and their product divides the parent.
  For a nonconstant equation of degree $d$, the splitter performs at most
  $128d$ factor refinements (`Split.field_bound`).

`Common.Decode.straightLine_extract_prob_le` uses the soundness theorem's
global query budget. With at most $Q$ queries and maximum log entry size $B$,
the log volume is at most $QB$. Repeated queries reuse the same entry. The
model counts payload bytes and the bit length of block counters. The checked
probability bound covers either exceeding the polynomial work budget or
accepting without extracting a satisfying message.

The theorem covers online extraction with the expanded verification parameters
available. It assigns arithmetic costs to primitive operations such as matrix
entry construction and polynomial gcds. Key preparation and the cost of
implementing those operations in machine instructions lie outside the model.

The dense decoder is impractical at production sizes. `Fixtures/DecoderSizes.lean`
checks the dimensions and visit limits per lane without allocating the matrices.

| S1 schedule | Multiplicity | Rows | Columns | Maximum search visits |
|---|---:|---:|---:|---:|
| 2×2 JoinSplit | 820 | 88,240,291,840 | 88,253,885,850 | 26,892,708 |
| 5×5 JoinSplit | 911 | 217,797,623,808 | 217,827,776,166 | 59,743,356 |
| KeySwitch authorization | 257 | 271,589,376 | 271,859,244 | 528,903 |
| KeySwitch validity or Orchard recovery | 911 | 217,797,623,808 | 217,827,776,166 | 59,743,356 |

Run `lake env lean --run PQZcash/Hinoki/Fixtures/Decoder.lean` to compare
metered and unmetered decoding with five of eight rows correct and check
rejection of altered binding values. Run
`lake env lean --run PQZcash/Hinoki/Fixtures/DecoderBranches.lean` to check
the visit counts for a repeated root and a dead branch.

**Transcript bytes.** `Common.Wire.input_inj` recovers the domain, complete
entries and pending sample length from an S1 hash input with valid lengths.
`Wire.labelled_soundness_prob_le` transfers the checked soundness bound to a
single ideal transcript byte oracle with the S1 domain labels and logical
payloads. The prover can ask arbitrary bytes. More generally,
`Wire.byte_soundness_prob_le` works for any fixed encoding injective on the
verifier addresses reachable from the prover's possible submissions.

`Wire.opening_fixes_claim` recovers the dense opening claim from equal grouped
opening inputs of two accepted runs, with vector counts that fit in 64 bits.
`Wire.opening_input_inj` also recovers the suffix if its tags and widths agree.
`Wire.of_reductionDigest` identifies the bytes hashed on a successful BitZ
recomputation. `Wire.ring_input_inj` recovers the logical ring-switch history
for successful exchanges under common tables, with valid lengths and suffix
entries shorter than the 2,048-byte trace frame, outside a digest collision.

Both handoff digest lookups must be in the ideal oracle log.
`Wire.handoff_risk_prob_le` bounds a collision enabling two distinct reduction
streams to share a ring-switch input, or a query using a digest before its
first lookup. For $Q$ total calls including $q$ transcript calls the combined
bound is $(\binom{Q}{2}+\binom{q}{2})/2^{256}$. This is a separate log bound.
The numerical checker below still concerns logical queries. A complete raw
S1 game reduction must establish the framing conditions along verifier runs,
simulate the digest-dependent lookup order, and account for the 16-byte
Pallas answers. The fixed encoding theorem alone does not do that.

For a trusted key, `Common.keyBits? key Q` computes the exponent $b$ for a bound of
$2^{-b}$. The natural number $Q$ limits the combined prover and verifier oracle calls
in the game. The BEEP row counts are fixed by the key and stay the same as $Q$ varies.
`Common.checkKey key bits Q` checks a requested exponent, with $Q = 2^{64}$ by default.
`Common.checkKey_of_keyBits` proves that the returned exponent passes this check.
`Common.checkKey_of_le` proves that the same exponent passes at any lower query limit.
Given a successful check and a proof that the game stays within $Q$ calls,
`Common.soundness_budget_prob_le` and `Common.extract_budget_prob_le` give the
corresponding bounds on the two failure probabilities.

The reduction adds at most two binding queries per transcript call. These extra
queries all use the witness binding context. `Common.shared_prob_le` charges
the original $Q$ calls at the largest of four rates, for the circuit proof,
BitZ, ring switch and the BEEP opening. Pallas and the fp64 bit sumcheck share
the circuit transcript, so their rates add inside that context. BitZ uses
the separate product-tree bounds for rounds, joins and the last block.

`Common.worked_breaks` connects the Pallas gate rounds, projection and final
batch of forms to their 10-bit work checks. The first query touching the
work hash or the following challenge fixes the log used to read the message.
`Common.workedPallas_stage` bounds the joint event by the field-sample bound
times $2^{-10}$. A guessed work seed or a digest collision is already covered
by the pair events. The other five Pallas classes receive no work factor.

The checker rounds individual terms up in units of $2^{-256}$. Let $u$ be the
largest of the four rates in these units and $v$ the witness binding rate.
Only binding and the 36 digest events use the enlarged log of at most $n=3Q$
calls. The resulting bound is

$$
\frac{Q u + n v + 36\binom{n}{2}}{2^{256}}.
$$

It rounds this sum up to a power of two. A zero numerator reports 256 bits by
convention. `some 0` gives only the trivial bound of one. `none` means that the
key checks failed or the sum exceeded one.

Each entry $b$ bounds the probability of accepting a false statement by $2^{-b}$
in the logical oracle model. $Q$ includes prover and verifier queries.
The one-query column shows the rate for comparison. Each column includes the
work checks, witness binding and digest events at that budget.

| Proof or bundle | $Q=1$ | $Q=2^{32}$ | $Q=2^{48}$ | $Q=2^{64}$ | $Q=2^{80}$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| 2×2 payment JoinSplit | 123 | 91 | 75 | 59 | 43 |
| 5×5 payment JoinSplit | 122 | 90 | 74 | 58 | 42 |
| KeySwitch authorization | 121 | 89 | 73 | 57 | 41 |
| KeySwitch Ironwood validity (10×2) | 122 | 90 | 74 | 58 | 42 |
| KeySwitch Orchard recovery | 122 | 90 | 74 | 58 | 42 |
| KeySwitch with one Ironwood JoinSplit and zero or one Orchard proof | 120 | 88 | 72 | 56 | 40 |

The binary circuit and ring switch together set the largest rate for the 2×2 payment.
The BEEP opening sets it for the 5×5 payment and all three KeySwitch proofs.
`Common.payment_budget_checks` and `Common.switch_budget_checks` use the pinned
Rust keys at `a71b2fe4`. The payments have 60,579 and 97,561 data words, with the
same padded dimensions as the example schedules in the DEEP table. The KeySwitch
keys have 3,692, 115,377 and 125,201 data words in table order.
`Common.payment_soundness_prob_le` and `Common.switch_soundness_prob_le` prove the
individual bounds for valid keys with the indicated schedules and counts.
Matching the Rust keys to those profiles is an external check.

A KeySwitch bundle has one authorization, $v\ge 1$ Ironwood validity proofs and
$o\ge 0$ Orchard recovery proofs. Given the individual bounds in a joint experiment,
`Common.switch_bundle_prob_le` bounds the probability of accepting any false
component by $2^{-(121-k)}+(v+o)2^{-(122-k)}$ for the listed limits $Q=2^k$.
This union bound allows each proof the full query limit and requires no independence.
`Common.switch_single_join_split_prob_le` gives the last row. Proving that the
joint Rust experiment satisfies these premises and verifying the transaction checks
linking the statements remain separate obligations.

The Rust comparison also checks the exact exponent at $Q=2^{64}$ on each
of the following exported example keys.

| Upstream example | Data words | BEEP rows by level | $Q=2^{32}$ | $Q=2^{64}$ | $Q=2^{80}$ |
| ---------------- | ---------: | -----------------: | ---------: | ---------: | ---------: |
| `product_gate`   |        857 |            32 / 25 | $2^{-82}$  | $2^{-50}$  | $2^{-34}$  |
| `binary_circuit` |      1,384 |            33 / 26 | $2^{-85}$  | $2^{-53}$  | $2^{-37}$  |
| `indexed_lookup` |      1,038 |            32 / 25 | $2^{-82}$  | $2^{-50}$  | $2^{-34}$  |

S1 completeness remains open. The Recovery probability bound and the checked-in Recovery
captures still refer to the Halo 2 version above. The S1 comparison runs with
`./scripts/check-hinoki-common.sh`. It checks agreement on upstream examples and does not
establish equivalence of the Lean and Rust programs on all inputs.

## Targets

We intend to follow as closely as possible the [breaks as computed
data](https://zcash.github.io/ironwood/formal-verification.html#breaks-as-computed-data) approach
that worked well for the Ironwood formalization, adapted to the setting as necessary. We will
prioritize the IronwoodJoinSplit statement but take into account potential cross-pool attacks.

The targets for knowledge-soundness verification are capstone theorems, one for
[each statement](../interim-pq-protocol/shielded.md#statements), in the style of Ironwood's
knowledge-soundness reductions. That is, if `HinokiKey::verify` accepts under the key whose
`key_digest` is pinned, then an extractor of the prover either returns a witness that satisfies the
corresponding statement at the public inputs that the adversary chose, or exhibits an explicit
collision, or a preimage hit for an image set of size that can be explicitly calculated, in the
prover's queries. The latter can be bounded to occur with low probability in the ROM or QROM.
Unlike Ironwood's result for Halo 2, it needs no algebraic-group-model restriction, because a
Hinoki proof contains no group elements.

The targets for high-level ledger security are capstones that reduce a break of Multi-pool
Balance Integrity, Spend Authority, or Spendability to a break of knowledge soundness or a
similar collision or preimage hit. These targets are dependent only on ROM/QROM assumptions
in the case of attacks after the Sprout, Sapling, and Orchard pools were closed to note creation.
Security against attacks prior to that point will also be dependent on Ironwood's proofs of
Orchard and Ironwood ledger security in the AGM+ROM, with acknowledged gaps corresponding
to gaps in that model, and the possibility of unmodelled prior attacks against Sprout and Sapling.
The applicability of the AGM+ROM model in that case depends on no quantum computer or other
discrete-logarithm-breaking attack having been available before the relevant pools' closures
to new note creation. The extent of potential balance integrity violation is turnstile-bounded.

## Checklist

The dependencies run mostly in the order given, but there is plenty of work that can be done out
of that order, or concurrently, where it makes sense.

### Scope and pins

- [ ] Pin a revision of each pull request in [Sources](#sources), and with them revisions of
  [ZIP 2005](https://zips.z.cash/zip-2005) and of the
  [IronwoodJoinSplit statement page](../interim-pq-protocol/shielded/ironwood-joinsplit.md).
- [ ] Fix one configuration: the recovery `PROFILE` only (the compact masked BEEP commitment, the
  fp64 bit sumcheck, and split lookups).
- [ ] Write the knowledge contract in prose first: what a run is, when the verifier accepts, what
  extraction returns, and what a returned witness certifies.
- [ ] Declare the non-goals of a first version: the quantum random-oracle model, the prover,
  byte-level decoding, and consensus rules.

### Foundations

- [ ] Draft pen-and-paper security arguments relating the statements to ledger security properties.
  These can have documented gaps that we know we need to fill in. This will inform any design
  changes that are needed to the statements in order to make their knowledge soundness
  sufficient for their intended roles in the protocol.
- [x] Decide which Lean and Mathlib toolchain version to pin.
- [x] Add the dependencies on that toolchain: Mathlib and CompElliptic.
- [ ] Add Ironwood's `Zcash` package for the specifications that the Circuit track reuses, or a
  copy of them.
- [x] Port the trust discipline: `assert_axioms` and `assert_computable`, a `TrustBoundary`
  census, the census scripts, and CI.
- [x] A fixtures workflow, as in Ironwood: CI regenerates every Rust-to-Lean fixture from the
  pinned revisions and fails on any difference.
- [x] Fields and polynomials: $\mathbb{F}_{2^{128}}$, $\mathbb{F}_{q^2}$ with $q = 2^{64} - 59$,
  and the Pallas base field; multilinear extensions and the Schwartz–Zippel lemma.
- [x] BLAKE3 modelled as independent random oracles, one for the transcript and grinding and one
  for each Merkle domain (leaf, node, and salted leaf); a Fiat–Shamir transcript with grinding;
  Merkle trees, with a collision returned as computed break data. The verifier never uses the
  oracle for unsalted leaves, which only Hinoki's tests hash.
- [x] A fifth oracle, for the random weights that tie the Pallas circuit to the binary circuit.
  The verifier samples a 32-byte seed from the transcript and expands it with BLAKE3's keyed mode,
  into 16 bytes for each bound bit (`binary_sumcheck.rs`). It then checks all the bound bits with
  one weighted sum, which is sound only if the weights are random.
- [ ] Supporting lemmas for the pen-and-paper proofs: any standalone arguments that it is easier
  just to formalize immediately without blocking on the rest of the framework.

### Verifier track (Hinoki)

- [ ] An executable Lean verifier that mirrors the five stages of `verify`.
  `Proof.decode?` decodes the frame of a proof: its header, its three streams, and the bit
  sumcheck. At the shape that a key fixes it accepts the encodings and nothing else, and the
  fixtures decode every captured proof with it. The shape is the rounds of the bit sumcheck, the
  lengths of the Pallas and reduction streams, and the bounds on the length of the opening
  stream. `Key.proofShape?` derives it from a key, by the layouts that key generation derives,
  and `Key.decodeProof?` decodes a proof for a key.
  `Relation.acceptsInstance` is the verifier's first stage, its check of the public inputs
  against the key, and `Verifier.start` is its second: the header of the circuit transcript and
  its first proof of work. With a declared shape the Rust also asks that no column of public inputs
  is longer than the usable rows, and the model does not: the compiled circuit of a key with a shape
  does not hold that number. Key generation refuses a shape that does not fit the usable rows, so
  the two decide alike for every key that it builds, and the model takes more public inputs only for
  a key that it cannot build. `Key.startOfBytes` is the three together, for a key, and the key check
  runs it on every recorded proof. `Key.pallasReduction` is the third stage, the masked Pallas
  reduction, and `Key.pallasOfBytes` is the verifier through it: on the Recovery key it has the
  transcript and the claim of every recorded run that got past it, and it refuses the two runs that
  the Rust refused there. The weights that it gives the slots are the ones that the recorded claim
  of the bit sumcheck is about. Its masking is proved to mean what it says: a product through a
  triple, a sacrifice and the one challenge that a wrong triple passes for, and the batch of the
  checks, so that an accepted end of the exchange leaves the value of the form that the reduction
  ended with if the forms that it collected are zero. That its claim holds of a committed message
  only if the equations of the compiled circuit do, or a challenge is in a small set, is proved in
  the soundness lemma of the sumcheck, below. `Key.bitSumcheck` is the fourth stage, the fp64 bit
  sumcheck, and `Key.bitSumcheckOfBytes` is the verifier through it: on the Recovery key it has the
  transcript and the whole claim of every recorded run that got past it, and it refuses the two runs
  that the Rust refused there. The value that its rounds end with is proved to be linear in what the
  prover announced, with the weights that its claim carries. It samples a challenge at most three
  times, where the Rust samples until the bytes are an element. That bound only refuses: with a
  larger one the stage accepts whatever it accepted, and leaves the same. What its claim says of a
  committed message is proved in the soundness lemma of the sumcheck, below: the mixed claim of the
  bridge columns holds of the message, or the challenge of a round is in a small set.
  `Key.bitzReduction` is the fifth stage, the BitZ reduction, and `Key.bitzOfBytes` is the
  verifier through it: on the Recovery key its two transcripts have the bytes of every recorded
  run that got to it, its claim is the recorded one, and it refuses the run that the Rust
  refused there. It computes with a faster product of the 128-bit binary field, which is proved
  to be the field's product. It samples at most 4,500 candidates for a prime, where the Rust
  samples until one is prime, and that bound only refuses. An accepted stage read masked folds
  and quotients in their ranges, three primes, no two of them the same, each of which passes the
  Rust's test of primality, and congruences that fit its product tree. The test is proved to take
  every prime below `2^64` (`Bitz.isPrime_of_prime`), and a number between `2^63` and `2^64` that it
  takes is odd and a strong probable prime to each of its seven bases
  (`Bitz.strongProbablePrime_of_isPrime`). That such a number is prime is not proved: it is a named
  hypothesis of what rests on it (`Bitz.BasesSuffice`). What the stage's leaves mean is proved. `X`
  generates the multiplicative group of the field, the image of an integer is the power of `X`, the
  leaves of a congruence multiply to 1 exactly if its integer equation holds with the quotient that
  its mask hides, and the lane of an integer fold multiplies to the image of the masked fold exactly
  if the witness's fold is what the mask hides. A round of the product tree is proved to leave the
  value of the round's polynomial at the challenge, and the end of a layer to check that the claim
  is the product of the two children, if the triple that it sacrifices is a product. The soundness
  lemmas of the bridge and of the product tree, below, put these together, and no chance is bounded.
  The pads of the Recovery key lie in columns that no integer fold is over, so the recorded runs
  do not test the weights that the claim takes away from the pads: a small case does, on a
  layout whose pads begin in a column that the folds are over.
  `Key.ringSwitch` is the sixth stage, the binary circuit and the ring switch, and
  `Key.ringSwitchOfBytes` is the verifier through it: on the Recovery key its transcript has the
  bytes of every recorded run that got to it, its two claims and its packed claim are the
  recorded ones, down to each of the 30,231 weights that the transcript of the BEEP opening
  absorbed, and it refuses the two runs that the Rust refused there. It reads the binary circuit
  from the key's bytes, in passes over the gates: one for the constant of the circuit's claim,
  and one for the value of the claim's weights at a point. An accepted stage read blocks and
  rounds of the lengths that they have to have, a sacrifice challenge that is not zero, and
  128 values that pass the Rust's test of the trace, which is proved to be that the trace is
  zero. Its packed claim has a weight for each word of the witness and its masks. A round of
  either of its sumchecks is proved to leave the value of the round's polynomial at the
  challenge, and the claim after the rounds of the opening's sumcheck to be linear in what the
  prover sent, with the weights that the packed claim gives the masks. The rounds of the binary
  sumcheck are put together in the soundness lemma of the sumcheck, below: the claim of the binary
  circuit holds of a committed message only if the gates do, or a challenge is in a small set, and a
  pass gives the weights that the gates give the bits. That the packed claim holds only if the
  batched one does is proved in the soundness lemma of the ring switch, below, and no chance is
  bounded. The dual basis of the trace is checked when its file is built, and it is proved to be one
  in the soundness lemma of the ring switch, below. A key without a binary circuit, and a circuit
  that is not placed apart from the arithmetic witness, are tested on small cases only.
  `Key.beepOpening` is the seventh and last stage, the BEEP opening. It takes the packed claim and
  the bytes of the opening stream that the ring switch leaves, so `Key.beepOfBytes` is the verifier
  through it, which is the whole verifier, and `Key.verify` is its decision: one function of a key,
  the public inputs and the bytes of a proof. On the Recovery key it accepts the accepted run, where
  the two transcripts of the opening have every byte that the run hashed, and the claims of its two
  levels and its two Merkle checks are the recorded ones. It refuses the eleven other runs, two of
  them in the opening, where the Rust refused them: one at the test of the final message and one at
  the second Merkle check. Nothing of the packed claim is read from a run: the opening is of the
  claim that the sixth stage computed. With one part of that claim changed, or without the first
  byte that the sixth stage left, the opening is refused at a proof of work. The stage computes with
  the faster product of the binary field, as the BitZ reduction does. The Rust samples the positions
  of a level's queries until it has enough distinct ones, and reads the stream of the mask's mixer
  until a scale is not zero: here both have a bound, and the bounds only refuse. The concrete bound,
  below, has the chance that a run meets a bound on a sample of a challenge, of a prime or of a
  level's positions, and holds for every bound on the reads of a scale, whatever the seed of the
  proof.
  The mixer's stream is BLAKE3's, which the oracles of the model do not have, so the stage takes it
  as a function.
  What an accepted stage read is proved: the folds of its two levels with a first challenge that
  is not zero, as many rows as each level has queries with their Merkle checks accepted, a final
  message that opens the claim, and rows of the second level that fold to the final message's
  values. The weights that the stage extends to the compact mask are proved to open the data
  words that the mask hides, for every message and every mixer. A batch, a fold and the batch
  between the levels are each proved to keep the claim the sum of the prover's message with the
  verifier's weights, if the prover's messages are an honest prover's. They are put together for the
  claim (`Beep.Folded.opens_honest`, `PQZcash/Hinoki/Beep/Complete.lean`): for the policy of every
  key and for any challenges, the messages of an honest prover that holds a message of which the
  packed claim holds pass the final test of the opening. That is the test of the final message
  alone. The start of the verifier and each of its five later stages are proved to accept an honest
  prover, as statements about the verifier's own functions on the bytes of a proof
  (`PQZcash/Hinoki/Complete/`). The start accepts the bytes of an honest proof whose nonce passes
  the proof of work (`Complete.Key.startOfBytes_complete`). The third stage accepts an honest
  prover's stream and leaves the claim that the fourth takes, if the equations hold of the values of
  the slots and the committed masks have right multiplication triples
  (`Complete.pallasReduction_complete`), and the fourth leaves the claim that the fifth takes
  (`Complete.bitSumcheck_complete`). The fifth, the BitZ reduction, accepts an honest prover's
  stream and leaves a claim that holds of the message (`Complete.bitzReduction_complete`): the
  prover sends the folds and the quotients of the integers, which fit by what the key's layout
  already checks, and the layers of the product tree for the challenges sampled so far, and runs the
  verifier's own search for the primes. The sixth, the ring switch, accepts an honest stream and
  leaves
  a packed claim that holds of the message, if the claim of the BitZ reduction and the gates and
  bindings of the binary circuit hold of it (`Complete.RingSwitch.Key.ringSwitch_accepts`). The
  seventh, the opening, accepts an honest stream for a packed claim that holds
  (`Complete.Opening.Key.beepOpening_accepts`): the positions are the verifier's own samples, and
  both Merkle checks, the final test and the rebuilt rows of the second level pass. The predicates
  between the stages are the soundness side's, so the ring switch and the opening meet at the packed
  claim. These theorems name the cases in which an honest prover is refused: no nonce passes a proof
  of work, a sacrifice challenge or the first fold challenge is zero, or a sampling loop meets its
  limit. For the third and fourth stages they are a case of the conclusion, and for the last two a
  condition of the run. Their chance is not bounded here, but for the limits, which the soundness
  side bounds. The stages are joined (`Complete.Key.verify_accepts`,
  `PQZcash/Hinoki/Complete/Verifier.lean`): for a key that meets the key's conditions, public inputs
  that the key takes and a message of which the relation of the soundness theorems holds,
  `Key.verify` accepts the bytes of a proof whose streams are an honest prover's, under the
  conditions of the honest runs. It takes what the fifth stage gives as one hypothesis by name
  (`Complete.BitzStageAccepts`), which the honest proof's theorem below proves from the fifth
  stage's. The
  honest prover's
  proof is one value (`Complete.honestProof`): its streams are built in the verifier's order, each
  from the transcript that the stages before it leave, and each stage is proved to read its own
  stream and the fields before it only. The
  verifier accepts the bytes of that proof (`Complete.Key.verify_accepts_honest`) for a key that
  passes five checks, which one of the small keys is proved to pass (`Complete.smallKey_meets`,
  `Complete.smallKey_shapeFits`), with no stage as a hypothesis. The honest proof has the lengths of
  the key (`Complete.honestProof_hasShape`): the streams of the third and the fifth stage have the
  bytes that the key counts, since an accepted step of the honest prover appends a known number of
  bytes and the end of the third stage's exchange refuses unless every message and product was sent
  (`Complete.length_honestPallasReduction`, `Complete.BitzExchange.length_honestExchange`); the ring
  switch's stream has them too (`Complete.length_ringSwitchSent`); and the opening's is one that the
  key takes, since a Merkle multiproof for sorted positions carries a number of siblings within the
  bounds of the key (`Complete.Opening.siblingCount_mem_bounds`, `Complete.Opening.takes_exchange`).
  The fifth check is that the lengths fit the 4 bytes that the encoding gives them
  (`Complete.shapeFits`), which the key's conditions do not bound. What the theorem takes beyond the
  key's checks and the honest masks is the conditions of the runs: that no honest prover is stopped.
  No key is shown to meet them together, and their chance is not bounded. So the theorem says that
  the verifier accepts an honest prover's proof whenever the prover is not stopped, and not how
  often that is. The
  prover's program is a non-goal: the honest messages are defined from the
  committed message and from what the verifier samples. That a prover who is accepted holds a
  message with the
  claimed sum or was lucky with a challenge, is the analysis of BEEP, which is proved round by round
  in the soundness lemma below (`Beep.Analysis.roundByRound_of_policy?`), and the chance of each
  round is bounded in the composition below. An accepted verifier is proved to have got to the
  opening, and to have opened there the claim that its ring switch computed: a claim of the proof's
  own root, with a weight for each data word of the key's policy (`Key.of_verifyWithin`), at any
  limit on the reads of a scale. What the six
  stages before the opening checked of the proof is put together with this in the composition below:
  stage by stage in the joins, and in one theorem for the verifier
  (`Composition.verify_soundness_prob_le`), from hypotheses that it names.
  A proof has one encoding (`PQZcash/Hinoki/Encoding/Proof.lean`). The streams of a proof that the
  stages accept are fixed by what the stages decoded from them, which their transcripts record. Each
  value that is read has one encoding, and each stage refuses a stream that it did not use up. So
  two byte strings that the verifier accepts for the same public inputs, against the same oracles,
  from which it decoded the same frame and whose stages absorbed the same values, are the same bytes
  (`Encoding.eq_of_verify`). Nothing is said of two proofs that decode to different values.
- [x] Statement binding: before the first challenge, the Lean transcript absorbs the domain, the
  circuit digest, the row count, each instance column with its length, the Merkle root, and the
  BEEP frame, as `verify` does.
  `Verifier.start` absorbs this header and then checks the first proof of work. The transcript
  that it leaves determines the statement, the commitment and the nonce. On every captured run
  that gets there it decides as the Rust did, and its transcript has the bytes that the Rust had
  hashed, which follows from the replay of the run.
- [x] A soundness lemma for each reduction, bottom-up:
  - [x] sumcheck (the Pallas gate, fp64 bit, and binary instances).
    The sumcheck is proved round by round for any polynomial in `n` variables of degree at most `d`
    in each (`PQZcash/Polynomial/Sumcheck.lean`): if the claim after the last round is the value of
    the polynomial at the challenges, then the first claim is its sum over the Boolean cube, or the
    challenge of some round is in a set of at most `d` elements that is fixed before the challenge.
    The fp64 bit sumcheck is an instance (`PQZcash/Hinoki/Soundness/BitSumcheck.lean`): if the
    terminal that the fourth stage leaves holds of the committed message, with the pads that mask
    the columns and the coefficients, then the mixed claim of the bridge columns holds of it, or a
    round's challenge is in a set of at most 2 elements. The weight of the terminal is proved to be
    the multilinear extension of the weights of the witness bits.
    A round of the Pallas gate sumcheck is read at the committed pads
    (`PQZcash/Hinoki/Soundness/Pallas.lean`): its claim is the value at the challenge of a
    polynomial of the gate's degree whose values at 0 and 1 sum to the claim before. Of the third
    stage's other challenges, the sacrifice of a product (a set of one element), the batch of the
    forms (at most as many elements as forms) and the batch of the equations (at most one element
    for each coordinate) are proved in the same form.
    The third stage as a whole is proved in the composition
    (`Composition.equationsHold_or_pallasWrong`,
    `PQZcash/Hinoki/Soundness/Composition/Verifier/Steps.lean`): when the masked Pallas reduction
    accepts, if the claim that it leaves holds of the slots' values and the pads, then the equations
    of the compiled circuit hold of the slots' values and the public inputs (`Pallas.EquationsHold`,
    which follows halo2's own check of a witness), or a challenge is in a set that is fixed before
    it. The sets have at most one element for each coordinate of the point that batches the
    equations; at most the degree of the gate sumcheck for each of its rounds; one element for each
    sacrifice of a product, and with the check of the products in one batch at most one for each
    coordinate of its mix and at most 2 for each round of its sumcheck; at most as many elements as
    the terminal products have factors for the challenge of the projection; and at most as many as
    there are forms for the batch of the forms. Two properties of a key are hypotheses, which
    halo2's compiler meets and `Relation.parse` does not check: that every product has a form, and
    that the first equation of each query of a point selection is even.
    The binary instance is proved (`PQZcash/Hinoki/Soundness/BinaryGates.lean`), for a fixed
    committed message: if the claim that the sixth stage's sumcheck over the products of the binary
    circuit leaves holds of the message, then the gates of the circuit hold of the committed bits
    and the bound bits agree with the cells and the constants that they are bound to, or a challenge
    is in a set that is fixed before it is sampled (`RingSwitch.Gates.gates_of_binaryClaim`). There
    is a set for the point that batches the gates, of no more than `n |F| ^ (n - 1)` of the
    `|F| ^ n` points, one of two elements at most for each round, one of one element at most for the
    sacrifice, one of two at most for the challenge that joins the children, and a hyperplane each
    for the four challenges that batch the forms of the end and for the weights of the bound bits.
    On the way, a pass over the gates is proved to be the sum that it is for and to be linear in the
    bits, so a pass gives the weights that the gates give the bits. That the challenges are sampled
    in the order that the sets need, that the weights of the bound bits, which an oracle expands
    from a seed, are uniform, and the sum of the chances are left to the composition.
    The properties of a key that these lemmas and the bridge's take as hypotheses are decided by
    checks that a program runs (`PQZcash/Hinoki/Soundness/KeyConditions.lean`): every product has a
    form, the first equation of each query of a point selection is even, and every bit of every slot
    is a bit that the bit sumcheck counts. `Key.soundnessConditions` is `true` exactly when the
    three hold, in the form in which the lemmas take them (`Key.soundnessConditions_iff`), and it
    reads the key once. The key check computes it for the Recovery key, which passes. A key that is
    read from its bytes has the first two: `Relation.parse` refuses a product with fewer than two
    forms and a query on an odd equation, which halo2 cannot build, so `Key.soundnessConditions` is
    `Key.slotsCounted` for such a key (`Capture.KeyFile.soundnessConditions_eq_of_key`). The third
    stays a computation, which the key check runs for the Recovery key: halo2 places the slots among
    the counted bits and tests nothing of it. The verifier's theorems are stated for a key that is
    read (`Composition.verify_soundness_read_prob_le`,
    `Composition.Recovery.verify_soundness_read_prob_le_of_check`), and take of the key that check
    alone, with the key's layouts. The degree of the gate sumcheck is the one that halo2's formula
    gives, for a compiled circuit that is read (`Relation.gateDegree_eq_of_parse`).
  - [x] split lookups.
    A lookup into a table of 1024 points is lowered to a point selection, whose queries have a slot
    for the product of every subset of each of three groups of the index's bits. The algebra of the
    lowering is proved (`PQZcash/Hinoki/Soundness/Lookup.lean`): if the bits are bits and the
    subsets are linked by them, which the equations of the bit products say, what a query adds to
    the equation of a coordinate is the table's coordinate at the index. So the two equations of a
    query hold only for the table's point at the index, or, for the tagged table, for a disabled
    query with the index and both coordinates zero
    (`PQZcash/Hinoki/Soundness/Lookup/Equations.lean`).
    What the third stage's projection of a selection computes is proved of the verifier's own
    function (`PQZcash/Hinoki/Soundness/Lookup/Projection.lean`): for any values of the slots, it
    adds to the weighted sum of the slots its three weights times the values, at the point of the
    gate sumcheck, of three tables of the selection, and the sum over the cube of the product of the
    three tables is the selection's share of the batched equations. Both are identities, with no set
    of challenges of their own: the mix of the two coordinates of a point is the first coordinate of
    the batching point, which the batch of the equations counts.
    These lemmas take three properties of a compiled circuit, which halo2's compiler meets. That the
    first equation of each query is even is checked by `Relation.parse` (`Relation.evenEquations`).
    That each query has its own two equations is a check of a key beside it
    (`Relation.ownEquations`, `Lookup.ownEquations_iff`), which the key check reports and the top
    theorems do not take. That
    the subsets of a query are linked by its bits (`Lookup.Lowered`) stays a hypothesis: it is about
    the values of the slots, and the relation does not record which slots are the bits of an index.
    The third stage's lemmas use the second statement
    (`PQZcash/Hinoki/Soundness/Pallas/Selections.lean`), with the even first equations as a
    hypothesis, and the equations of the relation have for a selection the reading that the first
    statement is about. That reading, `Lookup.added`, is what halo2's own evaluation of a selection
    adds to each equation (`Lookup.getD_evaluate`, against a transcription of
    `SplitSelection::evaluate`).
    What the conclusion of the soundness theorem means for a lookup is stated
    (`Lookup.reads_table`): where the relation holds of a message and the key passes the checks, for
    every query whose index bits meet `Lowered`, minus the rest of its two equations is its table's
    point at the index, times the unit slot or the query's flag. That the tables are the ones that
    the circuit's author meant is about halo2's compiler.
  - [x] the [BitZ](https://eprint.iacr.org/2026/2141) bridge (20-bit digits, integer folds, and
    three-prime fingerprints).
    The bridge is proved from the products of the leaves on, for a fixed committed message
    (`PQZcash/Hinoki/Soundness/Bridge.lean`). That the products are what the verifier takes them to
    be is a hypothesis (`LeafProducts`), which the product tree is to give. Under it, the integers
    that the masks of the folds hide are the folds of the committed bits, and the two congruences
    modulo the order of the fp64 field say that the terminal of the bit sumcheck holds of the
    message (`terminalHolds_of_leafProducts`), with no challenge.
    The three fingerprints say that the 25 hidden columns recompose the Pallas claim, or each of the
    three primes is in a set of at most four elements that is fixed before the primes are sampled:
    the primes of at least `2 ^ 63` that divide the residual of the bridge, which is below `2 ^ 280`
    (`recomposes_or_mem_primeSet`). That a prime of the stage is a prime rests on the seven bases of
    the test of primality being enough (`Bitz.BasesSuffice`). The true columns of the message
    recombine to the weighted sum of the slots' values and are below the order of the fp64 field,
    and if the mixed sum of the hidden columns is that of the true ones, each hidden column is the
    true one, or the mix of the last wrong column is in a set of at most one element that is fixed
    before that mix (`columns_eq_or_mem_mixSet`). These give the claim of the masked Pallas
    reduction (`pallasHolds_or_mem_mixSet`). The weights of the bit sumcheck are followed through
    the loops of `BitWeights.weightColumns`: at the vertex of a bit they are the digits and the
    limbs of the columns, so the sum over the bits of the grid that the rounds of the bit sumcheck
    start from is that mixed sum (`mixedHolds_of_vertices`), if the slots are among the bits that
    the sumcheck counts (`SlotsCounted`, a hypothesis). The value of the data in the terminal is
    that of the multilinear extension of its bits (`TerminalHolds.eval_extension`), so both ends of
    the rounds of the bit sumcheck are stated over one table. The product tree gives the products of
    the leaves, and the rounds of the bit sumcheck are joined to both ends of the bridge
    (`PQZcash/Hinoki/Soundness/Join/Bitz.lean`). Two hypotheses stay: that the seven bases of the
    test of primality are enough (`Bitz.BasesSuffice`), a published computation that is not
    reproduced, and that the slots are among the bits that the bit sumcheck counts, which the key
    check computes for the Recovery key (`Key.soundnessConditions`).
  - [x] the GKR product tree.
    The product tree of the BitZ reduction is proved sound
    (`PQZcash/Hinoki/Soundness/ProductTree.lean`), for a fixed committed message: if the fifth stage
    accepts and the claim that it leaves holds of the bits and the masks of the message, then in the
    lane of each fold the leaves of the witness and of the fold's mask multiply to the image of the
    masked fold, and the leaves of each of the five congruences multiply to 1, or a challenge of the
    product tree is in a set that is fixed before it is sampled
    (`Bitz.ProductTree.products_of_bitzReductionWithin`).
    There is a set of one element at most for each coordinate of the root point, one of two at most
    for each round of a layer, one of one at most for a layer's sacrifice challenge and for the
    challenge that joins its two children, and one of one at most for each challenge of the block
    that batches the checks of the masks.
    On the way, the loops of `Bitz.tree` are proved to be the layers of a GKR protocol over the
    tree, and the loops of `Bitz.claim` to give the weights of the leaves: the claim holds of a
    message exactly if what the tree leaves is the value of the extension of the message's leaves at
    the tree's point (`holds_iff_leaves`). The products are what the lemmas of the bridge start
    from.
    The lemma takes that the claims of the masked Pallas reduction and of the bit sumcheck have no
    more weights than the layout has pads for (`Sized`), which is proved of the claims of the stages
    as the verifier chains them (`Bitz.Join.sized_of_runs`). That the challenges are sampled in the
    order that the sets need, and the chance that one of them is in its set, are for the
    composition.
  - [x] ring switching and trace packing.
    The ring switch and the trace packing are proved sound on what the sixth stage read
    (`PQZcash/Hinoki/Soundness/RingSwitch.lean`), for a fixed committed message: if the packed claim
    holds of the message, then the claim of the BitZ reduction holds of the bits and the masks of
    the message, and the claim of the binary circuit if the key has one, or a challenge is in a set
    that is fixed before it is sampled (`RingSwitch.Packing.claim_of_packed`, `claims_of_batch`).
    There is a set of one element at most for the scalar that batches the two claims, one of two at
    most for each round of the opening's sumcheck, one of one at most for each of the 128 batch
    weights of the trace packing, and one of one at most for its last scalar. The chances are not
    added up, and no statement is a probability.
    The trace packing is proved for a basis that is dual to `1, X, …, X ^ 127` under the trace, and
    the basis that the verifier computes is proved dual (`RingSwitch.Dual.isDual_dualBasis`, in
    `PQZcash/Hinoki/Soundness/RingSwitch/Dual.lean`). The verifier inverts the matrix of the traces
    of `X ^ i * X ^ j` by an elimination beside the identity. The matrix is fixed by the traces of
    255 powers of `X`; the elimination keeps each row of what was the matrix equal to the sum of the
    rows that the same row of the other half chooses; and the kernel computes that the matrix ends
    as the identity, with no compiled code. So the hypothesis of the sixth stage's lemmas, that the
    basis is dual, is proved.
  - [x] the [BEEP](https://eprint.iacr.org/2026/2930) opening.

    **The lemma of the opening** (`PQZcash/Hinoki/Soundness/Beep.lean`) has two parts, and both are
    proved. The Merkle part: the queries that a prover has made when it fixes a root say which row
    the root commits to at each position (`Beep.committedRow`). If the Merkle check then accepts
    another row, the run has a collision of rows or of inner nodes, or a later query whose answer is
    a digest that was fixed by then (`Beep.breakOfOpening`). The chance of that with random oracles
    is left to the composition. The committed rows are a word of each level (`Beep.committedWord`).

    The round-by-round soundness of the paper's Theorem 4.6 is `Beep.RoundByRound`, stated of the
    verifier's own exchange, and it is proved for every policy of a key
    (`PQZcash/Hinoki/Soundness/Beep/Analysis.lean`, `Beep.Analysis.roundByRound_of_policy?`). For
    the word that the first root commits to, an accepted exchange has a message of the word's list
    with the proof's binding evaluations at the binding points, of which the packed claim holds, or
    a challenge is in a set that is fixed before the challenge and has no more elements than its
    round's error allows (`Beep.Round.setSize`). The sets are defined (`Beep.Analysis.sets`): for a
    batch, the challenges with which a message of the list has the batched claim and not each claim;
    for a fold's challenge, those of the sumcheck and those with a pretender; for a fold's points,
    those that leave too many challenges with a pretender; for the points that bind the second
    message, those that do not tell two messages of its list apart; and for a level's queries, the
    positions at which a message that is not near the folded word agrees with it. Outside the set of
    the binding points there is one message of the first list with the binding evaluations
    (`Beep.committed`): it is fixed by the word, the binding points and the binding evaluations,
    before the circuit's challenges.

    The analysis takes list decodability and nothing else of the code, so nothing of
    [kz99/rs-ld-mca](https://github.com/kz99/rs-ld-mca) is needed. The list bounds are the Johnson
    bound, which is proved, and the paper's Theorem 3.4, which stands in for correlated agreement,
    is proved for any linear encoder (`PQZcash/Coding/Pretenders.lean`,
    `Coding.card_mul_le_of_pretenders`): once the prover has fixed the evaluations of the two halves
    of its message at a sampled point, few challenges are left at which a codeword near the folded
    word has those evaluations without the two halves being near codewords. The three places where
    the opening is not the paper's construction do not break the argument: the first switch of codes
    has no queries, the positions are distinct, and the second level ends with the final message in
    the clear. No chance of a challenge is bounded here: the sets are sets of challenges and their
    sizes are counts. That a challenge is read from an oracle's answer with the chance that the
    count gives, and the proofs of work, belong to the composition.
- [x] Composition: round-by-round errors, then Fiat–Shamir, then one formula for $\varepsilon$.
  The composition's formula and its game are stated (`PQZcash/Hinoki/Soundness/Composition.lean`).
  `Composition.epsilon` is a rational formula in the budget, the sizes of the sets and the bits of
  the proofs of work: the budget times the sum of a term for each class of challenges, and
  `C(budget, 2) / 2 ^ 256` for each event of two queries. A way for a run to go wrong is a property
  of the log of the game, with its term (`Composition.Way`), and a class of single challenges has
  the chance of its term for each query (`Composition.Way.ofTargets_le`).
  The parts that do not depend on a reduction are proved: the union bound over the ways of going
  wrong, with sets that may depend on the earlier queries (`PQZcash/Oracle/Breaks.lean`), the game
  of an adversary and the verifier (`PQZcash/Oracle/Soundness.lean`), the chance that an answer
  gives a challenge in a set of `n`, for the verifier's four ways of reading one
  (`PQZcash/Hinoki/Soundness/Composition/Challenges.lean`), the chance of a block of challenges in a
  set of bounded density, whatever the order of the queries (`PQZcash/Oracle/Potential.lean`,
  `PQZcash/Hinoki/Soundness/Composition/Blocks.lean`), and the factor `2 ^ -bits` of a proof of work
  in front of a block, beside two events of probability `C(budget, 2) / 2 ^ 256`
  (`PQZcash/Hinoki/Soundness/Composition/Work.lean`).
  The fifth and fourth stages are joined into one chain, for a fixed committed message and the runs
  of the stages as the verifier chains them (`PQZcash/Hinoki/Soundness/Join/Bitz.lean`). If the
  claim that the BitZ reduction leaves holds of the message (`BitzClaim`), then the terminal of the
  bit sumcheck holds of it and the hidden columns recompose the Pallas claim (`BitSumcheckClaim`),
  or a challenge of the product tree or the three primes are in their sets
  (`bitSumcheckClaim_or_mem`). If those two hold, the claim that the masked Pallas reduction left
  holds of the slots and the pads that the bits give (`PallasClaim`), or the challenge of a round of
  the bit sumcheck or one of the 25 mixes is in its set (`pallasClaim_or_mem`). The sets are those
  of the stages' lemmas, of at most 2, 4, 2 and 1 elements. An accepted `Key.verify` runs each stage
  on what the stage before it left (`Composition.stages_of_verify`).
  The lemma of the sixth stage is joined to the lemmas before it
  (`PQZcash/Hinoki/Soundness/Join/RingSwitch.lean`). If the stage accepts for a key and the packed
  claim that it leaves holds of the committed message, then the claim of the BitZ reduction holds of
  the bits and the masks of the message, as the sum over the witness grid that the lemma of the
  product tree takes, and the gates and the bindings of the key's binary circuit hold of the bits,
  or a challenge of the stage is in its set (`RingSwitch.Join.bitz_of_packed`). The bits are read as
  Booleans for the product tree, and what its lemma takes of them follows (`gridSum_of_bitzHolds`).
  Every challenge of the stage is named with the exchange that sampled it and the state that it was
  sampled from (`Ran`), so that the composition can find its query. Its one hypothesis, that the
  dual basis is dual, is proved (`RingSwitch.Dual.isDual_dualBasis`).
  The lemma of the opening is joined to an accepted run of the stage
  (`PQZcash/Hinoki/Soundness/Join/Opening.lean`). If the opening accepts on a packed claim, the
  claim holds of the message that the claim's root commits to, or the binding points or a challenge
  of the exchange is in its set, or the Merkle extraction went wrong: two queries collide, or a
  later query has an answer among the digests that were fixed (`Beep.Join.packedHolds_or_wrong`).
  The message is the data words of the committed message, each a committed word with its pads taken
  off (`Beep.Join.dataOf`), and it is a function of the key, the log of the run and the bytes of the
  proof (`Beep.Join.messageOfBytes`). The round-by-round soundness of the opening, which this takes
  as a hypothesis, is proved (`Beep.Analysis.roundByRound_of_policy?`). The sets of the exchange
  depend on the binding points, which the opening's transcript does not absorb, so they are fixed
  before their challenges only if the two queries of the binding points come first. The composition
  for the verifier, below, bounds the chance in a game that asks for them first.
  The composition for the verifier is stated (`PQZcash/Hinoki/Soundness/Composition/Verifier.lean`).
  For a game of at most `q i` queries to each oracle, the verifier of a key accepts public inputs
  for which the statement holds of no committed message with probability at most
  `epsilon budget (terms key) pairs`, with the budget `∑ q + 2 q_transcript` and any events of two
  queries that the ties add (`Composition.verify_soundness_prob_le`). The statement is the equations
  of the compiled circuit at the slots that the message gives, with the gates and the bindings of
  the binary circuit. The terms are a function of the key (`Composition.terms`), and the eight
  events of two queries are properties of a log with proved chances (`Composition.pairEvents_le`).
  The chance is bounded in a game that asks for the two binding points before each query to the
  transcript oracle that holds their root, a sample or the query for a digest
  (`Composition.pointsFirst`). That game accepts exactly as the game does and has the same chance of
  each result (`MultiOracleComp.intercept_prob_eq`), and in it the message that the log before a
  challenge gives is the committed message, or the Merkle extraction is unstable
  (`Composition.messageAt_eq_or_unstable_entry`). The ties of the challenges to the queries of a run
  are one structure for each stage (`Composition.StageTies`). The third and the fourth stage's are
  proved (`Composition.pallasStageTies`, `Composition.bitSumcheckTies`), from the statement that a
  transcript records what an exchange read and sampled
  (`PQZcash/Hinoki/Soundness/Composition/Recorded.lean`). For the third stage the lemmas of the gate
  sumcheck and of the checks of the products' triples are proved with each challenge as what the
  exchange sampled (`Composition.gate_claim_or_round_of_reduce`). The ties of the fifth, the sixth
  and the seventh stage are hypotheses of the theorem here
  (`Composition.verify_soundness_tied_pallas_prob_le`), with the test of primality and the check of
  a key's conditions.
  The challenges of the fifth stage are tied to the log of a run
  (`PQZcash/Hinoki/Soundness/Composition/Verifier/Bitz.lean`). Each has its class: the three primes
  together, the root point, each round, sacrifice challenge and join of a layer, and the last block,
  with the terms of the list of terms (`bitzWays`, `bitzWays_le`). The state that a challenge of the
  product tree is sampled from fixes what the exchange read and sampled before it
  (`TreeData.eq_of_history`), so its set is one set, of at most two elements. The three primes are
  an event of several answers: each is the first of at most 4,500 candidates that is prime and new,
  four strings of 8 bytes give a candidate, and the chance that all three are among four primes is
  at most the error of the term of the primes for each query (`primesWay_stage`). The reading is
  proved, so the fifth stage is tied end to end (`bitzStageTies`,
  `PQZcash/Hinoki/Soundness/Composition/Verifier/Bitz/Reads.lean`): its part of the verifier's
  theorem takes no hypothesis but that the key's domain is shorter than `2 ^ 64` bytes. The
  reduction's transcript holds the inputs of the reduction only through the context that the circuit
  transcript sampled, so the reading takes the circuit state whose sample of that context the log
  has, and the circuit transcript fixes what the third and the fourth stage left (`Leaves.unique`).
  That sample is before every first touch of a challenge of the stage, or a context was used before
  it was sampled, which is one more event of two queries (`contextGuess_le`). The binding points are
  before that sample, so the message before the touch is the message of the whole log, or the
  extraction is unstable (`StageModel.Stable` and `Stages.Run.checked`).
  The sixth stage's classes are tied to the log of a run
  (`PQZcash/Hinoki/Soundness/Composition/Verifier/RingSwitch/`): a challenge of the sumcheck over
  the products, the weights of the bound bits, the scalar of the batch, a round of the opening's
  sumcheck, a weight of the trace packing or its last scalar in its set makes the log bad in its
  class, or is an event of two queries. That the state fixes the set of each family, that the
  stage's transcript starts valid, and that the committed message is read right where a block is
  first touched are proved. The sets from the scalar of the batch on depend on the claim of the BitZ
  reduction. The ring switch's transcript absorbs the reduction's header and the proof's reduction
  stream, and no challenge of the reduction, so a prover may ask for a challenge of the sixth stage
  before those of the fifth, and the log before a block need not have the claim. So the claim is not
  read from the log: the test of a block asks for it, by running the fifth stage's exchange again
  against the oracles, from the start that the state holds (`claimAsk`). That exchange asks only in
  the context of the fp64 reduction or of the proofs of work, so it asks for no sample of the block,
  and the class keeps its term (`PQZcash/Oracle/Preamble.lean`,
  `PQZcash/Hinoki/Soundness/Composition/Preamble.lean`). The tie takes no order of the fifth stage's
  queries and the sixth's. The weights of the bound bits are answers of the keyed oracle to a seed
  that the transcript samples, and the sets after them depend on them. The test of a block asks the
  keyed oracle for the weights of the seed that the state holds (`weightsAsk`), as it asks for the
  claim. The class of the weights themselves is a seed with no weight asked for before it was
  sampled, whose weights are on the hyperplane that the state fixes, with the chance of one field
  element (`weightsHit_charged`). A seed that was asked for before it was sampled is an event of two
  queries that the composition has. The stage's entry (`RingSwitchTie.sixthTies`) takes no
  hypothesis, and adds one event of two queries, a context that was used before it was sampled.
  The opening's classes are tied to the log of a run
  (`PQZcash/Hinoki/Soundness/Composition/Verifier/Opening/`). The binding points, the first batch,
  the three challenges of each fold, the points that bind the second level, the batch between the
  levels and the positions of each level's queries each have a class with the term of
  `Counts.opening`, and a challenge in its set makes the log bad in the class, or is an event of two
  queries. The points of a fold are counted as the tail of the block of the batch before them, with
  no proof of work in their term. The positions of a level's queries are sampled until enough are
  distinct, a number of samples that the answers decide, so their class is not one of blocks. It is
  the verifier's own sampling, as a test behind the proof of work of the queries
  (`Composition.Way.ofWorkPositions`, `PQZcash/Hinoki/Soundness/Composition/Positions.lean`): the
  test finds as many distinct positions as the level has queries, all in a set of `Tier.agreement`
  positions at most, with the chance of the round's term, its proof of work included
  (`Composition.Opening.queriesWay_le`). That the transcript at a round fixes what the exchange read
  before, that the binding points are asked first, the place of the second root in the bytes of a
  query, and three conditions on the policy's numbers are proved for every policy of a key. The
  stage's entry (`Composition.Opening.openingStageTies`) takes no hypothesis, and adds one event of
  two queries.
  The ties are put into the verifier's theorem (`Composition.verify_soundness_tied_prob_le`,
  `PQZcash/Hinoki/Soundness/Composition/Verifier/Tied.lean`). Every stage's are built, so no
  hypothesis of the theorem is about a challenge. What it takes is of the key and the game: three
  computations on the key, that the seven bases of the test of primality are enough
  (`Bitz.BasesSuffice`), and the bound on the queries. The test is trial division and Miller–Rabin
  on seven bases. The hypothesis is of numbers alone and names nothing of the model: an odd number
  between `2^63` and `2^64` that is a strong probable prime to each of the seven bases is prime. It
  is the published record for seven bases (Izykowski, [Deterministic variants of the Miller-Rabin
  primality test](https://miller-rabin.appspot.com/), the record for 7 bases), which rests on a
  search of the pseudoprimes to the base 2 below `2^64` and is not reproduced here. The formula has
  eleven events of two queries.
- [x] The Johnson analysis: at each BEEP level, the agreement threshold, the positions outside it,
  and the list bound of the interleaved Reed–Solomon code, derived from the Johnson bound at an
  explicit slack, as `johnson` computes them. They set the fold, batching, and binding challenge
  sizes and enter the BEEP round errors, so the security level rests on them.
  `PQZcash/Coding/Johnson.lean` has the Johnson bound in the form with agreements, for any code:
  with `n` positions, any two words agreeing at no more than `a`, and `t * t > n * a`, at most
  `⌊n * (t - a) / (t * t - n * a)⌋` words agree with one word at `t` positions or more
  (`Coding.Overlap.listDecodable`). `PQZcash/Coding/ReedSolomon.lean` has the overlap `k - 1` of a
  Reed–Solomon code of dimension `k`, and of the code interleaved over any lanes.
  `PQZcash/Hinoki/Soundness/Johnson.lean` has the policy's numbers: the code of a level is list
  decodable at `positions - outside` with the bound `list`, for the threshold that `security` takes,
  with an explicit slack and without one (`Beep.Johnson.listDecodable_level`), and so are the two
  levels of every key's policy (`Beep.Johnson.listDecodable_first`,
  `Beep.Johnson.listDecodable_second`). The kernel checks the numbers of the Recovery key's two
  levels: 114,680 positions outside and a list bound of 4,780, and 61,376 and 430.
  The code is the Reed–Solomon code at the points of the positions, and the encoder with the
  verifier's basis of subspace polynomials gives words of it, injectively
  (`Beep.Johnson.laneValue_mem_laneCode`, `Beep.Johnson.codeword_injOn`). The encoder is a
  definition after the Rust's `evaluate_rows`, which no recorded run compares with the Rust's. The
  numbers of queries are not treated.
- [x] A concrete bound, as Ironwood's budgets are: $\varepsilon$ evaluated at the recovery
  `PROFILE`'s parameters (the BEEP rate and query count, the Johnson list bounds, the grinding bits,
  and the field sizes) and proved to meet a stated security level.
  The formula is evaluated (`PQZcash/Hinoki/Soundness/Bound.lean`). The composition's formula is
  `budget * (sum of the terms) + pairs * C(budget, 2) / 2^256`, and the budget counts a query to the
  transcript three times: the game asks for the two binding points of a commitment before each query
  to the transcript oracle. At the numbers of the Recovery key (`Recovery.counts`) there are 474
  terms, in 51 classes, and the kernel checks that they sum to between `217 / 2^128` and
  `218 / 2^128` (`Recovery.sum_error_between`). So the error for one unit of the budget is
  `1 / 2^120` at most, and more than `1 / 2^121` (`Recovery.sum_error_le`, `Recovery.lt_sum_error`).
  A query to the transcript oracle can start a test of one stage only, since the transcripts of the
  stages have different contexts, and the classes of the fourth, the fifth and the sixth stage
  charge the queries of their own stage only (`bitSumcheckTies_stage`,
  `BitzTie.bitzStageTies_charged`, `RingSwitchTie.sixthTies_stage`). So these three stages count the
  game's own queries and not the budget, and a query is charged the largest of what the three charge
  it (`Counts.stageError`). The fifth stage charges a query less than the sum of its classes. The
  challenges of the rounds and of the joins of the product tree, and its last block, are sampled at
  different places of the transcript, the set of such a class is empty unless the state is at the
  class's place (`BitzTie.treePlace_of_mem_dataSet`), and a query has one place: so it is charged
  the largest of those terms and not their sum (`charged_of_places`, `BitzTie.treeWays_charged`).
  The primes, the root point and the 17 sacrifice challenges are still summed. So the fifth stage
  charges a query less than `10 / 2^128` (`Counts.bitzError`, `Recovery.bitzError_le`), where its
  classes sum to more than `154 / 2^128`, and the largest of the three stages is the fourth, whose
  sum is `6433 / 2^136`, a little more than `25 / 2^128` (`Recovery.stageError_eq`). The third stage
  and the opening still count the budget, with less than `14 / 2^128` for a unit. So a query costs
  `116 / 2^128` at most (`Recovery.error_le_of_pairs`): 26 for the largest of the three stages,
  three times 14 for the third stage and the opening, and 48 for the pair events. With at most `2^q`
  queries the error is at most `1 / 2^(121 - q)`: `1 / 2^57` with `2^64` queries
  (`Recovery.queries_error_bound_of_pairs`). This count does not give one bit more
  (`Recovery.lt_error`): a query to the transcript costs the fourth stage's sum and three times the
  more than `13 / 2^128` of the third stage and the opening, which is more than the 64 units that
  122 bits allow.
  The numbers are the key's. `PQZcash/Hinoki/Soundness/Bound/KeyNumbers.lean` has them as plain
  values, the key check compares them with the Recovery key (`Recovery.hasCounts`), and a key that
  passes has the counts of the bound (`Recovery.ofKey?_eq_of_hasCounts`). That is a run of a program
  on a key that is not committed, and not a theorem.
  In units of `1 / 2^128`, the fifth stage has 154 of the sum, the fourth 25.1, the binary circuit
  13.1, the ring switch 11.5 and the opening 13.8, and the third stage nothing that counts. The
  largest term is `1 / 2^128`, of a mix of the fp64 bit sumcheck, and the sum is between 217 and 218
  times that (`Recovery.sum_error_between_largest`): summing the terms costs 8 bits. The list bounds
  of the two levels, 4,780 and 430, are in the
  sets of the opening's batches and folds, and in the bits of work in front of them, which cover the
  sets: each such round has `1 / 2^128` at most (`Recovery.error_batches`,
  `Recovery.error_challenges`). Without its proofs of work the opening's rounds would sum to between
  `1 / 2^109` and `1 / 2^108` (`Recovery.totalError_between`).
  For the verifier the level is a probability (`PQZcash/Hinoki/Soundness/Bound/Verifier.lean`): for
  a key that passes the comparison, the verifier accepts a statement that holds of no message with
  probability at most `1 / 2^(120 - bits)` with a budget of at most `2^bits`
  (`Recovery.verify_soundness_prob_le_of_check`), and `1 / 2^(121 - bits)` with at most `2^bits`
  queries (`Recovery.verify_soundness_prob_le_of_queries`), under the hypotheses that the
  composition's theorem names, above, none of them about a challenge. The 22 rounds of the fp64 bit
  sumcheck are behind the proof of work of the circuit transcript, and their terms have its 10 bits
  (`Way.ofCircuitWorkFq2_stage`). The proof of work of the third stage is not credited: that stage's
  terms sum to `1 / 2^246` at most (`Recovery.sum_pallas`), so it would change no number here.
  The verifier of these theorems refuses a proof whose run meets one of its four limits on a sample,
  where the Rust samples on. The chance of such a run is bounded, and added
  (`PQZcash/Hinoki/Soundness/Composition/Limits/Soundness.lean`,
  `PQZcash/Hinoki/Soundness/Bound/Limits.lean`). A run that meets no limit is decided the same way
  within any larger limits (`Limits.verifyWithin_eq_verify_of_not_meetsLimit`). A run meets the
  limit on a challenge of the fp64 bit sumcheck with probability at most `1 / 2^171` for each unit
  of the budget, the limit on a prime with at most `1 / 2^131`, and the limit on the positions of a
  level with at most `1 / 2^20084`: `1 / 2^130` together (`Recovery.limitError_le_of_check`), where
  the formula has `220 / 2^128` of the `256 / 2^128` that the level allows. So for a key that passes
  the comparison and a budget of at most `2^bits`, the verifier accepts a statement that holds of no
  message or its run meets a limit with probability at most `1 / 2^(120 - bits)`
  (`Recovery.verify_soundness_or_limit_prob_le_of_check`), and the verifier within any larger limits
  accepts such a statement with at most that probability, in its own game
  (`Recovery.verifyWithin_soundness_prob_le_of_check`). No hypothesis is added. The limit on the
  reads of a scale has no chance, since the mixer's stream is not one of the model's oracles and the
  prover chooses the seed, and it needs none: the game, the extractor and every lemma of the chain
  take that limit as a parameter (`game scales key A`, the verifier within
  `SamplingLimits.reading scales`, which at 4 is `Key.verify`), and the verifier within larger
  limits is compared with the model at its own limit on the scales, which reads the mask alike. So
  the events take nothing of the seed, and the verifier's own count of 37,238 queries holds for
  every such limit. That a prime is found within its limit takes no hypothesis. At
  least one candidate in 49 is prime (`Bitz.card_primes_ge`): the central binomial coefficient of
  `2^63` is more than `4^(2^63) / 2^63`, the primes up to two thirds of `2^63` give at most
  `(2^64)^(2^32) * 4^(2^64 / 3)` of it, and each prime between `2^63` and `2^64` at most `2^64`,
  which is the count in Erdős's proof of Bertrand's postulate. The test of primality takes every
  prime (`Bitz.isPrime_of_prime`), so it takes one candidate in 49 (`Bitz.takesManyCandidates`),
  and 4,500 candidates in a row will not do with a chance below `1 / 2^131` for each query
  (`Limits.primeError_le`). The true share is more than one in 23, and that count is not
  reproduced. The limits are
  finite. The Rust samples without a limit, and is not one of these verifiers: what is proved is the
  same bound for every limit.
  The three are stated together, with the rule of the public inputs
  (`PQZcash/Hinoki/Soundness/Bound/Queries.lean`): for a key that is read from its bytes and passes
  the comparison, with at most `2^bits` queries in all, the verifier within any larger limits
  accepts public inputs that the key does not take, or for which the relation holds of no message,
  with probability at most `1 / 2^(121 - bits)`
  (`Recovery.verifyWithin_soundness_read_prob_le_of_queries`). Those queries are the game's: the
  adversary's and the verifier's own. The verifier's are counted from the key, stage by stage, with
  every sampling loop at its limit (`Key.ownQueries`), and the count bounds the verifier for every
  input (`Key.queryBound_verify`). At a key with the Recovery key's numbers and its 16,732 bound
  bits (`Recovery.hasBoundBits`, one more comparison that the key check reports)
  the count is 37,238 (`Recovery.sum_ownQueries_eq`). So the same bound holds for an adversary whose
  own queries, with 37,238 added, are at most `2^bits`
  (`Recovery.verifyWithin_soundness_read_prob_le_of_adversary`,
  `PQZcash/Hinoki/Soundness/Bound/Reduction.lean`). The statement has the number 37,238 itself, and
  `Recovery.sum_ownQueries_eq` is the one equation between it and the count. The relation of the
  composition's theorem does not say that the key takes the public inputs, which the verifier checks
  first: an accepted run is on public inputs that the key takes
  (`Composition.acceptsInstance_of_verify`), so the theorem has the same bound for both
  (`Composition.verify_soundness_instance_prob_le`). The theorems of the model's verifier also name
  the message (`Composition.verify_soundness_tied_extract_prob_le` and those above it, to
  `Recovery.verify_soundness_or_limit_read_extract_prob_le_of_adversary`): it is
  `Beep.Join.messageOfBytes`, read from the log of the game and the bytes of the proof, and the
  verifier accepts while the relation does not hold of that message with the same probability at
  most. The statements about some message follow from these. The committed word, the binding points
  and the data words are read from the log by functions. This legacy Halo 2 extractor
  selects the first message that meets the agreement and binding checks by exhaustive
  search (`Beep.committed`). The S1 extractor above implements this same choice with
  list decoding (`Common.Decode.select_eq`). The theorems
  for the verifier within larger limits name it too
  (`Recovery.verifyWithin_soundness_read_extract_prob_le_of_adversary`), read from the log of that
  verifier's game: with no limit met it asks the model's queries, in the same order
  (`Limits.logFrom_verifyWithin_of_not_limitMet`). The extractor reads the whole log, and not the
  adversary's part alone: the two binding points are queries of the verifier. The theorem takes of
  the key that it is read, its layouts, the check of the slots and the comparison with the
  numbers, and one hypothesis that is not proved, `Bitz.BasesSuffice`, and its event takes
  nothing of the seed of the proof. No key in the build is shown to meet the hypotheses of this
  theorem: the two comparisons with the Recovery key's numbers (`Recovery.hasCounts`,
  `Recovery.hasBoundBits`) are for the key check to run on the Recovery key, and the test key is
  checked to fail both. What the build checks is the theorem below it, which is for a key's own
  numbers (`Composition.verify_soundness_tied_prob_le`): its hypotheses about a key hold together of
  two small keys (`PQZcash/Hinoki/Soundness/Composition/Verifier/Witness.lean`), one with every part
  of a compiled circuit, and one whose equation is `1 = 0`, for which that theorem bounds the chance
  that the verifier accepts at all. No run in which the whole verifier accepts is in the build
  either: the honest prover is not a program, and the theorem that the verifier accepts its proof
  (`Complete.Key.verify_accepts_honest`) is applied to no key. A verifier that refused every proof
  would meet every theorem of soundness, so that the model accepts an honest proof is shown by the
  key check alone, which runs it on the accepted recorded run of the Recovery key. The top is also
  stated as a reduction and a chance apart. Against any functions, with no chance and no bound on
  the queries, if the verifier within larger limits accepts, the key takes the public inputs and the
  relation holds of them with the extractor's message, or the log of the model's game that asks for
  the binding points first holds a break
  (`Recovery.verifyWithin_soundness_read_reduction_capstone`). A break is an answer in the set that
  one of the classes fixes for its query from the log before it (`Log.Hits`), one of the events of
  two answers, or the samples of a limit that is met. The chance that that log holds a break is at
  most `1 / 2^(121 - bits)` (`Recovery.verifyWithin_soundness_read_breaks_prob_le_of_adversary`),
  and the top theorem is proved from the two, by comparing the games against the same functions
  (`Recovery.verifyWithin_soundness_read_extract_prob_le_of_adversary`). The break is also returned
  as data. A function that is computed scans a log and returns the witness of the first class or
  event that the log breaks, with its place among them: the entry whose answer is bad, or the two
  entries (`Composition.breakOf`, `Composition.isSome_breakOf_iff`,
  `PQZcash/Hinoki/Soundness/Composition/Find/Break.lean`). If the verifier accepts, the statement
  holds of the extractor's message, or that function returns a break on the game's log, or the test
  of a limit that is met is true (`Recovery.verifyWithin_soundness_read_break_capstone`,
  `limitMetTest_iff`); the theorem has the hypotheses of the reduction and no other. The lemmas of
  the opening that compute a Merkle break from an accepted check (`Beep.breakOfOpening`) end in
  statements that a break exists (`Beep.opensWord_or_break`, `Beep.Join.Unstable`,
  `Beep.Join.Broken`), since what takes them is an event of the log, and nothing takes that break as
  data: the function finds the two queries again in the log. The function joins a finder for every
  class of the five stages and every event of two answers, in the order of the classes and then of
  the events (`Composition.Placed`, `PQZcash/Hinoki/Soundness/Composition/Find/`). A finder searches
  the log with a test of the class's set. A set says that some run of the steps before the challenge
  leaves the state, and that the answer is in the set of that run's data. The second part has a test
  that is computed for every class; the sets of the opening are the explicit sets of the analysis
  and not chosen (`Beep.Join.setsOf`). The first part is decided by a replay: a run that is accepted
  against any functions is accepted, with the same result, against the functions of the history that
  it leaves, which answer each sample with the bytes that the history records (`Frame.ReplaysFrom`,
  `PQZcash/Hinoki/Soundness/Composition/Replay.lean`). The replay decides the runs of the third
  stage (`Composition.pallasAt?_eq_some_iff`), of the fourth (`Composition.mixAt?_eq_some_iff`,
  `Composition.roundAt?_eq_some_iff`), what the two leave at the circuit's transcript, from which
  the fifth stage reads its inputs (`Composition.leaves?_eq_some_iff`), and the runs of the sixth.
  Four kinds of run of the sixth stage ask an oracle for the weights of the bound bits, which a
  history does not hold; any weights are the answers of some oracle, and the run asks of them one
  sum, so the replay answers with weights that give the sum that the history records
  (`RingSwitchTie.solveWeights`, `RingSwitchTie.boundConstant_solve`). The opening needs no replay,
  since its classes are stated about the messages read back from the history
  (`Opening.reads_parse`). These are programs in Lean's sense and not ones to run at the key's
  sizes: several tests search through every message or every element of the field, as the
  extractor's does, and the replays search for where a stage starts in the history.
  The log that the function scans is computed as well. The game that asks for the binding points
  first (`Composition.pointsFirst`), its log (`Composition.logOf`) and the extractor's message
  (`Composition.messageOfRun`) are plain definitions that the census pins as computed. Before each
  query the game reads, from the bytes of the query, the state that the query samples from or asks
  the digest of (`Transcript.sampledState?`, `Transcript.digestState?`), and from the state the
  commitment whose binding points it asks for (`Composition.commitmentOfQuery?`,
  `Composition.bindingPre`). So the break of `Recovery.verifyWithin_soundness_read_break_capstone`
  is computed from the adversary and the functions of the oracles, with no step that is only known
  to exist.
  142 definitions are not programs and carry Lean's mark for that (`noncomputable`). Each was tried
  without the mark, and the compiler refused it. 34 are the honest prover and its proof
  (`PQZcash/Hinoki/Complete/`): its round messages are Mathlib's polynomials, and its nonce is
  chosen where one exists (`Complete.honestNonce`). 29 are the polynomials of the analysis and the
  encodings made of them, which are Mathlib's too (`Polynomial.roundPolynomial`, `Coding.encode`,
  `Pallas.batchPolynomial`). 23 are the sets of answers that the classes fix, given by a property or
  by the roots of a polynomial and not by a list (`Polynomial.Sumcheck.roundSet`,
  `RingSwitch.Gates.gateSet`, `Beep.Join.setsOf`). 46 are the classes and the ties that the
  reduction is stated with: they are built from those sets, and the state that a class starts from
  is chosen where one exists (`Composition.classesOf`, `Composition.tiedOf`, `BitzTie.treeWays`,
  `RingSwitchTie.sixthTies`, `Composition.blockStarts`). 9 are chances and charges, which are real
  numbers or distributions (`Oracle.uniform`, `Composition.stageCharge`). One is the instance that
  counts the elements of the field of `2 ^ 128` elements. They are specifications: they stand in the
  statements and in the properties that a finder is proved to have, and nothing that is computed
  runs one. The compiler holds that, since it refuses a definition that runs a marked one, and the
  verifier, the extractor, the game, its log and the function that returns the break are each pinned
  as computed. Where a finder needs a marked set, it uses a test that is computed and proved to
  decide it.
- [ ] Rust-to-Lean fingerprint fixtures on captured proofs, both honest and negative. These also
  have to cover what no proof can check in the transcripts and Merkle trees: the context strings
  and the order of the bytes.
  - [x] Captures of the Rust verifier on the recovery proof, one accepted and eleven rejected,
    regenerated in CI. The model replays each: the bytes that every transcript hashes, in order,
    and the inputs and the decision of every proof of work and Merkle check. Each capture records
    the stage at which its run stopped. Between them the rejected runs stop in every stage, and
    five are rejected with every hash check passed: at public inputs that the key does not take,
    a field element that is not canonical, a column out of range, a trace that is not zero, and
    an equation.
  - [x] The context strings. BLAKE3 is computed in Lean, with known answers that the kernel
    checks. Each capture replays through the model with every hash computed, in the mode and
    under the context string that the model gives it, and the hashes that a capture records for
    its proofs of work, its Merkle checks, its key digest and its mixer are BLAKE3's.
  - [x] The compiled circuit checked against the circuit digest that the captures carry. The
    key check hashes the 292 MB of the generated key's compiled circuit with the Lean BLAKE3, and
    the result is the circuit digest of the key and of every capture (`Key.bindsCircuit`). Each
    capture's key digest is checked against the key that it records, in the kernel. What the
    loader returns encodes to the bytes that were hashed (`Relation.encode_of_parse`). Two compiled
    circuits that the loader returns have different bytes (`Relation.eq_of_encode_eq_of_parse`). Two
    that it does not return can have the same: a number is written in 8 bytes whatever its size, and
    the counts of the binary circuit are not written. The loader counts them a second time in the
    bytes of the binary circuit read alone (`Relation.binary_of_parse`).
  - [x] The key loader reading the whole compiled circuit. `Relation.parse` reads all of a key's
    compiled circuit, and writing it again gives the same bytes. The key check, which CI runs on
    the generated key, derives the key's layouts and the shape of a proof from it. It compares
    them with the captures: the flag for compact proofs of work, the numbers of committed words
    and of words that hold the witness and its masks, the codewords and the query counts of the
    Merkle checks, and the length of the opening stream. It decodes every recorded proof for the
    key, and checks that the key takes the public inputs of each run as the run did. The layouts
    follow halo2's key generation by reading it, so CI also has halo2's own functions, cut from
    the pinned source, recompute them on a grid of parameters. The loader refuses the shapes that
    halo2 cannot build and at which the two verifiers would differ: a product with fewer than two
    forms, a query on an odd equation, a slot or a binding wider than 255 bits, a derived wire that
    names itself or a later one, and a binary circuit whose bits do not end in a machine word.
  - [x] The key file, written and read back. `PQZcash/Hinoki/Capture/WriteKey.lean` transcribes
    halo2's `export_key` and `key_input` (`Capture.exportKey`, `Capture.keyInputBytes`), and the
    readers are proved to give back what these write: the key file, the input of the key digest, and
    the whole key (`Capture.key_of_exportKey`). It takes of the key what halo2 guarantees of one
    that it exports (`Capture.Exportable`), what `Relation.parse` checks (`Relation.Compiled`), and
    that the numbers of the circuit fit in their bytes (`Relation.Fits`). Every part of a compiled
    circuit reads back from what `Relation.encode` writes (`Relation.parse_encode`,
    `PQZcash/Hinoki/Relation/WriteBytes.lean`), and no tag is read where none is written. The binary
    circuit is kept as its bytes, and its reader reads them among the circuit's bytes as it reads
    them alone (`Relation.Reader.binaryFrames`), so no hypothesis about a reader is left. The binary
    circuit has a structure beside the bytes, with a transcription of halo2's writer of it
    (`Relation.Binary.Circuit`, `Circuit.write`, of `BinaryCircuit::absorb`): the reader takes what
    the writer writes and counts what the structure has (`Relation.Binary.reads_write`), so a key
    whose binary section is the writer's reads back with nothing taken of the section
    (`Capture.key_of_exportKey_of_written`). The groups of the gate sumcheck are those of a
    transcription of halo2's `Layout::new`, for every circuit (`Relation.gateGroups_eq_halo2`). One
    small
    key is proved to meet the three conditions (`Composition.Witness.smallKey_exportKey`): its
    circuit has factored gates, a binary circuit, a bit product and a point selection, and no row
    limit, word addition, binding or placement. That halo2's keys meet the conditions is read from
    the Rust, and so is that halo2's writer is this transcription: on the Recovery key the readers
    take halo2's own file, in the key check. Two small binary circuits are proved to be a writer's,
    one with a word addition, a binding and a placement.
  - [ ] The binary circuit as a structure. The key loader keeps it as the bytes that are hashed.
    It reads every wire and refuses one that names no bit and no derived wire of the circuit, and
    it does not keep the wires. The stage that checks the binary circuit reads them from the bytes
    again, in each of its passes (`RingSwitch.Circuit.pass`), and finds the parts of the circuit
    there (`RingSwitch.Circuit.read?`). On the bytes that halo2's writer writes for a structure, the
    stage finds the structure's parts: its bits, its derived wires, its gates and those with a
    product, and the bindings of its placement (`RingSwitch.read?_section`). The gates which a pass
    evaluates are the structure's gates at the values of the bits (`RingSwitch.readGates_error`), so
    for a key whose binary section halo2's writer wrote, the binary half of the relation of the
    soundness theorems is that every gate and every binding of the structure holds at the bits of
    the message (`Composition.binaryHolds_iff_written`): a gate's output is its form plus the
    product of its factors, and a binding ties its bits to those of its cell or of its constant. The
    stage itself still reads the bytes.
  - [ ] The claims of each stage, compared with the Lean verifier. The captures carry them, down to
    the packed claim that BEEP opens, with each table of a sum claim by its multilinear fingerprint
    and the weights of each sum claim by their evaluation at the same point. The key check compares
    them through the packed claim: the claim of the binary circuit and the batched claim by the
    evaluation of all their weights, which is a pass over the binary circuit, and the packed claim
    by each of its weights. What BEEP derived at each level is compared too: the root, the
    challenges of the folds, the running claim and the positions of the queries. The opening is run
    on the packed claim that the sixth stage leaves, and on no claim that a run records.

### Circuit track

- [ ] A Lean specification of the [statements](../interim-pq-protocol/shielded.md#statements) and
  their [vocabulary](https://zcash.github.io/ironwood/formal-verification/security-models.html):
  key derivation, note commitments, nullifiers, membership, and what constitutes a break of an
  intermediate security property (e.g. ZIP 2005 key binding).
- [ ] Specifications of the primitives: BLAKE2b, BLAKE3, and $\mathsf{PRF^{expand}}$, reusing
  Ironwood's specifications of Sinsemilla and Pallas.
- [ ] Gadget soundness: complete addition, scalar multiplication, Sinsemilla with
  exception-excluding additions, the 512-bit limb reduction, and the binary hash circuits.
- [ ] Binding between the Pallas circuit and the binary circuit: each bound field cell equals the
  value of its binary slots, read least-significant bit first and below the modulus at full
  width, and every cell of a column marked with `require_binary_binding`, such as a delegated
  hash digest, is bound.
- [ ] The top-level theorem for each circuit: satisfied constraints imply its statement at the
  public inputs.
- [ ] A layout fixture: the layout and the key digest, with the BEEP parameters that the digest
  covers, derived in Lean and checked against the Rust dump.

### Compiler track (Hinoki)

- [ ] The compiler bridge: if Hinoki's compiled bit and limb relation is satisfied, then so are
  the Halo 2 constraint system and the binary circuit.
  - **The binary relation and the compiler bridge have no analogue in Ironwood.** Ironwood's
    circuit layer models PLONKish Halo 2 circuits, not Hinoki's binary gates or
    `require_binary_binding`, so the latter need a model of their own.

### Ledger track

- [ ] Model Multi-pool Balance Integrity across Ironwood, Orchard, Sapling, Sprout
  (non-blocking), and transparent. This needs to take into account cross-protocol attacks,
  and the differing adversary model before and after each pool is closed to note creation.
- [ ] Prove the [reduction
  layer](https://zcash.github.io/ironwood/formal-verification/security-models.html) for Multi-pool
  Balance Integrity: the high-level security property reduces to intermediate ones. This can be done
  in parallel with work at other layers, and may inform changes to the intermediate properties.
- [ ] Complete the modelling of Spend Authority and Spendability.
- [ ] Prove the reduction layer for Spend Authority and Spendability.

### Join

- [ ] Join the Verifier, Compiler, and Circuit tracks:
  - [ ] an accepting proof yields, through the extractor of the Verifier track, a witness
    for Hinoki's compiled relation;
  - [ ] the bridge from the Compiler track makes it a satisfying assignment of the Halo 2
    constraint system and the binary circuit;
  - [ ] for each circuit, the top-level theorems of the Circuit track reduce a break of
    constraint satisfaction for a valid proof to a break of the proof system's cryptographic
    assumptions.
- [ ] An equivalent of Ironwood's `hencodes`: the condition that a satisfying assignment, read at
  the public inputs, encodes the relevant statement, so that the chain ends at the statement
  and not at satisfied constraints. This corresponds to Ironwood's semantic bridge.
- [ ] The capstone theorem for each statement, and its `KnowledgeContract` instance.
- [ ] Prove the [probability
  layer](https://zcash.github.io/ironwood/formal-verification/security-models.html) of the ledger
  goals in terms of Hinoki's cryptographic assumptions, and (for amounts not exceeding the Orchard
  turnstile bound at closure of its note creation) those of Halo 2 where applicable. Potential
  inflation in Sprout and Sapling before their closures, and in the transparent pool because it is
  idealized, remain gaps.

### Compact zero knowledge

Compact zero knowledge is open. The protocol writeup,
[`writeups/PIOP.md`](https://github.com/zcash/halo2/blob/bitz-backend/writeups/PIOP.md),
says that joint hiding of the full transcript under the compact BEEP mask remains to be proved.

### Book chapters

The book is to be kept up-to-date in parallel with other changes.

- [ ] Reorganize the book sections to put the descriptions of the interim PQ transparent
  and shielded protocols first. These descriptions do not replace ZIPs in specifying the
  protocols, but will play a similar role to the `orchard` and `halo2` books in providing
  detailed design motivation and rationale. This is followed by the formalization section,
  then comparisons to other proving systems, future work proposed for deployment after
  the interim protocols, and background material.
- [ ] Chapters in this section of the book, after Ironwood's:
  - [ ] a guide to reading the proofs;
  - [ ] the knowledge contract, and what it does and does not claim;
  - [ ] the security models: the random oracles, the query bound, and the trust list;
  - [ ] the advantage function: $\varepsilon$ at the pinned parameters, term by term;
  - [ ] a proof map from the capstone down to each reduction lemma;
  - [ ] a source map from each Lean definition to the Rust that it mirrors;
  - [ ] the binary-relation boundary: what the model of PLONKish circuits covers, and what
    needs a model of its own;
  - [ ] the CI checks.
