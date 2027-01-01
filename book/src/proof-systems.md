# Proof Systems

The zero-knowledge proofs deployed in Zcash's shielded protocols are not post-quantum.
Sapling's Groth16 proofs rest on pairings, and the Orchard protocol's Halo 2 proofs rest on
the discrete logarithm problem in the Pasta curves. A quantum adversary could forge either,
and so could break the soundness of the shielded pools.

[Ragu](https://github.com/tachyon-zcash/ragu) is a proof-carrying-data scheme built for
Tachyon: each step proves a small circuit, and the steps' proofs are folded into an
accumulator rather than verified in full. Its polynomial commitment scheme is Pedersen
commitments opened by an inner-product argument, the same family as Halo 2's, and that is
where its pre-quantum assumption lives. It is also what sets the size of its proofs and the
cost of its prover and of its recursion. The chapters in this section ask what replacing
that commitment scheme with a post-quantum one would cost, for the lattice-based and
hash-based schemes that could do it.

The papers behind these schemes name the same objects differently, and some of them use one
name for different objects. The chapters here use one vocabulary throughout, which is set out
in [Implications for this study's
names](proof-systems/naming-survey.md#implications-for-this-studys-names), at the end of a
survey of the schemes' own names.

## Where split accumulation is used

Ragu's accumulation is split accumulation, after
[Bünz, Chiesa, Lin, Mishra, and Spooner](https://eprint.iacr.org/2020/1618). An accumulator is an
instance, which is short, and a witness, which is as long as a step. Whoever folds an accumulator
needs its witness. So an accumulator is not a succinct proof, and to pass one on is to pass
megabytes.

That suits a prover that folds the steps of its own transaction. It also suits provers that share a
fast local network, such as an exchange that aggregates its own outgoing transactions. It does not
suit a wide-area network. Megabytes in transit are more exposed to a stall or to congestion than
kilobytes are, and the concern is reliability more than bandwidth. So a transaction is sent with a
succinct proof, which its prover makes by opening the final accumulator's commitment. An
aggregator's merge then takes in succinct proofs, not accumulators. The chapters here count that
opening as part of every transaction's cost.

With zero knowledge the opening must not reveal the witness, and an opening sends a short vector
computed from what it opens. So what the prover opens is the masked accumulator of the
[zero-knowledge note](../../ragu-pcs/zk-fiat-shamir-with-aborts.md): the response of its masking
fold, which is independent of the witness.

A prover could hand the masked accumulator to a helper that opens it faster. Write $S$ for the
masked accumulator's bytes, $s$ for the proof's, $T$ for the time that the opening takes the prover,
and $f$ for how many times as fast the helper is. Handing over saves time only where the reliable
upload bandwidth exceeds $(S - s)/(T(1 - 1/f))$. For example, for [the
IronwoodJoinSplit](../../ragu-pcs/statement-ironwood-joinsplit.md) in one
[Kishu](proof-systems/kishu.md) step, the masked accumulator
is <!--fig:split_response_mb-->8.6 Mbytes<!--/fig--> and the opening
takes <!--fig:split_opening_s-->0.240<!--/fig--> s at the 147-bit floor. Even a helper that takes no
time then needs more than <!--fig:split_threshold_mbit-->280<!--/fig--> Mbit/s. At the 170-bit floor
the figures
are <!--fig:split_level3_response_mb-->12 Mbytes<!--/fig-->, <!--fig:split_level3_opening_s-->0.263<!--/fig--> s,
and <!--fig:split_level3_threshold_mbit-->380<!--/fig--> Mbit/s.

A [hardware wallet](../../ragu-pcs/hardware-wallets.md) is the other case of a handoff. Its link to
its host is slow, and it hands over a masked response all the same: the response of its one small
step is smaller than a succinct proof of that step would be, and the device cannot afford the
opening.
