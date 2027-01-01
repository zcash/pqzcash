# Bonsai

Bonsai [\[Bonsai\]](#ref-bonsai) is the stateless hash-based signature that Zcash's transparent
outputs can be spent with since NU8 [\[ZIP-280\]](#ref-zip280). In a shielded protocol it would
authorize a spend exactly as [leanSPHINCS](auth-leansphincs.md) does: the signature is made outside
the proof over the same [transaction digest](auth-leansphincs.md#the-message), and is verified
inside the transaction's proof. This page gives what its verifier costs there.

Bonsai is specified in ZIP 274 [\[ZIP-274\]](#ref-zip274), with BLAKE2s and BLAKE2b-512 as its
hashes. It has been audited by OtterSec and by Zellic.

This page's counts were made from revision <!--fig:bonsai_rev-->1459046<!--/fig--> of the scheme's
repository, before the ZIP. That revision's specification had SHA-256 and SHA-512 as its hashes,
under the name ZPQ-SHA2-160, and its authors stated there that the parameter set had no security
proof. The counts here are for the hashes that the ZIP has: BLAKE2s in place of SHA-256, and
BLAKE2b-512 in place of SHA-512. The messages and the truncation of digests are taken to be that
revision's. They have not been compared with the ZIP.

## The signature

Bonsai's nodes are 160 bits. Its hashes are BLAKE2s and BLAKE2b-512, each truncated to 20 bytes. It
has a FORS of 18 trees of height 10, and a hypertree of three layers, of heights 16, 8, and 8 from
the top. A key may make $2^{21}$ signatures, or $2^{28}$ where the signer builds the whole top tree.
A signature is <!--fig:bonsai_sig_bytes-->7,812<!--/fig--> bytes,
against <!--fig:leansphincs_sig_bytes-->4,276<!--/fig--> for leanSPHINCS's pruned key.

The one-time signature at each layer is 53 chains of seven steps with a fixed sum of digits, the
construction WOTS+C [\[KHRY22\]](#ref-khry22). The signer searches for a counter under which the
signed node's 53 digits sum to 232, and there are no checksum chains. So every signature takes the
same work to verify: <!--fig:bonsai_layer_steps-->139<!--/fig--> chain steps a layer.

## The verifier in the circuit

| Call | Hash | Calls | Compressions each |
|---|---|---:|---:|
| a chain step | BLAKE2s | <!--fig:bonsai_chain_steps-->417<!--/fig--> | 1 |
| a FORS leaf | BLAKE2s | 18 | 1 |
| a layer's digit hash | BLAKE2s | 3 | 2 |
| a tree's parent | BLAKE2b | <!--fig:bonsai_tree_parents-->212<!--/fig--> | 1 |
| the hash of the FORS roots | BLAKE2b | 1 | 3 |
| a one-time public key | BLAKE2b | 3 | 9 |
| the message digest's two stages | BLAKE2b | 2 | 1 |
| the public seed's first block | each | 1 | 1 |

A chain step or a tree's parent begins with the public seed, padded to a whole block. That block's
compression is done once for each hash, and every such call after it starts from the result. In a
circuit the seed is a private witness, so those two compressions are in the circuit. In all a
verification is <!--fig:bonsai_blake2s_compressions-->442<!--/fig--> compressions of BLAKE2s
and <!--fig:bonsai_blake2b_compressions-->245<!--/fig--> of BLAKE2b.

Three things set the cost in Kishu beyond those counts:

- A call's digest is truncated to 160 bits, so its last compression outputs five of BLAKE2s's
  eight words, or three of BLAKE2b's, and the others are not computed.
- The signature's bytes are committed as
  tribits, <!--fig:bonsai_signature_tribits-->20,832<!--/fig--> of them, since BLAKE2 only adds its
  message words.
- Which chain each of a layer's steps belongs to depends on the digits. The cost of giving the
  steps to their chains is not counted, as it is not for leanSPHINCS's chains, which have a fixed
  sum too.

The BLAKE2s compressions are <!--fig:bonsai_blake2s_digits-->7.1 million<!--/fig--> digits and the
BLAKE2b ones <!--fig:bonsai_blake2b_digits-->9.4 million<!--/fig-->. [Conventional
hashes](kishu-circuits.md#conventional-hashes) gives how a compression of each is costed; neither
count is taken from a circuit.

## The cost

A Zoodles transaction of two spends by Bonsai and two outputs
is <!--fig:app_zoodles_bonsai_kishu-->16.7 million<!--/fig--> of Kishu's digits. At the frontier
page's default floor, with zero knowledge, Kishu proves it
in <!--fig:tx_zoodles_bonsai_kishu_zk_s-->0.782<!--/fig--> s on one core,
in <!--fig:tx_zoodles_bonsai_kishu_zk_steps-->3<!--/fig--> steps of a step
of <!--fig:tx_zoodles_bonsai_kishu_zk_rank-->$1.625 \times 2^{22}$<!--/fig--> digits.
That <!--guard:bonsai_between:17b5c4-->is more than the same transaction with leanSPHINCS over
BLAKE3, at <!--fig:tx_zoodles_leansphincs_blake3_kishu_zk_s-->0.372<!--/fig--> s, and less than
with [BLINCS](auth-blincs.md),
at <!--fig:tx_zoodles_blincs_kishu_zk_s-->2.56<!--/fig--> s.<!--/guard--> BitZ with zero knowledge
proves the Bonsai transaction in <!--fig:tx_zoodles_bonsai_bitz_zk_s-->0.625<!--/fig--> s, and Flock
in <!--fig:tx_zoodles_bonsai_flock_s-->1.29<!--/fig--> s. The frontier page's transaction list has
it, so that its cost can be seen under any family and floor.

Bonsai's own hashes do not change with the proof system's security floor.

## The verifier alone

A signature may be verified in a proof of its own, beside the proof of the statement that it
authorizes. The verifier is then a circuit by itself, and the frontier page's transaction list has
it. It is <!--fig:app_bonsai_kishu-->16.5 million<!--/fig--> digits in
Kishu, <!--fig:app_bonsai_bitz-->15.5 million<!--/fig--> bits in BitZ,
and <!--fig:app_bonsai_flock-->15.5 million<!--/fig--> AND gates in Flock. Kishu and BitZ in one
proof, with [no proof-carrying data](pareto-template.html#no-pcd), and Flock at its best
configuration, at the 147-bit floor with zero knowledge, on one core:

| Proof system | Steps | Time | Proof |
|---|---|---|---|
| Kishu, in one proof | 1 | <!--fig:tx_bonsai_one_step_s-->0.959<!--/fig--> s | <!--fig:tx_bonsai_one_step_kb-->76 kbytes<!--/fig--> |
| BitZ, in one proof | <!--fig:tx_bonsai_bitz_zk_steps-->1<!--/fig--> | <!--fig:tx_bonsai_bitz_zk_s-->0.108<!--/fig--> s | <!--fig:tx_bonsai_bitz_zk_kb-->342 kbytes<!--/fig--> |
| Flock with ARC | <!--fig:tx_bonsai_flock_zk_steps-->4<!--/fig--> | <!--fig:tx_bonsai_flock_zk_s-->1.29<!--/fig--> s | <!--fig:tx_bonsai_flock_zk_kb-->378 kbytes<!--/fig--> |

A deployment with no proof-carrying data proves the verifier in one step, with no merge, and makes
the opening proof itself. <!--guard:bonsai_one_step:cff260-->Kishu's row and BitZ's are such a
proof, Flock has no configuration that proves the verifier in one step, and BitZ's takes the least
time.<!--/guard--> BitZ's time is probably optimistic, as [the IronwoodJoinSplit's
page](statement-ironwood-joinsplit.md#what-it-costs-to-prove) explains. The 170-bit floor is a
lattice floor: BitZ and Flock are hash-based and have no level that matches it. Kishu in one proof
at each floor:

| Floor | Step | Time | Proof |
|---|---|---|---|
| 170 bits | <!--fig:tx_bonsai_level3_one_step_rank-->$2^{24}$<!--/fig--> digits | <!--fig:tx_bonsai_level3_one_step_s-->1.02<!--/fig--> s | <!--fig:tx_bonsai_level3_one_step_kb-->89 kbytes<!--/fig--> |
| 147 bits | <!--fig:tx_bonsai_one_step_rank-->$2^{24}$<!--/fig--> digits | <!--fig:tx_bonsai_one_step_s-->0.959<!--/fig--> s | <!--fig:tx_bonsai_one_step_kb-->76 kbytes<!--/fig--> |

At the 170-bit floor that
is <!--guard:bonsai_over_ironwood_joinsplit:2e9d0b--><!--fig:bonsai_over_ironwood_joinsplit_x-->2.7<!--/fig-->
times Kishu's one proof of [the IronwoodJoinSplit](statement-ironwood-joinsplit.md).<!--/guard-->

## Other hashes

Three variants give what other hashes would cost, each against Bonsai: the specification's SHA-256
and SHA-512; BLAKE3 in place of BLAKE2s; and BLAKE2b-256 in place of BLAKE2s. The variants with
BLAKE3 and with BLAKE2b-256 are this study's, for costing only, and have no specification and no
analysis. Each keeps every message as it is, the public seed's padded block included, and truncates
a digest as Bonsai does.

SHA-2 pads a length into a message. So with SHA-512 the hash of the FORS roots and each of the
message digest's two stages take a compression
more, <!--fig:bonsai_sha512_compressions-->248<!--/fig--> in all where BLAKE2b
takes <!--fig:bonsai_blake2b_compressions-->245<!--/fig-->. In Kishu the signature's bytes are bits
with SHA-2, since its message schedule XORs its message words. With BLAKE2b-256 a layer's digit hash
fits one block, so there are <!--fig:bonsai_blake2b_narrow_compressions-->439<!--/fig-->
compressions of the narrow hash where BLAKE2s
takes <!--fig:bonsai_blake2s_compressions-->442<!--/fig-->, but each is a compression of BLAKE2b.

With zero knowledge, on one core, Kishu and BitZ in one proof where one step holds the verifier,
and Flock at its best configuration:

| Hashes | Kishu, 170 bits | Kishu, 147 bits | BitZ, 147 bits | Flock, 147 bits |
|---|---|---|---|---|
| BLAKE2s and BLAKE2b-512: Bonsai | <!--fig:tx_bonsai_level3_one_step_s-->1.02<!--/fig--> s | <!--fig:tx_bonsai_one_step_s-->0.959<!--/fig--> s | <!--fig:tx_bonsai_bitz_zk_s-->0.108<!--/fig--> s | <!--fig:tx_bonsai_flock_zk_s-->1.29<!--/fig--> s |
| SHA-256 and SHA-512 | <!--fig:tx_bonsai_sha2_level3_one_step_s-->1.07<!--/fig--> s, <!--fig:tx_bonsai_sha2_level3_more_pct-->5<!--/fig-->% more | <!--fig:tx_bonsai_sha2_one_step_s-->1.01<!--/fig--> s, <!--fig:tx_bonsai_sha2_more_pct-->5<!--/fig-->% more | <!--fig:tx_bonsai_sha2_bitz_zk_s-->1.25<!--/fig--> s | <!--fig:tx_bonsai_sha2_flock_zk_s-->1.93<!--/fig--> s |
| BLAKE3 and BLAKE2b-512 | <!--fig:tx_bonsai_blake3_level3_one_step_s-->0.920<!--/fig--> s, <!--fig:tx_bonsai_blake3_level3_saving_pct-->10<!--/fig-->% less | <!--fig:tx_bonsai_blake3_one_step_s-->0.870<!--/fig--> s, <!--fig:tx_bonsai_blake3_saving_pct-->9<!--/fig-->% less | <!--fig:tx_bonsai_blake3_bitz_zk_s-->0.108<!--/fig--> s | <!--fig:tx_bonsai_blake3_flock_zk_s-->1.29<!--/fig--> s |
| BLAKE2b-256 and BLAKE2b-512 | <!--fig:tx_bonsai_blake2b_level3_one_step_s-->1.48<!--/fig--> s, <!--fig:tx_bonsai_blake2b_level3_more_pct-->45<!--/fig-->% more | <!--fig:tx_bonsai_blake2b_one_step_s-->1.40<!--/fig--> s, <!--fig:tx_bonsai_blake2b_more_pct-->46<!--/fig-->% more | <!--fig:tx_bonsai_blake2b_bitz_zk_s-->1.25<!--/fig--> s | <!--fig:tx_bonsai_blake2b_flock_zk_s-->1.93<!--/fig--> s |

In Kishu <!--guard:bonsai_variants_kishu:a250c7-->the variant with BLAKE3 costs less than Bonsai,
the one with SHA-256 and SHA-512 more, and the one with BLAKE2b-256 more again.<!--/guard--> In BitZ
and in Flock <!--guard:bonsai_variants_others:3a18ad-->the variant with BLAKE3 costs the same as
Bonsai, and the other two cost more. In BitZ those two do not fit one step, and are two steps with
proof-carrying data.<!--/guard--> A difference in Flock is in whole steps.

## Bonsai Lite

Bonsai Lite is a second profile of the scheme, with smaller parameters. It is experimental. The
interim protocol's shielded part uses it to authorize an IronwoodJoinSplit. [Its
page](auth-bonsai-lite.md) has its parameters beside Bonsai's, what its verifier costs in a circuit,
and that statement.

## References

- <a id="ref-zip274"></a>[ZIP-274] Dev Ojha, Roman Akhtariev. ZIP 274: Bonsai: A Post-Quantum
  Transparent Signature Scheme. <https://zips.z.cash/zip-0274>
- <a id="ref-zip280"></a>[ZIP-280] Jack Grigg. ZIP 280: Deployment of the NU8 Network Upgrade.
  <https://zips.z.cash/zip-0280>
- <a id="ref-bonsai"></a>[Bonsai] Valar Group. Bonsai (ZPQ-SHA2-160): experimental hash-based
  signatures for Zcash transparent outputs. 2026. <https://github.com/valargroup/bonsai>. Its
  specification, `docs/spec.md`, for the hash calls.
- <a id="ref-khry22"></a>[KHRY22] Mikhail Kudinov, Andreas Hülsing, Eyal Ronen, Eylon Yogev.
  SPHINCS+C: Compressing SPHINCS+ With (Almost) No Cost. IEEE Symposium on Security and Privacy
  2023. <https://eprint.iacr.org/2022/778>
