# What Zoodles hashes

Zoodles derives its keys, nullifiers, and note commitments with one conventional hash, and its trees
are binary Merkle trees under the same hash. This page gives the layout of each hashed message, and
the number of calls that each takes. It is a first draft of what the Zoodles statements will fix:
the statements themselves are not written out yet.

## The hash and its digest

The hash follows the proof system's security floor, as the frontier page's
[choice of hashes](pareto-template.html#hashes-in-circuits) does:

- At the 128-bit and 147-bit floors it is BLAKE3, with a digest
  of <!--fig:digest_bytes_blake3-->32<!--/fig--> bytes.
- At the [170-bit security floor](security-floors.md#the-170-bit-floor) it is BLAKE2b-384, with a
  digest of <!--fig:digest_bytes_384-->48<!--/fig--> bytes. SHA3-384 is costed beside it for
  comparison.

That section of the frontier page says why a 256-bit hash does not match the 170-bit floor. In Kishu
a BLAKE2b compression costs <!--fig:blake2b_over_blake3_kishu-->3.4<!--/fig--> times a BLAKE3 one,
and a Keccak permutation <!--fig:keccak_over_blake3_kishu-->12<!--/fig--> times.

## Field sizes

A message is made of four kinds of field:

- **A digest**, of 32 or 48 bytes as above: a tree's node, the quantum key $\mathsf{qk}$, the
  payment key $\mathsf{pk}$, a note commitment, and a nullifier.
- **A key**, of 32 bytes at every floor: the nullifier key $\mathsf{nk}$, the quantum spending key
  $\mathsf{qsk}$, and a note's commitment randomness $\mathsf{rcm}$.
- **A note's $\rho$**, of 32 bytes at every floor.
- **Small fields**: a note's value, of 8 bytes, and an epoch,
  of <!--fig:epoch_bytes-->4<!--/fig--> bytes.

A key is found only by search, so its 32 bytes do not grow with the floor.

A collision in $\rho$ would let two notes share a nullifier, which is the Faerie gold attack.
Classical attacks taking more than $2^{128}$ work, and exponential quantum attacks such as Grover's
[\[Gro96\]](#ref-gro96) and that of Brassard, Høyer, and Tapp [\[BHT98\]](#ref-bht98), are outside
the threat model for Faerie gold attacks. So $\rho$ stays at 32 bytes at the 170-bit floor. How an
output gets a unique $\rho$ is [open](zoodles.md#status).

## The messages

Each row gives a message's bytes and, in brackets, the calls of the hash's compression or
permutation that it takes.

| Message and its function | Input | BLAKE3 | BLAKE2b-384 | SHA3-384 |
|---|---|---|---|---|
| a tree's node, $\mathsf{H^{node}}$ | two children, each a digest | <!--fig:message_node_blake3_bytes-->64<!--/fig--> bytes (<!--fig:message_node_blake3_calls-->1<!--/fig-->) | <!--fig:message_node_blake2b_bytes-->96<!--/fig--> bytes (<!--fig:message_node_blake2b_calls-->1<!--/fig-->) | <!--fig:message_node_sha3_384_bytes-->100<!--/fig--> bytes (<!--fig:message_node_sha3_384_calls-->1<!--/fig-->) |
| the quantum key $\mathsf{qk}$, $\mathsf{H^{qk}}$ | $\mathsf{qsk}$ | <!--fig:message_quantum_key_blake3_bytes-->32<!--/fig--> bytes (<!--fig:message_quantum_key_blake3_calls-->1<!--/fig-->) | <!--fig:message_quantum_key_blake2b_bytes-->32<!--/fig--> bytes (<!--fig:message_quantum_key_blake2b_calls-->1<!--/fig-->) | <!--fig:message_quantum_key_sha3_384_bytes-->36<!--/fig--> bytes (<!--fig:message_quantum_key_sha3_384_calls-->1<!--/fig-->) |
| the payment key $\mathsf{pk}$, $\mathsf{H^{pk}}$ | $\mathsf{nk} \,\|\, \mathsf{qk}$ | <!--fig:message_payment_key_blake3_bytes-->64<!--/fig--> bytes (<!--fig:message_payment_key_blake3_calls-->1<!--/fig-->) | <!--fig:message_payment_key_blake2b_bytes-->80<!--/fig--> bytes (<!--fig:message_payment_key_blake2b_calls-->1<!--/fig-->) | <!--fig:message_payment_key_sha3_384_bytes-->84<!--/fig--> bytes (<!--fig:message_payment_key_sha3_384_calls-->1<!--/fig-->) |
| an epoch nullifier, $\mathsf{PRF^{nf}_{nk}}$ | $\rho \,\|\, \mathsf{epoch}$, keyed by $\mathsf{nk}$ | <!--fig:message_nullifier_blake3_bytes-->36<!--/fig--> bytes (<!--fig:message_nullifier_blake3_calls-->1<!--/fig-->) | <!--fig:message_nullifier_blake2b_bytes-->68<!--/fig--> bytes (<!--fig:message_nullifier_blake2b_calls-->1<!--/fig-->) | <!--fig:message_nullifier_sha3_384_bytes-->72<!--/fig--> bytes (<!--fig:message_nullifier_sha3_384_calls-->1<!--/fig-->) |
| a note commitment, $\mathsf{H^{cm}}$ | $\mathsf{pk} \,\|\, \mathsf{v} \,\|\, \rho \,\|\, \mathsf{rcm}$ | <!--fig:message_note_blake3_bytes-->104<!--/fig--> bytes (<!--fig:message_note_blake3_calls-->2<!--/fig-->) | <!--fig:message_note_blake2b_bytes-->120<!--/fig--> bytes (<!--fig:message_note_blake2b_calls-->1<!--/fig-->) | <!--fig:message_note_sha3_384_bytes-->124<!--/fig--> bytes (<!--fig:message_note_sha3_384_calls-->2<!--/fig-->) |

In the table, <!--guard:messages_calls:95dea8-->every message is one call of BLAKE2b-384. Under
BLAKE3 and under SHA3-384 every message is one call but a note commitment, which is
two.<!--/guard-->

An epoch nullifier is a pseudorandom function of $\rho$ and the epoch, keyed by the nullifier key,
however it is instantiated. Under BLAKE3 the instantiation is BLAKE3's keyed mode with $\mathsf{nk}$
as the key: the key takes the place of the chaining value, so the message is $\rho$ and the epoch
alone. Under a 384-bit hash the key is in the message,
$\mathsf{nk} \,\|\, \rho \,\|\, \mathsf{epoch}$, since BLAKE2b's keyed mode would spend a whole
block on the key. Under BLAKE2s the key is in the message too, $\mathsf{nk} \,\|\, \rho$, which is
one block, and the epoch is in the personalization with the domain separator. BLAKE2s's keyed mode
would also spend a block on the key. The epoch's width is that of Tachyon's index, which uses
20 bits of it.

## Domain separation

Each of the five functions has a domain separator of its own, written here as the superscript on its
name: $\mathsf{node}$, $\mathsf{qk}$, $\mathsf{pk}$, $\mathsf{nf}$, and $\mathsf{cm}$. So no input
to one function is an input to another, whatever the fields' widths. The separators are symbolic:
their values are not fixed here.

BLAKE3 and BLAKE2b take a domain separator at the application's level, outside the message, at no
cost. SHA3-384 does not. So under SHA3-384 each message is prefixed with a separator
of <!--fig:sha3_separator_bytes-->4<!--/fig--> bytes, which the table's bytes for it include. In
no message does <!--guard:sha3_separator_adds_no_permutation:d4bd9a-->the prefix add a Keccak
permutation.<!--/guard-->

## Hashes that Zoodles inherits

Some hashes in a Zoodles transaction belong to another protocol or scheme, and stay as they are at
every floor:

- the quantum key's derivation of ZIP 2005 [\[ZIP-2005\]](#ref-zip2005), in the
  [recovery of an Ironwood note](recovery-ironwood.md), whose keys exist already;
- Ironwood's BLAKE2b calls and Sinsemilla, in the same recovery;
- a [hardware wallet](hardware-wallets.md)'s statement; and
- a signature scheme's own hash, in a [spend authorization](spend-authorization.md).

## References

- <a id="ref-bht98"></a>[BHT98] Gilles Brassard, Peter Høyer, Alain Tapp. Quantum Cryptanalysis of
  Hash and Claw-Free Functions. LATIN 1998. <https://doi.org/10.1007/BFb0054319>
- <a id="ref-gro96"></a>[Gro96] Lov K. Grover. A Fast Quantum Mechanical Algorithm for Database
  Search. STOC 1996. <https://doi.org/10.1145/237814.237866>
- <a id="ref-zip2005"></a>[ZIP-2005] Daira-Emma Hopwood, Jack Grigg. ZIP 2005: Ironwood Quantum
  Recoverability. <https://zips.z.cash/zip-2005>
