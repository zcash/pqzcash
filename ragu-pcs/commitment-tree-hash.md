# Commitment tree rehashing

Each of the shielded pools' note commitment trees is rehashed.

For the Sapling, Orchard, and Ironwood pools that is needed for soundness. Sapling's tree is
hashed by a Pedersen hash, and Orchard's and Ironwood's by Sinsemilla. Neither is
collision-resistant against a discrete-logarithm-breaking adversary, who could then open a Merkle
path to a commitment that is not in the tree. Sprout's tree is hashed by SHA-256's compression
function, which such an adversary does not break, so for Sprout the rehashing is an optimization
to reduce circuit size.

The Sprout pool was *closed to note creation* at NU7, by [ZIP 2003](https://zips.z.cash/zip-2003).
We assume that the Sapling and Orchard pools have also been closed to note creation before
activation of the interim PQ shielded protocol. Therefore these rehashed trees are static, which
allows additional optimizations such as a Merkle cap and reduced tree depth.

The Ironwood pool's note commitment tree is also rehashed but remains dynamic. This can be
implemented as follows: immediately preceding the upgrade, nodes maintain a parallel
Ironwood-pool commitment tree using the new hash. That allows them to immediately switch over to
this rehashed tree at activation of the interim PQ shielded protocol.

The Merkle tree hash is expected to be BLAKE3 or BLAKE2b-384. BLAKE3 is a candidate because it is
the most efficient well-trusted hash function to prove in a circuit. BLAKE2b-384 is a candidate
because it is one of the most circuit-efficient 384-bit hashes. Both support keyed hashing or
personalization with no additional compressions, allowing unique addressing of each hash.

Let $\ell^{\mathsf{pool}}_{\mathsf{MerkleRehash}}$ be the length in bits of the output of the chosen
hash: 256 for BLAKE3 or 384 for BLAKE2b-384. Define
$\mathsf{MerkleRehashNode^{pool}} = \mathbb{B}^{{\kern-0.1em\tiny\mathbb{Y}}[\ell^{\mathsf{pool}}_{\mathsf{MerkleRehash}} / 8]}$.

The type of a leaf is chosen by the pool-specific statement, and is assumed to be a byte sequence.
If it is shorter than $\ell^{\mathsf{pool}}_{\mathsf{MerkleRehash}} / 8$ bytes, it is padded to that
length with zero bytes.

We assume that $\mathsf{MerkleRehashDepth^{pool}} \leq 32$ for all pools, and so a 32-bit position
is sufficient to address all leaves.

If BLAKE3 is chosen as the commitment tree hash, it will be used as follows:

$$
\mathsf{MerkleRehash^{pool}}(l, \mathsf{pos}, \mathsf{input}) =
    \textsf{BLAKE3.keyed\_hash}(\texttt{“Zcash ZIP XXXX ”} \;||\; \mathsf{poolid} \;||\;
      \mathsf{I2LEOSP}_{32}(l) \;||\; \mathsf{I2LEOSP}_{32}(\mathsf{pos}), \mathsf{input}, \ell^{\mathsf{pool}}_{\mathsf{MerkleRehash}} / 8)
$$

where:

* $\texttt{XXXX}$ is to be filled in with the relevant ZIP number (four digits with leading
  zeros as necessary).
* $\mathsf{poolid}$ is a US-ASCII-encoded string $\texttt{“Sprout”}$, $\texttt{“Sapling”}$,
  $\texttt{“Orchard”}$, or $\texttt{“Ironwood”}$ padded to 9 bytes with zero bytes.
* $l$ is the height of the hash layer, counting from $0$ for the bottom layer of hashes that
  take two leaves as input, up to $\mathsf{MerkleRehashDepth^{pool}} - 1$ for the root hash.
* $\mathsf{pos}$ is the zero-based position of the node's leftmost descendant leaf, and
  $\mathsf{input}$ is the concatenation of the left and right child hashes (or leaves in the
  case of the bottom layer).

We also define the constant $\textsf{LEAF\_TAG} = \mathtt{0xFF}$, which is distinct from any
$l$ at a nonleaf node. This may be used as the $l$ input to $\mathsf{MerkleRehash}$ in order
to compress leaf nodes if needed.

Note: $l$ is not the layer number as defined in §3.8 ‘Note Commitment Trees’, which counts
from $0$ at the root. It is $\mathsf{MerkleRehashDepth^{pool}} - 1 - \mathsf{layer}$, which is
the same encoding convention used in Sapling, Orchard, and Ironwood's original note commitment
trees.

If BLAKE2b-384 is chosen, the personalization string
$\texttt{“ZIPXXXX”} \;||\; \mathsf{truncate}_4(\mathsf{poolid}) \;||\; [l] \;||\; \mathsf{I2LEOSP}_{32}(\mathsf{pos})$
will be used instead of a keyed hash. ($l$ is guaranteed to fit into one byte, since
$\mathsf{MerkleRehashDepth^{pool}} \leq 32$.)
