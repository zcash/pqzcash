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
activation of the interim PQ shielded protocol. The rehashing of a closed pool's tree drops
everything that was appended after the pool's closure, so we do not assume that nothing is appended
between closure and activation. Therefore these rehashed trees are static, which allows additional
optimizations such as a Merkle cap and reduced tree depth.

The Ironwood pool's note commitment tree is also rehashed but remains dynamic. This can be
implemented as follows: immediately preceding the upgrade, nodes maintain a parallel
Ironwood-pool commitment tree using the new hash. That allows them to immediately switch over to
this rehashed tree at activation of the interim PQ shielded protocol.

An anchor in the interim PQ shielded protocol must be the root of a pool's rehashed tree at the end
of the block preceding activation, or of a later block. For a pool that is closed to note creation,
that is the root of its static tree.

A rehashed tree is well defined at the end of each earlier block as well, but a full node has no
index of those roots. Computing one would take $O(n)$ hashes for the $n$ leaves, and up to
$\mathsf{MerkleRehashDepth^{pool}}$ more for each earlier block. A full node also need not have kept
the earlier note commitments, or what else the leaves of the Sapling and Orchard pools' rehashed
trees hold: each note's ephemeral key and the first 52 bytes of its ciphertext, and for an Orchard
note its $\text{ρ}$, the nullifier that the note's action revealed. Without those, it could not
compute the index at all. The index could be downloaded, but it would be undesirable to need that.

The Merkle tree hash is BLAKE3, at every security level. It is the most efficient well-trusted hash
function to prove in a circuit, and its keyed mode takes a key with no additional compression,
which allows unique addressing of each hash.

A hash with a longer digest, such as BLAKE2b-384, was considered for the higher security levels and
is not used. The reason is different for the trees of the pools that are closed and for the tree
that still grows.

- **The trees of the closed pools.** Once a pool is closed to note creation, nobody chooses a leaf
  that can be spent from, since the rehashing drops everything that was appended after closure. So
  an attack on the rehashed tree has to find a second input for a hash that is already in it, and a
  digest of 256 bits is as strong against that as it is for one hash. That holds because every hash
  in the trees has an address of its own, in the key: its pool, its layer, and its position. So the
  number of targets is not multiplied across positions, and an attack on one hash is no easier for
  there being many hashes in the trees. That is why they are addressed so.
- **The Ironwood pool's tree**, which still grows. There whoever adds notes chooses leaves, so an
  attack can be a collision, and a digest of 256 bits gives about 128 bits against one. Addressing
  does not change that: a collision has no target, so there was no number of targets to multiply. A
  digest of 384 bits would raise that bound, and it is not used because the bound it would raise is
  not the one that limits the pool.

  What a collision in the tree gives an attacker is a path to a leaf that was never added, so a note
  that was never paid for. A collision between two note commitments gives the same thing by another
  route: one commitment that is added as a note of a small value and spent as a note of a large one.
  A note commitment is one element of a group of about $2^{254}$ elements, with its randomness a
  hash of the note. So two notes with one commitment are found in about $2^{127}$ work, by a search
  that needs no discrete logarithm. That is no harder than the collision in the tree, and the
  statements cannot make a note commitment longer. ZIP 2005's bounds for the binding of a note and
  for a nullifier are of the same size.

The leaves of the closed pools' trees are bounded in the same way. A Sprout leaf is a note
commitment of 256 bits. A Sapling or Orchard leaf is a hash of 256 bits, and the note
commitment that it hashes is one field element.

### What has been analysed

Giving each hash an address of its own is the technique of the hash-based signature schemes, where
it is analysed exactly. XMSS-T introduced it and proved a bound that does not degrade with the
number of hashes [\[HRS2016\]](#ref-hrs2016). SPHINCS+ has it as a tweakable hash function whose
tweak is an address, with a tight proof [\[HK2022\]](#ref-hk2022) that has been machine-checked
[\[BDHMS2024\]](#ref-bdhms2024). Those proofs are of properties of the second-preimage kind, for
trees whose every node is made honestly, which is the closed pools' case.

For a tree whose leaves an adversary chooses, the position of a leaf is bound by the collision
resistance of the hash, which is the standard argument for a Merkle tree as a vector commitment. We
know of no exact analysis of a tree that is both keyed by position and still growing with chosen
leaves. The claim here needs none beyond that standard argument, since for the Ironwood pool's tree
it is only that the tree is no weaker than its leaves.

The hash of a proof's transcript is not affected: it is still chosen by the security level, so the
proof system is the same for these statements as for any other.

Define
$\mathsf{MerkleRehashNode^{pool}} = \mathbb{B}^{{\kern-0.1em\tiny\mathbb{Y}}[32]} \cup \{[\,]\}$. A
hash is 32 bytes. The empty byte sequence $[\,]$ is the root of an empty subtree, as defined below.

A leaf is 32 bytes as a hash is. What a leaf holds is chosen by the
pool-specific statement. It is a note commitment for the Sprout pool, and a hash for each of the
other pools.

We assume that $\mathsf{MerkleRehashDepth^{pool}} \leq 32$ for all pools, and so a 32-bit position
is sufficient to address all leaves.

For each pool that is closed to note creation, we assume that
$\{ 0\,..\,2^{\mathsf{MerkleRehashDepth^{pool}}}-1 \}$ covers the positions used until the pool was
closed. For the Sapling and Orchard pools, that is at the activation of the interim PQ shielded
protocol if it is not earlier. The Ironwood pool is not closed, and its rehashed tree has the depth
of its original tree.

It is used as follows:

$$
\begin{array}{l}
\mathsf{MerkleRehash^{pool}}(l, \mathsf{pos}, \mathsf{input}) = \\
\qquad \textsf{BLAKE3.keyed\_hash}(\texttt{“Zcash ZIP XXXX ”} \;||\; \mathsf{poolid} \;||\; \\
\qquad\qquad \mathsf{I2LEOSP}_{32}(l) \;||\; \mathsf{I2LEOSP}_{32}(\mathsf{pos}),\; \mathsf{input},\; 32)
\end{array}
$$

where:

* $\texttt{XXXX}$ is to be filled in with the relevant ZIP number (four digits with leading
  zeros as necessary).
* $\mathsf{poolid}$ is a US-ASCII-encoded string $\texttt{“Sprout”}$, $\texttt{“Sapling”}$,
  $\texttt{“Orchard”}$, or $\texttt{“Ironwood”}$ padded to 9 bytes with zero bytes.
* $l$ is the height of the hash layer, counting from $0$ for the bottom layer of hashes that
  take leaves as input, up to $\mathsf{MerkleRehashDepth^{pool}} - 1$ for the root hash.
* $\mathsf{pos}$ is the zero-based position of the node's leftmost descendant leaf.
* $\mathsf{input}$ is the concatenation of the roots of the node's left and right subtrees. The root
  of a subtree that is one leaf is the leaf. The root of an empty subtree is defined to be the empty
  byte sequence, $[\,]$. A tree fills from the left, so a node's right subtree may be empty where
  its left one is not, and then $\mathsf{input}$ is the left subtree's root alone. So one rule
  covers a node with a right child and a node without one, and the two are separated by the length
  of $\mathsf{input}$. An empty subtree is not hashed: its root is the empty byte sequence, and not
  a hash of it. The root of a completely empty tree is the empty byte sequence as well. That case
  does not occur for the existing pools: the Ironwood pool is not empty when its tree is rehashed.
  It might occur for a new pool. A protocol for such a pool would need an anchor field that can hold
  the empty byte sequence, and the encoding of that is not specified here.

An empty subtree's root is not a hash because of the position in each hash's key. In a tree whose
hashes are personalized only by level, the roots of the empty subtrees of each depth can be cached.
With a position as well, every empty subtree would have a hash of its own. So that optimization does
not work, and the empty part of the tree would have to be hashed explicitly. With the empty byte
sequence as the root of an empty subtree, no node of the empty part is hashed at all. This approach
also avoids needing to define an $\mathsf{Uncommitted}$ sentinel.

We also define the constant $\textsf{LEAF\_TAG} = \mathtt{0xFF}$, which is distinct from any
$l$ at a nonleaf node. This may be used as the $l$ input to $\mathsf{MerkleRehash}$ in order
to compress leaf nodes if needed.

Note: $l$ is not the layer number as defined in §3.8 ‘Note Commitment Trees’, which counts
from $0$ at the root. It is $\mathsf{MerkleRehashDepth^{pool}} - 1 - \mathsf{layer}$, which is
the same encoding convention used in Sapling, Orchard, and Ironwood's original note commitment
trees.

## Merkle paths

A *Merkle path* of depth $d$ is a sequence $\mathsf{path}_{0..d-1}$, with one entry for each layer
of hashes. An entry is a value of type $\mathsf{MerkleRehashNode^{pool}}$.

Let $\mathsf{M}_0$ be a leaf at position $\mathsf{pos}$, where $\mathsf{pos} < 2^d$. A path gives a
node $\mathsf{M}_l$ on each layer above it. The entry $\mathsf{path}_l$ is the sibling of
$\mathsf{M}_l$, or $[\,]$ if $\mathsf{M}_l$ has no sibling. That is the root of the subtree beside
$\mathsf{M}_l$'s in either case. At layer $0$ the sibling is a leaf, which has the type of a hash.

Let $\mathsf{pos}_l = \lfloor \mathsf{pos} / 2^{l+1} \rfloor \cdot 2^{l+1}$. That is the position of
the leftmost descendant leaf of the parent of $\mathsf{M}_l$. Bit $l$ of $\mathsf{pos}$, counting
from the least significant, says whether $\mathsf{M}_l$ is a left child or a right child. Then
$\mathsf{M}_{l+1}$ is:

* $\mathsf{MerkleRehash^{pool}}(l, \mathsf{pos}_l, \mathsf{M}_l \,||\, \mathsf{path}_l)$, if
  $\mathsf{M}_l \neq \bot$ and the bit is $0$;
* $\mathsf{MerkleRehash^{pool}}(l, \mathsf{pos}_l, \mathsf{path}_l \,||\, \mathsf{M}_l)$, if
  $\mathsf{M}_l \neq \bot$ and the bit is $1$ and $\mathsf{path}_l \neq [\,]$;
* $\bot$, otherwise.

A left child is hashed by one rule, whether or not it has a sibling. A right child always has a
sibling, so a path that gives a right child an empty one is not a path of any tree. If that
constraint fails at any layer, the $\bot$ propagates to give $\mathsf{M}_d = \bot$, which cannot
match $\mathsf{rt}$.

$(\mathsf{path}, \mathsf{pos})$ is a *valid Merkle path of depth $d$ from $\mathsf{M}_0$ to
$\mathsf{rt}$* when $\mathsf{M}_d = \mathsf{rt}$.

The tree of a pool that is closed to note creation does not take any more leaves. So the position of
its last leaf is a constant, $\mathsf{MerkleRehashLast^{pool}}$, and a recovery statement's
positions are at most that.

Which entries are empty follows from $\mathsf{pos}$ and the position of the tree's last leaf,
$\mathsf{last}$. On the last leaf's own path, the entry of layer $l$ is empty exactly when bit $l$
of $\mathsf{last}$ is $0$. For another leaf, let $k$ be the highest bit at which $\mathsf{pos}$ and
$\mathsf{last}$ differ. Above layer $k$ the two positions have the same bits, and the entry of a
layer is empty exactly when that bit is $0$. At layer $k$ and below, every node on the path has a
sibling.

A statement does not check a path's empty entries against $\mathsf{last}$. It does not need to. A
node with a right child and a node without one hash inputs of different lengths. Suppose that a path
has no sibling where the tree has one, or a sibling where the tree has none. Then it has the tree's
root only if the hash has a collision. `leafOrCollision` in
[`PQZcash/Ledger/Merkle.lean`](https://github.com/zcash/pqzcash/blob/main/PQZcash/Ledger/Merkle.lean)
is that argument. A path that has the root of a tree opens the tree's leaf at its position, or
computes a collision in the hash of a node.

## References

- <a id="ref-hrs2016"></a>[HRS2016] Andreas Hülsing, Joost Rijneveld, Fang Song. Mitigating
  Multi-Target Attacks in Hash-based Signatures. PKC 2016. <https://eprint.iacr.org/2015/1256>
- <a id="ref-hk2022"></a>[HK2022] Andreas Hülsing, Mikhail Kudinov. Recovering the Tight Security
  Proof of SPHINCS+. Asiacrypt 2022. <https://eprint.iacr.org/2022/346>
- <a id="ref-bdhms2024"></a>[BDHMS2024] Manuel Barbosa, François Dupressoir, Andreas Hülsing,
  Matthias Meijers, Pierre-Yves Strub. A Tight Security Proof for SPHINCS+, Formally
  Verified. <https://eprint.iacr.org/2024/910>
