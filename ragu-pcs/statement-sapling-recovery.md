# The SaplingToIronwood statement

The SaplingToIronwood statement spends notes of the Sapling pool without relying for its security on
the hardness of finding discrete logarithms, on the assumption that nobody could find them while
notes could still be added to the pool.

Sapling's note commitments are Pedersen commitments, which a discrete-logarithm-breaking adversary
can open to any note. So the statement cannot take a note from its commitment alone. It takes the
note from the note's ciphertext, which is on the chain beside the commitment, by decrypting it in
the circuit with the spender's incoming viewing key.

This page gives a first draft of the statement. It is not a specification, the model does not price
it yet, and nothing about it has been proved. [What is not settled](#what-is-not-settled) lists the
points that are open.

## The mechanism

The pool's tree is [rehashed once](commitment-tree-hash.md), after the Sapling pool has been *closed
to note creation*. A leaf of the rehashed tree holds a note commitment with its ciphertext:

$$
\mathsf{MerkleLeafHash^{Sapling}}(\mathsf{pos}, \mathsf{cm}, \mathsf{ephemeralKey}, \mathsf{C}, \mathsf{rest}) =
    \mathsf{MerkleRehash^{Sapling}}(\textsf{LEAF\_TAG}, \mathsf{pos},\; \mathsf{cm} \;||\; \mathsf{ephemeralKey} \;||\; \mathsf{C} \;||\; \mathsf{rest})
$$

Here $\mathsf{C}$ is the first 52 bytes of the note's ciphertext, and $\mathsf{rest}$ is a
digest of its other bytes, by a hash that is not yet chosen. $\mathsf{MerkleRehash}$ and
$\textsf{LEAF\_TAG}$ are as on the [commitment tree's page](commitment-tree-hash.md).

Only the first 52 bytes of the ciphertext carry the note: its lead byte, its diversifier, its
value, and its $\mathsf{rseed}$ or $\mathsf{rcm}$. The rest is the memo and the authentication tag,
which the statement does not read, so the leaf holds a digest of them.

The statement witnesses an incoming viewing key, derives the ciphertext's key from it, decrypts the
52 bytes, and accepts only if the note that they encode opens the commitment. The reasoning, which
is not a proof:

- After the pool is closed to note creation, the bytes in a leaf are fixed. A candidate
  $\mathsf{ivk}'$ gives one key and so one plaintext, and the statement accepts it only if that
  plaintext opens the commitment. So each $\mathsf{ivk}'$ is one trial.
- Before the pool was closed to note creation, the circuits never checked a ciphertext, so a sender
  could plant any bytes. But a planted ciphertext that decrypts under a second key to a note of
  another value needs that note to open the same commitment, which needed discrete logarithms at the
  time.
- So the commitment does the committing, and the ciphertext only selects the opening. No binding
  property of the encryption is needed, and the authentication tag is not checked: one ciphertext
  can be made to verify under several keys. What is needed is that the key's ChaCha20 block behaves
  as a random function of the key, when the adversary knows the key.

## The statement

The notation and the types are the protocol specification's [\[Zcash\]](#ref-zcash), and the key
derivation is ZIP 32's [\[ZIP-32\]](#ref-zip32). Inputs are indexed by $i \in \{1, 2\}$ and outputs
by $j \in \{1, 2\}$. The outputs are Ironwood notes, and their part of the statement is the
[IronwoodJoinSplit](statement-ironwood-joinsplit.md)'s. $\mathsf{MerkleRehashNode^{Sapling}}$ is the
type of the rehashed tree's hashes and $\mathsf{MerkleRehashDepth^{Sapling}}$ its depth.
$\mathsf{ChaCha20Block}_{\mathsf{K}}(c)$ is the ChaCha20 block of key $\mathsf{K}$, an all-zero
nonce, and counter $c$.

A valid instance of a SaplingToIronwood statement assures that given a primary input:

$$
\begin{array}{rl}
  ( \mathsf{rt^{rehashed}} \!\!\!\!&{\small ⦂}\; \mathsf{MerkleRehashNode^{Sapling}}, \\
    \mathsf{nf}^{\mathsf{old}}_{1..2} \!\!\!\!&{\small ⦂}\; \big(\mathbb{B}^{{\kern-0.1em\tiny\mathbb{Y}}[32]}\big)^{[2]}, \\
    \mathsf{cm}^{\mathsf{new}}_{x,1..2} \!\!\!\!&{\small ⦂}\; \{ 0\,..\,q_{\mathbb{P}}-1 \}^{[2]}, \\
    \mathsf{v^{net}} \!\!\!\!&{\small ⦂}\; \{ -2^{63}\,..\,2^{63}-1 \}, \\
    \mathsf{SigHash} \!\!\!\!&{\small ⦂}\; \mathsf{MessageHash} )
\end{array}
$$

the prover knows an auxiliary input:

$$
\begin{array}{rl}
  ( \mathsf{ask_{par}}, \mathsf{nsk_{par}} \!\!\!\!&{\small ⦂}\; \mathbb{F}_{r_{\mathbb{J}}}, \\
    \mathsf{ovk_{par}}, \mathsf{dk_{par}}, \mathsf{c_{par}} \!\!\!\!&{\small ⦂}\; \mathbb{B}^{{\kern-0.1em\tiny\mathbb{Y}}[32]}, \\
    \mathsf{index} \!\!\!\!&{\small ⦂}\; \{ 2^{31}\,..\,2^{32}-1 \}, \\
    \mathsf{path}_{1..2} \!\!\!\!&{\small ⦂}\; \big(\mathsf{MerkleRehashNode^{Sapling}}^{[\mathsf{MerkleRehashDepth^{Sapling}}]}\big)^{[2]}, \\
    \mathsf{pos}_{1..2} \!\!\!\!&{\small ⦂}\; \{ 0\,..\,2^{\mathsf{MerkleDepth^{Sapling}}}-1 \}^{[2]}, \\
    \mathsf{epk}_{1..2} \!\!\!\!&{\small ⦂}\; \mathbb{J}^{[2]}, \\
    \mathsf{C}_{1..2} \!\!\!\!&{\small ⦂}\; \big(\mathbb{B}^{{\kern-0.1em\tiny\mathbb{Y}}[52]}\big)^{[2]}, \\
    \mathsf{rest}_{1..2} \!\!\!\!&{\small ⦂}\; \mathsf{MerkleRehashNode^{Sapling}}^{[2]}, \\
    \mathsf{leadByte}_{1..2} \!\!\!\!&{\small ⦂}\; \mathbb{B}^{{\kern-0.1em\tiny\mathbb{Y}}[2]}, \\
    \mathsf{d}_{1..2} \!\!\!\!&{\small ⦂}\; \big(\mathbb{B}^{[88]}\big)^{[2]}, \\
    \mathsf{v}^{\mathsf{old}}_{1..2} \!\!\!\!&{\small ⦂}\; \{ 0\,..\,2^{64}-1 \}^{[2]}, \\
    \mathsf{r}_{1..2} \!\!\!\!&{\small ⦂}\; \big(\mathbb{B}^{{\kern-0.1em\tiny\mathbb{Y}}[32]}\big)^{[2]} )
\end{array}
$$

and the IronwoodJoinSplit's auxiliary inputs for its outputs,

such that the following conditions hold.

For the keys, once:

$$
\begin{array}{l}
\{\;\,   \text{let } I = \mathsf{PRF^{expand}_{c_{par}}}\big([\mathtt{0x11}] \,||\, \mathsf{EncodeExtSKParts}(\mathsf{ask_{par}}, \mathsf{nsk_{par}}, \mathsf{ovk_{par}}, \mathsf{dk_{par}}) \,||\, \mathsf{I2LEOSP}_{32}(\mathsf{index})\big) \\
\wedge\; \text{let } I_L \text{ be the first 32 bytes of } I \\
\wedge\; \text{let } \mathsf{ask} = \big(\mathsf{ToScalar^{Sapling}}(\mathsf{PRF^{expand}}_{I_L}([\mathtt{0x13}])) + \mathsf{ask_{par}}\big) \bmod r_{\mathbb{J}} \\
\wedge\; \text{let } \mathsf{nsk} = \big(\mathsf{ToScalar^{Sapling}}(\mathsf{PRF^{expand}}_{I_L}([\mathtt{0x14}])) + \mathsf{nsk_{par}}\big) \bmod r_{\mathbb{J}} \\
\wedge\; \text{let } \mathsf{ak} = [\mathsf{ask}]\, \mathcal{G}^{\mathsf{Sapling}} \\
\wedge\; \text{let } \mathsf{nk} = [\mathsf{nsk}]\, \mathcal{H}^{\mathsf{Sapling}} \\
\wedge\; \text{let } \mathsf{ak}{\star} = \mathsf{repr}_{\mathbb{J}}(\mathsf{ak}) \text{ and } \mathsf{nk}{\star} = \mathsf{repr}_{\mathbb{J}}(\mathsf{nk}) \\
\wedge\; \text{let } \mathsf{ivk} = \mathsf{CRH^{ivk}}(\mathsf{ak}{\star}, \mathsf{nk}{\star}) \\
\wedge\; \mathsf{ivk} \neq 0
\;\}
\end{array}
$$

For each input $i \in \{1, 2\}$:

$$
\begin{array}{l}
\{\;\,   \text{let } \mathsf{K}_i = \mathsf{KDF^{Sapling}}\big([h_{\mathbb{J}} \cdot \mathsf{ivk}]\, \mathsf{epk}_i,\; \mathsf{repr}_{\mathbb{J}}(\mathsf{epk}_i)\big) \\
\wedge\; \text{let } \mathsf{P}_i = \mathsf{C}_i \oplus \text{the first 52 bytes of } \mathsf{ChaCha20Block}_{\mathsf{K}_\mathit{i}}(1) \\
\wedge\; \mathsf{P}_i = [\mathsf{leadByte}_i] \;||\; \mathsf{LEBS2OSP}_{88}(\mathsf{d}_i) \;||\; \mathsf{I2LEOSP}_{64}(\mathsf{v}^{\mathsf{old}}_i) \;||\; \mathsf{r}_i \\
\wedge\; \mathsf{leadByte}_i \in \{ \mathtt{0x01}, \mathtt{0x02} \} \\
\wedge\; \text{let } \mathsf{g_d}_i = \mathsf{DiversifyHash^{Sapling}}(\mathsf{d}_i) \\
\wedge\; \mathsf{g_d}_i \neq \bot \\
\wedge\; \text{let } \mathsf{pk_d}_i = [\mathsf{ivk}]\, \mathsf{g_d}_i \\
\wedge\; \text{let } \mathsf{rcm}_i = \mathsf{LEOS2IP}_{256}(\mathsf{r}_i) \text{ if } \mathsf{leadByte}_i = \mathtt{0x01}, \text{ otherwise } \mathsf{ToScalar^{Sapling}}(\mathsf{PRF^{expand}_{r_\mathit{i}}}([\mathtt{0x04}])) \\
\wedge\; \text{let } \mathsf{cm}^{\mathsf{old}}_i = \mathsf{NoteCommit^{Sapling}_{rcm_\mathit{i}}}\big(\mathsf{repr}_{\mathbb{J}}(\mathsf{g_d}_i), \mathsf{repr}_{\mathbb{J}}(\mathsf{pk_d}_i), \mathsf{v}^{\mathsf{old}}_i\big) \\
\wedge\; \text{let } \mathsf{leaf}_i = \mathsf{MerkleLeafHash^{Sapling}}\big(\mathsf{pos}_i, \mathsf{Extract}_{\mathbb{J}^{(r)}}(\mathsf{cm}^{\mathsf{old}}_i), \mathsf{repr}_{\mathbb{J}}(\mathsf{epk}_i), \mathsf{C}_i, \mathsf{rest}_i\big) \\
\wedge\; \big(\, \mathsf{v}^{\mathsf{old}}_i = 0 \;\vee\; (\mathsf{path}_i, \mathsf{pos}_i) \textsf{ is a valid Merkle path of depth } \mathsf{MerkleRehashDepth^{Sapling}} \textsf{ from } \mathsf{leaf}_i \textsf{ to } \mathsf{rt^{rehashed}} \,\big) \\
\wedge\; \text{let } \text{ρ}{\star}_i = \mathsf{repr}_{\mathbb{J}}\big(\mathsf{MixingPedersenHash}(\mathsf{cm}^{\mathsf{old}}_i, \mathsf{pos}_i)\big) \\
\wedge\; \mathsf{nf}^{\mathsf{old}}_i = \mathsf{PRF^{nfSapling}_{nk{\star}}}(\text{ρ}{\star}_i)
\;\}
\end{array}
$$

For each output $j \in \{1, 2\}$: the conditions of the IronwoodJoinSplit for an output, with its
$\text{ρ}$ made from the input's nullifier by a [hash to the twist of Pallas](output-rho.md):

$$
\text{ρ}^{\mathsf{new}}_j = \mathsf{HashToTwist}_x(\texttt{“Sapling”}, \mathsf{nf}^{\mathsf{old}}_j)
$$

For balance, over the integers:

$$
\mathsf{v}^{\mathsf{old}}_1 + \mathsf{v}^{\mathsf{old}}_2 = \mathsf{v^{net}} + \mathsf{v}^{\mathsf{new}}_1 + \mathsf{v}^{\mathsf{new}}_2
$$

$\mathsf{SigHash}$ is not used in any condition. The proof is a signature of knowledge of the
auxiliary input on it.

## Why each condition is there

- **The keys.** Sapling's $\mathsf{ivk}$ is a BLAKE2s hash of $\mathsf{ak}$ and $\mathsf{nk}$, so a
  witnessed $\mathsf{ak}$ and $\mathsf{nk}$ would already fix a note's nullifier, and balance would
  hold. But a holder of the full viewing key could then find $\mathsf{ask}$ as a discrete logarithm
  and spend. So the statement derives $\mathsf{ask}$ and $\mathsf{nsk}$ by hashing. ZIP 32's
  Sapling keys are not derived as the protocol specification's key components are: a child's
  $\mathsf{ask}$ is its parent's plus a hash output. So the key binding is a proof of one ZIP 32
  step from the parent's key.
- **Decryption.** The shared secret, the key derivation, and one ChaCha20 block give the 52 bytes
  that encode the note, as under [The mechanism](#the-mechanism).
- **The diversified base.** $\mathsf{g_d}$ is computed from the plaintext's diversifier. If it were
  a free witness, then for a fixed $\mathsf{ivk}$ another $\mathsf{g_d}$ would change the
  commitment's opening without changing $\mathsf{rcm}$.
- **The commitment's randomness.** A note from before Canopy carries $\mathsf{rcm}$ in its
  plaintext, with lead byte $\mathtt{0x01}$. A later note carries $\mathsf{rseed}$, with lead byte
  $\mathtt{0x02}$, and $\mathsf{rcm}$ is derived from it.
- **The nullifier** is the Sapling pool's own, in the pool's own nullifier set, so that a note spent
  before the pool was closed to note creation cannot be recovered as well. It takes the note's
  position in the Sapling tree, which the rehashed tree keeps.
- **Not checked**: the authentication tag, and the memo. The statement's checks are meant to be a
  subset of what recipients' wallets checked. A check stricter than theirs would let a sender,
  before the pool was closed to note creation, pay with a note that recovery rejects.

## What is not settled

- **The shape.** Two notes in and two Ironwood notes out is the IronwoodJoinSplit's shape, taken
  here so that the statements can be compared. It has not been decided for recovery.
- **An output's $\text{ρ}$.** The [hash to the twist](output-rho.md) has its own list of what is
  not settled.
- **Which lead bytes are accepted where.** Canopy's activation is a position in the tree, so the
  lead byte that is allowed could follow the leaf's position, or both could be allowed anywhere.
- **Notes at internal addresses**, which need one more ZIP 32 step of the kind.
- **A wallet that holds an account's key without its parent.** The key binding above needs the
  parent's key. Whether such a wallet can be served at all is open.
- **The leaf's hash and the tree's**, and the tree's depth.
- **Closing the pool to note creation.** What consensus must enforce for the Sapling pool before
  this statement is used: that no note is added to its tree, and that the old protocol's spends are
  no longer accepted once their proofs and signatures can be forged.
- **The argument.** It is to have the shape of ZIP 2005's [\[ZIP-2005\]](#ref-zip2005) informal
  argument for the binding of note commitments, with decryption under a fresh key in the place of
  its hash, and the ChaCha permutation modelled directly, since the adversary knows the key. Before
  any argument, more attempts to break the mechanism.
- **Small-order points.** The Spend statement checks that $\mathsf{g_d}$ and $\mathsf{ak}$ are not
  of small order. What this statement needs of $\mathsf{epk}$, $\mathsf{g_d}$, and $\mathsf{ak}$ is
  not worked out.
- **Cost.** A first estimate by hand, with Jubjub's arithmetic priced as Pallas's, was about a
  million digits an input for the decryption in Kishu, most of it the shared secret's
  variable-base multiplication. The model has no ChaCha20 block and no arithmetic over Jubjub's
  field yet.

## References

- <a id="ref-zcash"></a>[Zcash] Daira-Emma Hopwood, Sean Bowe, Taylor Hornby, Nathan Wilcox. Zcash
  Protocol Specification. <https://zips.z.cash/protocol/protocol.pdf>
- <a id="ref-zip32"></a>[ZIP-32] Jack Grigg, Daira-Emma Hopwood. ZIP 32: Shielded Hierarchical
  Deterministic Wallets. <https://zips.z.cash/zip-0032>
- <a id="ref-zip2005"></a>[ZIP-2005] Daira-Emma Hopwood, Jack Grigg. ZIP 2005: Ironwood Quantum
  Recoverability. <https://zips.z.cash/zip-2005>
