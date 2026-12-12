# The OrchardToIronwood statement

The OrchardToIronwood statement spends notes of the Orchard pool without relying for its security on
the hardness of finding discrete logarithms, on one assumption: that nobody could find them while
notes could still be added to the pool.

Orchard notes were made before ZIP 2005 [\[ZIP-2005\]](#ref-zip2005), so the randomness of their
commitments is derived as Orchard derives it, from $\mathsf{rseed}$ and $\text{ρ}$ alone. The
statement is the [IronwoodJoinSplit](statement-ironwood-joinsplit.md)'s for an input, by ZIP 2005's
Recovery Statement, with those derivations. Whether it must also decrypt each note's ciphertext, as
the [SaplingToIronwood statement](statement-sapling-recovery.md) does, is not decided, and both
forms are given here.

This page gives a first draft, from the study's working notes. It is not a specification, the model
does not price it yet, and nothing about it has been proved. [What is not
settled](#what-is-not-settled) lists the points that are open.

## The statement, by the derivations alone

The notation, the types, and the inputs are the IronwoodJoinSplit's, and so are its conditions for
the keys, for each output, and for balance, with one change. The outputs are Ironwood notes, and an
output's $\text{ρ}$ is made from the input's nullifier by a [hash to the twist of
Pallas](output-rho.md),
$\text{ρ}^{\mathsf{new}}_j = \mathsf{HashToTwist}_x(\texttt{“Orchard”}, \mathsf{nf}^{\mathsf{old}}_j)$.
The rehashed tree is the Orchard pool's, [rehashed once](commitment-tree-hash.md) after the pool has
been *closed to note creation*.

For each input $i \in \{1, 2\}$, the conditions are the IronwoodJoinSplit's with the commitment's
randomness derived as Orchard derives it:

$$
\begin{array}{l}
\{\;\,   \text{let } \mathsf{ivk}_i = \mathsf{ivk\_int} \text{ if } \mathsf{internal}_i = 1, \text{ otherwise } \mathsf{ivk\_ext} \\
\wedge\; \text{let } \underline{\text{ρ}}^{\mathsf{old}}_i = \mathsf{I2LEOSP}_{256}(\text{ρ}^{\mathsf{old}}_i) \\
\wedge\; \text{let } \mathsf{pk_d}^{\mathsf{old}}_i = [\mathsf{ivk}_i]\, \mathsf{g_d}^{\mathsf{old}}_i \\
\wedge\; \text{let } \text{ψ}^{\mathsf{old}}_i = \mathsf{ToBase^{Orchard}}\big(\mathsf{PRF^{expand}_{rseed^{old}_\mathit{i}}}([\mathtt{0x09}] \,||\, \underline{\text{ρ}}^{\mathsf{old}}_i)\big) \\
\wedge\; \text{let } \mathsf{rcm}^{\mathsf{old}}_i = \mathsf{ToScalar^{Orchard}}\big(\mathsf{PRF^{expand}_{rseed^{old}_\mathit{i}}}([\mathtt{0x05}] \,||\, \underline{\text{ρ}}^{\mathsf{old}}_i)\big) \\
\wedge\; \text{let } \mathsf{cm}^{\mathsf{old}}_i = \mathsf{NoteCommit^{Orchard}_{rcm^{old}_\mathit{i}}}\big(\mathsf{repr}_{\mathbb{P}}(\mathsf{g_d}^{\mathsf{old}}_i), \mathsf{repr}_{\mathbb{P}}(\mathsf{pk_d}^{\mathsf{old}}_i), \mathsf{v}^{\mathsf{old}}_i, \text{ρ}^{\mathsf{old}}_i, \text{ψ}^{\mathsf{old}}_i\big) \\
\wedge\; \mathsf{cm}^{\mathsf{old}}_i \neq \bot \\
\wedge\; \big(\, \mathsf{v}^{\mathsf{old}}_i = 0 \;\vee\; (\mathsf{path}_i, \mathsf{pos}_i) \textsf{ is a valid Merkle path of depth } \mathsf{MerkleRehashDepth^{Orchard}} \textsf{ from } \mathsf{leaf}_i \textsf{ to } \mathsf{rt^{rehashed}} \,\big) \\
\wedge\; \mathsf{nf}^{\mathsf{old}}_i = \mathsf{DeriveNullifier_{nk}}(\text{ρ}^{\mathsf{old}}_i, \text{ψ}^{\mathsf{old}}_i, \mathsf{cm}^{\mathsf{old}}_i)
\;\}
\end{array}
$$

Here a leaf of the rehashed tree holds a 32-byte note commitment alone,
$\mathsf{leaf}_i = \mathsf{Extract}_{\mathbb{P}}(\mathsf{cm}^{\mathsf{old}}_i)$. If a 384-bit hash
is chosen, it is zero-padded to 48 bytes. The form below has a leaf that holds the note's ciphertext
as well.

The nullifier is the Orchard pool's own, so that a note spent before the pool was closed to note
creation cannot be recovered as well.

## What the derivations alone leave open

ZIP 2005 derives $\mathsf{rcm}$ from the whole note, with a lead byte of its own. Orchard derives it
from $\mathsf{rseed}$ and $\text{ρ}$, which leaves the address and the value out of the hash. So a
second opening of a commitment is a solution of an equation whose two sides have independent
inputs: one side is a hash of $\mathsf{rseed}'$, and the other is a function of
$\mathsf{g_d}'$ and $\mathsf{v}'$. A discrete-logarithm-breaking adversary can look for a match
between the two sides, which is a claw, at about $2^{126}$ work by the notes' estimate. So the note
is still bound, but to that bound and not to the hash's collision resistance.

Whether that is enough, or whether an argument like ZIP 2005's can be made for it with no further
heuristic, is the open question that decides between this form and the next.

## The statement, with the ciphertext

In this form a leaf of the rehashed tree holds the note commitment with the note's ciphertext, as
for Sapling:

$$
\mathsf{MerkleLeafHash^{Orchard}}(\mathsf{pos}, \mathsf{cm}, \mathsf{ephemeralKey}, \mathsf{C}, \mathsf{rest}) =
    \mathsf{MerkleRehash^{Orchard}}(\textsf{LEAF\_TAG}, \mathsf{pos},\; \mathsf{cm} \;||\; \mathsf{ephemeralKey} \;||\; \mathsf{C} \;||\; \mathsf{rest})
$$

Here $\mathsf{C}$ is the first 52 bytes of the note's ciphertext, and $\mathsf{rest}$ is a
digest of its other bytes, by a hash that is not yet chosen. $\mathsf{MerkleRehash}$ and
$\textsf{LEAF\_TAG}$ are as on the [commitment tree's page](commitment-tree-hash.md).

The statement has, for each input, the auxiliary inputs
$\mathsf{epk}_i \;{\small ⦂}\; \mathbb{P}^*$,
$\mathsf{C}_i \;{\small ⦂}\; \mathbb{B}^{{\kern-0.1em\tiny\mathbb{Y}}[52]}$,
$\mathsf{rest}_i \;{\small ⦂}\; \mathsf{MerkleRehashNode^{Orchard}}$, and
$\mathsf{d}_i \;{\small ⦂}\; \mathbb{B}^{[88]}$. The auxiliary inputs
$\mathsf{rseed}^{\mathsf{old}}_i$ and $\mathsf{v}^{\mathsf{old}}_i$ are kept, and are checked
against the decrypted plaintext, so they and the diversifier are no longer free.
$\mathsf{ChaCha20Block}_{\mathsf{K}}(c)$ is the ChaCha20 block of key $\mathsf{K}$, an all-zero
nonce, and counter $c$. Each input has these conditions before the others:

$$
\begin{array}{l}
\{\;\,   \text{let } \mathsf{K}_i = \mathsf{KDF^{Orchard}}\big([\mathsf{ivk}_i]\, \mathsf{epk}_i,\; \mathsf{repr}_{\mathbb{P}}(\mathsf{epk}_i)\big) \\
\wedge\; \text{let } \mathsf{P}_i = \mathsf{C}_i \oplus \text{the first 52 bytes of } \mathsf{ChaCha20Block}_{\mathsf{K}_\mathit{i}}(1) \\
\wedge\; \mathsf{P}_i = [\mathtt{0x02}] \;||\; \mathsf{LEBS2OSP}_{88}(\mathsf{d}_i) \;||\; \mathsf{I2LEOSP}_{64}(\mathsf{v}^{\mathsf{old}}_i) \;||\; \mathsf{rseed}^{\mathsf{old}}_i \\
\wedge\; \text{let } \mathsf{leaf}_i = \mathsf{MerkleLeafHash^{Orchard}}\big(\mathsf{pos}_i, \mathsf{Extract}_{\mathbb{P}}(\mathsf{cm}^{\mathsf{old}}_i), \mathsf{repr}_{\mathbb{P}}(\mathsf{epk}_i), \mathsf{C}_i, \mathsf{rest}_i\big)
\;\}
\end{array}
$$

The reasoning for the mechanism is on the [SaplingToIronwood
statement](statement-sapling-recovery.md#the-mechanism)'s page. As there, the authentication tag and
the memo are not checked.

### Pinning the diversified base

Decryption fixes $\mathsf{rseed}$ and $\mathsf{v}$, but for a fixed $\mathsf{ivk}$ a free
$\mathsf{g_d}$ still changes the commitment's opening without changing $\mathsf{rcm}$. So
$\mathsf{g_d}$ has to be pinned. With it pinned, a note is a function of $\mathsf{ivk}$, the
ciphertext, and $\text{ρ}$, so each query to the hash that gives $\mathsf{rcm}$ has one opening to
try. With it free, an opening is a claw between that hash and Sinsemilla's part of the commitment,
and the argument would need an assumption about the second.

**By the diversifier**, which is the way taken. The plaintext's diversifier gives the base:

$$
\mathsf{g_d}^{\mathsf{old}}_i = \mathsf{DiversifyHash^{Orchard}}(\mathsf{d}_i)
$$

$\mathsf{DiversifyHash^{Orchard}}$ is a hash to the Pallas curve. In a circuit it is three BLAKE2b
compressions for the hash to the field, two reductions, two simplified SWU maps to iso-Pallas, the
isogeny, and an addition. It needs of iso-Pallas only its equation's constants and the isogeny's
coefficients, if each mapped point is taken through the isogeny and the two are added on Pallas.
It is a new gadget, and the [hash to the twist](output-rho.md) uses the same map and isogeny.

**By the ephemeral key**, which is the alternative. A note under ZIP 212 has an ephemeral secret
that is derived from its $\mathsf{rseed}$, and the ephemeral key is that secret times the
diversified base:

$$
\begin{array}{l}
\{\;\,   \text{let } \mathsf{esk}_i = \mathsf{ToScalar^{Orchard}}\big(\mathsf{PRF^{expand}_{rseed^{old}_\mathit{i}}}([\mathtt{0x04}] \,||\, \underline{\text{ρ}}^{\mathsf{old}}_i)\big) \\
\wedge\; \mathsf{epk}_i = [\mathsf{esk}_i]\, \mathsf{g_d}^{\mathsf{old}}_i
\;\}
\end{array}
$$

That is a variable-base multiplication and a BLAKE2b compression, and it pins the base as well,
as a function of $\text{ρ}$. Computing the
shared secret as $[\mathsf{esk}]\, \mathsf{pk_d}$ without this check does not work: the shared
secret becomes free.

## What is not settled

- **Whether Orchard takes the ciphertext check.** The working position leans to it, unless an
  argument like the IronwoodJoinSplit's can be made for the derivations alone without a further
  heuristic.
- **An output's $\text{ρ}$.** The [hash to the twist](output-rho.md) has its own list of what is
  not settled.
- **The shape.** Two notes in and two Ironwood notes out is the IronwoodJoinSplit's shape, taken
  here so that the statements can be compared. It has not been decided for recovery.
- **The key binding.** Orchard's $\mathsf{Commit^{ivk}}$ is not binding against a
  discrete-logarithm-breaking adversary, so a witnessed $\mathsf{ivk}$ would give a note as many
  nullifiers as wanted. Balance needs the keys derived from $\mathsf{sk}$, as ZIP 2005's Recovery
  Statement has them and the IronwoodJoinSplit's conditions for the keys do. Whether a wallet's
  Orchard keys were all derived so is to be checked against ZIP 32.
- **The leaf's hash and the tree's**, and the tree's depth.
- **Closing the pool to note creation.** The Orchard pool is closed to deposits and still allows
  payments within it, which add notes. What consensus must enforce before this statement is used:
  that no note is added to the tree, and that the old protocol's spends are no longer accepted once
  their proofs and signatures can be forged.
- **Exceptional cases of Sinsemilla.** The IronwoodJoinSplit uses exception-excluding additions in
  Sinsemilla, with an argument about who has to hash a message that meets one. That argument is to
  be checked for notes that the Orchard circuit made.
- **The argument.** It is to have the shape of ZIP 2005's informal argument for the binding of note
  commitments. Before any argument, more attempts to break the mechanism.
- **Cost.** First estimates by hand in Kishu, for two inputs and two outputs: about the
  IronwoodJoinSplit's cost by the derivations alone, and about a million digits an input more with
  the ciphertext, before the diversified base is pinned. The model has no ChaCha20 block yet.

## References

- <a id="ref-zip2005"></a>[ZIP-2005] Daira-Emma Hopwood, Jack Grigg. ZIP 2005: Ironwood Quantum
  Recoverability. <https://zips.z.cash/zip-2005>
- <a id="ref-zcash"></a>[Zcash] Daira-Emma Hopwood, Sean Bowe, Taylor Hornby, Nathan Wilcox. Zcash
  Protocol Specification. <https://zips.z.cash/protocol/protocol.pdf>
