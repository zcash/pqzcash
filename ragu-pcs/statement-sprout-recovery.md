# The SproutToIronwood statement

The SproutToIronwood statement spends notes of the Sprout pool without relying for its security on
the hardness of finding discrete logarithms. Sprout's keys, note commitments, and nullifiers are all
made with SHA-256, so the statement needs nothing from Sprout that an attack on discrete logarithms
would break.

This page gives a first draft of the statement. It is not a specification, the model does not
price it yet, and nothing about it has been analysed. [What is not settled](#what-is-not-settled)
lists the points that are open.

The notation and the types are the protocol specification's [\[Zcash\]](#ref-zcash).
$\mathsf{PRF^{addr}}$, $\mathsf{PRF^{nfSprout}}$, and $\mathsf{NoteCommit^{Sprout}}$ are as
it defines them. Inputs are indexed by $i \in \{1, 2\}$ and outputs by $j \in \{1, 2\}$. The
outputs are Ironwood notes, and their part of the statement is the output side of the
[IronwoodJoinSplit](statement-ironwood-joinsplit.md).

The Sprout pool was *closed to note creation* at NU7, which disallowed version 4 transactions
[\[ZIP-2003\]](#ref-zip2003), the last format that could hold a JoinSplit. So its note commitment
tree is static, and no JoinSplit proof is accepted any longer. It is
[rehashed once](commitment-tree-hash.md). A leaf of the rehashed tree holds a 32-byte note
commitment alone, since the statement reads nothing of a Sprout note's ciphertext. If a
384-bit hash is chosen, the note commitment is zero-padded to 48 bytes in each Merkle tree
leaf.

## The statement

A nullifier is taken here as 32 bytes, the output of $\mathsf{SHA256Compress}$ in the order that it
gives them, which is how implementations take it. The protocol specification types a Sprout
nullifier as a sequence of bits and encodes it as bytes without giving the order. That is an
error in the specification, which will be corrected to the type used here.

A valid instance of a SproutToIronwood statement assures that given a primary input:

$$
\begin{array}{rl}
  ( \mathsf{rt^{Sprout}} \!\!\!\!&{\small ⦂}\; \mathsf{MerkleRehashNode^{Sprout}}, \\
    \mathsf{nf}^{\mathsf{old}}_{1..2} \!\!\!\!&{\small ⦂}\; \big(\mathbb{B}^{{\kern-0.1em\tiny\mathbb{Y}}[32]}\big)^{[2]}, \\
    \mathsf{cm}^{\mathsf{new}}_{x,1..2} \!\!\!\!&{\small ⦂}\; \{ 0\,..\,q_{\mathbb{P}}-1 \}^{[2]}, \\
    \mathsf{v^{net}} \!\!\!\!&{\small ⦂}\; \{ -2^{63}\,..\,2^{63}-1 \}, \\
    \mathsf{SigHash} \!\!\!\!&{\small ⦂}\; \mathsf{MessageHash} )
\end{array}
$$

the prover knows an auxiliary input:

$$
\begin{array}{rl}
  ( \mathsf{path}_{1..2} \!\!\!\!&{\small ⦂}\; \big(\mathsf{MerkleRehashNode^{Sprout}}^{[\mathsf{MerkleRehashDepth^{Sprout}}]}\big)^{[2]}, \\
    \mathsf{pos}_{1..2} \!\!\!\!&{\small ⦂}\; \{ 0\,..\,2^{\mathsf{MerkleRehashDepth^{Sprout}}}-1 \}^{[2]}, \\
    \mathsf{a_{sk}}^{\mathsf{old}}_{1..2} \!\!\!\!&{\small ⦂}\; \big(\mathbb{B}^{[\ell_{\mathsf{a_{sk}}}]}\big)^{[2]}, \\
    \mathsf{v}^{\mathsf{old}}_{1..2} \!\!\!\!&{\small ⦂}\; \{ 0\,..\,2^{\ell_{\mathsf{value}}}-1 \}^{[2]}, \\
    \text{ρ}^{\mathsf{old}}_{1..2} \!\!\!\!&{\small ⦂}\; \big(\mathbb{B}^{[\ell_{\mathsf{PRFSprout}}]}\big)^{[2]}, \\
    \mathsf{rcm}^{\mathsf{old}}_{1..2} \!\!\!\!&{\small ⦂}\; \mathsf{NoteCommit^{Sprout}.Trapdoor}^{[2]} )
\end{array}
$$

and the IronwoodJoinSplit's auxiliary inputs for its outputs,

such that the following conditions hold.

For each input $i \in \{1, 2\}$:

$$
\begin{array}{l}
\{\;\,   \text{let } \mathsf{a_{pk}}^{\mathsf{old}}_i = \mathsf{PRF^{addr}_{a_{sk}{}^{old}_\mathit{i}}}(0) \\
\wedge\; \text{let } \mathsf{cm}^{\mathsf{old}}_i = \mathsf{NoteCommit^{Sprout}_{rcm^{old}_\mathit{i}}}(\mathsf{a_{pk}}^{\mathsf{old}}_i, \mathsf{v}^{\mathsf{old}}_i, \text{ρ}^{\mathsf{old}}_i) \\
\wedge\; \big(\, \mathsf{v}^{\mathsf{old}}_i = 0 \;\vee\; (\mathsf{path}_i, \mathsf{pos}_i) \textsf{ is a valid Merkle path of depth } \mathsf{MerkleRehashDepth^{Sprout}} \textsf{ from } \mathsf{cm}^{\mathsf{old}}_i \textsf{ to } \mathsf{rt^{Sprout}} \,\big) \\
\wedge\; \mathsf{nf}^{\mathsf{old}}_i = \mathsf{PRF^{nfSprout}_{a_{sk}{}^{old}_\mathit{i}}}(\text{ρ}^{\mathsf{old}}_i)
\;\}
\end{array}
$$

For each output $j \in \{1, 2\}$: the conditions of the IronwoodJoinSplit for an output, with its
$\text{ρ}$ made from the input's nullifier by a [hash to the twist of Pallas](output-rho.md):

$$
\text{ρ}^{\mathsf{new}}_j = \mathsf{HashToTwist}_x(\texttt{“Sprout”}, \mathsf{nf}^{\mathsf{old}}_j)
$$

For balance, over the integers:

$$
\mathsf{v}^{\mathsf{old}}_1 + \mathsf{v}^{\mathsf{old}}_2 = \mathsf{v^{net}} + \mathsf{v}^{\mathsf{new}}_1 + \mathsf{v}^{\mathsf{new}}_2
$$

$\mathsf{SigHash}$ is not used in any condition. The proof is a signature of knowledge of the
auxiliary input on it.

## What changes from the JoinSplit statement

The conditions for an input are the JoinSplit statement's for an old note, as the protocol
specification has them:

- **Spend authority**, $\mathsf{a_{pk}} = \mathsf{PRF^{addr}_{a_{sk}}}(0)$, is kept.
- **Nullifier integrity**, $\mathsf{nf} = \mathsf{PRF^{nfSprout}_{a_{sk}}}(\text{ρ})$, is kept. The
  nullifier is the Sprout pool's own, so that a note spent by a JoinSplit cannot be recovered as
  well.
- **Merkle path validity** is kept, in the rehashed tree, with the JoinSplit's two conditions on a
  dummy note written as one: a note of value zero needs no path.
- **Non-malleability** is not kept. The JoinSplit binds a proof to its transaction by
  $\mathsf{h}_i = \mathsf{PRF^{pk}_{a_{sk}}}(i, \mathsf{h_{Sig}})$. Here the proof is a signature
  of knowledge on $\mathsf{SigHash}$, as in the IronwoodJoinSplit.
- **The outputs** are Ironwood notes, so the JoinSplit's conditions on new Sprout notes, the
  uniqueness of $\text{ρ}$ among them, are replaced by the IronwoodJoinSplit's for an output.

## Why it needs no more

A Sprout note commitment is a SHA-256 hash of the whole note with its randomness, and a paying key
is a SHA-256 hash of its spending key. Neither is a commitment or a key in a group. So the binding
of a note to its commitment, and of a spender to the note's paying key, rests on SHA-256 as it does
in Sprout today. The [SaplingToIronwood](statement-sapling-recovery.md) and
[OrchardToIronwood](statement-orchard-recovery.md) statements have to decrypt a note's ciphertext to
bind the note. This one does not.

## What is not settled

- **The shape.** Two notes in and two Ironwood notes out is the IronwoodJoinSplit's shape, taken
  here so that the statements can be compared. It has not been decided for recovery.
- **An output's $\text{ρ}$.** The [hash to the twist](output-rho.md) has its own list of what is
  not settled.
- **The tree.** The rehashed tree's hash and its depth. Sprout's own tree is hashed by SHA-256's
  compression function, which a discrete-logarithm-breaking adversary does not break, so for
  Sprout the rehashing is to reduce the circuit and not for soundness.
- **The turnstile.** How the value that leaves the Sprout pool is accounted for.
- **SHA-256's security here.** The statement rests on the collision resistance of SHA-256 and of
  its compression function, and on the functions $\mathsf{PRF^{addr}}$ and
  $\mathsf{PRF^{nfSprout}}$, against a quantum adversary. That has not been analysed for this use.
- **Cost.** The model has SHA-256 compressions in every arithmetization, and does not price this
  statement yet.

## References

- <a id="ref-zcash"></a>[Zcash] Daira-Emma Hopwood, Sean Bowe, Taylor Hornby, Nathan Wilcox. Zcash
  Protocol Specification. <https://zips.z.cash/protocol/protocol.pdf>
- <a id="ref-zip2003"></a>[ZIP-2003] Daira-Emma Hopwood. ZIP 2003: Disallow version 4
  transactions. <https://zips.z.cash/zip-2003>
