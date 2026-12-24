# The SproutToIronwood statement

The SproutToIronwood statement spends notes of the Sprout pool without relying for its security on
the hardness of finding discrete logarithms. Sprout's keys, note commitments, and nullifiers are all
made with SHA-256, so the statement needs nothing from Sprout that an attack on discrete logarithms
would break.

This page gives a first draft of the statement. It is not a specification, and nothing about it has
been proved. [What the model charges](#what-the-model-charges) is a first count. [What is not
settled](#what-is-not-settled) lists the points that are open.

The notation and the types are the protocol specification's [\[Zcash\]](#ref-zcash).
$\mathsf{PRF^{addr}}$, $\mathsf{PRF^{nfSprout}}$, and $\mathsf{NoteCommit^{Sprout}}$ are as
it defines them. Inputs are indexed by $i \in \{0, 1\}$ and outputs by $j \in \{0, 1\}$. The
outputs are Ironwood notes, and their part of the statement is the output side of the
[IronwoodJoinSplit](statement-ironwood-joinsplit.md).

The Sprout pool was *closed to note creation* at NU7, which disallowed version 4 transactions
[\[ZIP-2003\]](#ref-zip2003), the last format that could hold a JoinSplit. So its note commitment
tree is static, and no JoinSplit proof is accepted any longer. It is [rehashed
once](commitment-tree-hash.md). A leaf of the rehashed tree holds a 32-byte note commitment alone,
since the statement reads nothing of a Sprout note's ciphertext. The commitment tree's page [defines
a valid Merkle path](commitment-tree-hash.md#merkle-paths) in that tree. An entry of a path is
$\bot$ where the node on the path has no sibling.

## The statement

A nullifier is taken here as 32 bytes, the output of $\mathsf{SHA256Compress}$ in the order that it
gives them, which is how implementations take it. The protocol specification types a Sprout
nullifier as a sequence of bits and encodes it as bytes without giving the order. That is an
error in the specification, which will be corrected to the type used here.

A valid instance of a SproutToIronwood statement assures that given a primary input:

$$
\begin{array}{rl}
  ( \mathsf{rt^{Sprout}} \!\!\!\!&{\small ⦂}\; \mathsf{MerkleRehashNode^{Sprout}}, \\
    \mathsf{nf}^{\mathsf{old}}_{0..1} \!\!\!\!&{\small ⦂}\; \big(\mathbb{B}^{{\kern-0.1em\tiny\mathbb{Y}}[32]}\big)^{[2]}, \\
    \mathsf{cm}^{\mathsf{new}}_{x,0..1} \!\!\!\!&{\small ⦂}\; \{ 0\,..\,q_{\mathbb{P}}-1 \}^{[2]}, \\
    \mathsf{v}^{\textit{SproutPoolBalance}} \!\!\!\!&{\small ⦂}\; \{ -2^{63}\,..\,2^{63}-1 \}, \\
    \mathsf{v}^{\textit{IronwoodPoolBalance}} \!\!\!\!&{\small ⦂}\; \{ -2^{63}\,..\,2^{63}-1 \}, \\
    \mathsf{SigHash} \!\!\!\!&{\small ⦂}\; \mathsf{MessageHash} )
\end{array}
$$

the prover knows an auxiliary input:

$$
\begin{array}{rl}
  ( \mathsf{path}_{0..1} \!\!\!\!&{\small ⦂}\; \big((\mathsf{MerkleRehashNode^{Sprout}} \cup \{\bot\})^{[\mathsf{MerkleRehashDepth^{Sprout}}]}\big)^{[2]}, \\
    \mathsf{pos}_{0..1} \!\!\!\!&{\small ⦂}\; \{ 0\,..\,2^{\mathsf{MerkleRehashDepth^{Sprout}}}-1 \}^{[2]}, \\
    \mathsf{a_{sk}}^{\mathsf{old}}_{0..1} \!\!\!\!&{\small ⦂}\; \big(\mathbb{B}^{[\ell_{\mathsf{a_{sk}}}]}\big)^{[2]}, \\
    \mathsf{v}^{\mathsf{old}}_{0..1} \!\!\!\!&{\small ⦂}\; \{ 0\,..\,2^{\ell_{\mathsf{value}}}-1 \}^{[2]}, \\
    \text{ρ}^{\mathsf{old}}_{0..1} \!\!\!\!&{\small ⦂}\; \big(\mathbb{B}^{[\ell_{\mathsf{PRFSprout}}]}\big)^{[2]}, \\
    \mathsf{rcm}^{\mathsf{old}}_{0..1} \!\!\!\!&{\small ⦂}\; \mathsf{NoteCommit^{Sprout}.Trapdoor}^{[2]} )
\end{array}
$$

and the IronwoodJoinSplit's auxiliary inputs for its outputs,

such that the following conditions hold.

For each input $i \in \{0, 1\}$:

$$
\begin{array}{l}
\{\;\,   \text{let } \mathsf{a_{pk}}^{\mathsf{old}}_i = \mathsf{PRF^{addr}_{a_{sk}{}^{old}_\mathit{i}}}(0) \\
\wedge\; \text{let } \mathsf{cm}^{\mathsf{old}}_i = \mathsf{NoteCommit^{Sprout}_{rcm^{old}_\mathit{i}}}(\mathsf{a_{pk}}^{\mathsf{old}}_i, \mathsf{v}^{\mathsf{old}}_i, \text{ρ}^{\mathsf{old}}_i) \\
\wedge\; \big(\, \mathsf{v}^{\mathsf{old}}_i = 0 \;\vee\; (\mathsf{path}_i, \mathsf{pos}_i) \textsf{ is a valid Merkle path of depth } \mathsf{MerkleRehashDepth^{Sprout}} \textsf{ from } \mathsf{cm}^{\mathsf{old}}_i \textsf{ to } \mathsf{rt^{Sprout}} \,\big) \\
\wedge\; \mathsf{nf}^{\mathsf{old}}_i = \mathsf{PRF^{nfSprout}_{a_{sk}{}^{old}_\mathit{i}}}(\text{ρ}^{\mathsf{old}}_i)
\;\}
\end{array}
$$

For each output $j \in \{0, 1\}$: the conditions of the IronwoodJoinSplit for an output, with its
$\text{ρ}$ made from the input's nullifier by a [hash to the twist of Pallas](output-rho.md):

$$
\text{ρ}^{\mathsf{new}}_j = \mathsf{HashToTwist}_x(\texttt{“Sprout”}, \mathsf{nf}^{\mathsf{old}}_j)
$$

For balance, over the integers:

$$
\begin{array}{l}
\{\;\,   \mathsf{v}^{\textit{SproutPoolBalance}} = \mathsf{v}^{\mathsf{old}}_0 + \mathsf{v}^{\mathsf{old}}_1 \\
\wedge\; \mathsf{v}^{\textit{IronwoodPoolBalance}} = -(\mathsf{v}^{\mathsf{new}}_0 + \mathsf{v}^{\mathsf{new}}_1)
\;\}
\end{array}
$$

A pool's balance value is the net value that leaves that pool, as in the protocol specification. So
$\mathsf{v}^{\textit{SproutPoolBalance}}$ is the value that leaves the Sprout pool, which is not
negative, and $\mathsf{v}^{\textit{IronwoodPoolBalance}}$ is not positive, since value only enters
the Ironwood pool here. Their sum is the net value that leaves the shielded pools altogether.

$\mathsf{SigHash}$ is not used in any condition. The proof is a signature of knowledge of the
auxiliary input on it.

## Flow diagram for the SproutToIronwood statement

This diagram shows, approximately, the derivation of a Sprout note's paying key, commitment, and
nullifier, as the statement enforces it for each input. It follows the flow diagram for the Orchard
protocol in ZIP 2005 [\[ZIP-2005\]](#ref-zip2005). It omits type conversions, so it is not precise
enough to be used directly as a guide for an implementation.

```mermaid
---
title: "Key to flow diagrams"
config:
  flowchart:
    diagramPadding: 24
---
graph BT
  classDef default stroke:#111111;
  classDef func fill:#d0ffb8;
  classDef sensitive fill:#ffb0b0;

  key([sensitive key]):::sensitive ~~~ function:::func
  value([value]) ~~~ cond{{conditional value}}
  dummyA( ) -->|in the JoinSplit statement| dummyB( )
  dummyC( ) ==>|only in this statement| dummyD( )
```

A thin line is a derivation that the Sprout protocol's JoinSplit statement enforces as well. A bold
line is one that only this statement enforces, which here is the Merkle path in the rehashed tree.

```mermaid
graph BT
  classDef default stroke:#111111;
  classDef func fill:#d0ffb8;
  classDef sensitive fill:#ffb0b0;
  classDef circuit stroke:#000000, fill:#fffff0;
  classDef spacer opacity:0;
  %% The order of the lines below sets the layout, so it is not to be tidied.

  Input:::circuit
  subgraph Input["<div style='margin:1.1em;font-size:20px'><b>SproutToIronwood per-input</b></div>"]
    direction BT
    path([path])
    pos([pos])
    top2( ):::spacer
    NoteCommit["NoteCommit<sup>Sprout</sup>"]:::func
    Path[Merkle path check]:::func
    PRFnf["PRF<sup>nfSprout</sup>"]:::func
    ask([a<sub>sk</sub>]):::sensitive
    rcm([rcm])
    top1( ):::spacer
    v([#8239;v#8239;])
    cm([cm])
    apk([a<sub>pk</sub>])
    nf([nf])
    rt([rt<sup>Sprout</sup>])
    rho([#8239;ρ#8239;])
    PRFaddr["PRF<sup>addr</sup>"]:::func
    rcm --> NoteCommit
    nf ~~~ top1
    NoteCommit --> cm
    v --> NoteCommit
    apk --> NoteCommit
    rt ~~~ top2
    PRFnf --> nf
    path ==> Path
    pos ==> Path
    Path ==> rt
    ask --> PRFaddr
    rho --> PRFnf
    PRFaddr --> apk
    cm ==> Path
    rho --> NoteCommit
    ask --> PRFnf
  end
```

The outputs are the IronwoodJoinSplit's. [Its
page](statement-ironwood-joinsplit.md#flow-diagram-for-the-ironwoodjoinsplit-statement) has their
diagram, in which an output's $\text{ρ}$ is an input's nullifier. Here it is the hash to the twist
of that nullifier.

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
of a note to its commitment, and of a spender to the note's paying key, rests on SHA-256 as it
always did in Sprout. The [SaplingToIronwood](statement-sapling-recovery.md) and
[OrchardToIronwood](statement-orchard-recovery.md) statements have to decrypt a note's ciphertext to
bind the note. This one does not.

## What the model charges

The model counts the circuit from its operations, as it counts the
[IronwoodJoinSplit](statement-ironwood-joinsplit.md#what-the-model-charges). The table below is in
the same digits: Kishu's as its one proof has it, with multiplications
by <!--fig:ijs_kishu_route-->fingerprint<!--/fig-->. It is the same at every [security
floor](security-floors.md), since the [rehashed trees' hash](commitment-tree-hash.md) is BLAKE3 at
each.

| Part | Operations | Digits |
|---|---|---|
| An input, but for its path (each of two) | <!--fig:sprout_ironwood_ops_input-->four SHA-256 compressions ($\mathsf{PRF^{addr}}$, $\mathsf{PRF^{nfSprout}}$, and two for $\mathsf{NoteCommit^{Sprout}}$)<!--/fig--> | <!--fig:sprout_ironwood_input_digits-->60,640<!--/fig--> |
| An input's path (each of two) | <!--fig:sprout_ironwood_tree_height-->27<!--/fig--> levels of a tree that takes no more notes, from a leaf that is not hashed | <!--fig:sprout_ironwood_path_digits-->158,993<!--/fig--> |
| An output's $\text{ρ}$ (each of two) | two BLAKE2b compressions and a reduction, for the hash to the field; and <!--fig:sprout_ironwood_rho_mults-->42<!--/fig--> field multiplications, for the map and the isogeny | <!--fig:sprout_ironwood_rho_digits-->81,293<!--/fig--> |
| An output (each of two) | <!--fig:ijs_ops_output-->three BLAKE2b compressions ($\text{ψ}$, and two for $\mathsf{rcm}$); 109 Sinsemilla chunks; one fixed-base multiplication ($\mathsf{NoteCommit}$'s randomness); two reductions of hash outputs<!--/fig--> | <!--fig:sprout_ironwood_output_digits-->223,242<!--/fig--> |
| Balance | a range check of each of the five values | <!--fig:sprout_ironwood_balance_digits-->110<!--/fig--> |
| Dummy inputs and points of the curve | <!--fig:sprout_ironwood_check_mults-->14<!--/fig--> field multiplications: one for each input's path, and three for each of four points | <!--fig:sprout_ironwood_checks_digits-->1,190<!--/fig--> |
| **Total** | | <!--fig:sprout_ironwood_total_digits-->1,049,636<!--/fig--> |

That is <!--fig:sprout_ironwood_over_ijs_pct-->47<!--/fig-->% of the IronwoodJoinSplit's digits.

Three of these charges are not final:

- **The path** is charged as the model's tree for a pool that takes no more notes, at
  its <!--fig:sprout_ironwood_tree_height-->27<!--/fig--> levels, with no hash of the leaf. That
  depth is taken for now. The number of commitments in the Sprout pool's tree has not been looked
  up, and the depth that it needs might be less.
- **The hash to the twist** is <!--fig:sprout_ironwood_rho_mults-->42<!--/fig--> multiplications by
  a count by hand from the specification's algorithm, with no gadget written. The hash to the field
  is two BLAKE2b compressions, since its second element is not used.
- **The values' range checks** are five, as in the IronwoodJoinSplit. An input's value is already
  64 bits of the note commitment's message, so its check may be saved. The statement now has two
  public balance values where the count has one, so a sixth range check is not counted.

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
- <a id="ref-zip2005"></a>[ZIP-2005] Daira-Emma Hopwood, Jack Grigg. ZIP 2005: Ironwood Quantum
  Recoverability. <https://zips.z.cash/zip-2005>
- <a id="ref-zip2003"></a>[ZIP-2003] Daira-Emma Hopwood. ZIP 2003: Disallow version 4
  transactions. <https://zips.z.cash/zip-2003>
