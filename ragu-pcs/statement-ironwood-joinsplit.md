# The IronwoodJoinSplit

The IronwoodJoinSplit is a transfer within the Ironwood pool that does not rely for its security on
the hardness of finding discrete logarithms. It has the shape of Sprout's JoinSplit: two notes in,
two notes out, and one public value, the net value that leaves the pool. Its inputs are spent as ZIP
2005's Recovery Statement spends a note [\[ZIP-2005\]](#ref-zip2005), and its outputs are Ironwood
notes as they are today. So it needs no new pool, and a wallet's addresses and keys stay as they
are. It is meant to be proved in one step, without recursion.

It is also the only statement of the interim protocol that makes an Ironwood note. Value that a
recovery statement takes out of an older pool [enters the Ironwood
pool](interim-shielded.md#recovering-into-the-ironwood-pool) through an IronwoodJoinSplit, which can
have inputs of value zero.

This page gives the statement that the model prices, and what the model charges for each of its
conditions. It is not a specification. [What is not
settled](#what-is-not-settled) lists the points that are open.

## The statement

The notation and the types are the protocol specification's, and the functions $\mathsf{H^{ask}}$,
$\mathsf{H^{nk}}$, $\mathsf{H^{rivk\_legacy}}$, $\mathsf{H^{rivk\_int}_{rivk\_ext}}$,
$\mathsf{H^{\text{ψ},Orchard}_{rseed}}$, and $\mathsf{H^{rcm,Orchard}_{rseed}}$ are those that ZIP
2005 defines or imports. Inputs are indexed by $i \in \{0, 1\}$ and outputs by $j \in \{0, 1\}$.
$\mathsf{MerkleRehashDepth^{Ironwood}}$, the depth of the rehashed commitment tree,
is <!--fig:ironwood_joinsplit_tree_height-->32<!--/fig-->, for the reasons under [Note commitment
tree](#note-commitment-tree), and $\mathsf{MerkleRehashNode^{Ironwood}}$ is the type of its hashes.
The commitment tree's page [defines a valid Merkle path](commitment-tree-hash.md#merkle-paths) in
that tree. An entry of a path is the empty byte sequence $[\,]$ where the node on the path has no
sibling.

A leaf of the tree holds a note commitment with the note's $\text{ρ}$:

$$
\mathsf{MerkleLeafHash^{Ironwood}}(\mathsf{pos}, \mathsf{cm}, \text{ρ}) = \mathsf{MerkleRehash^{Ironwood}}(\textsf{LEAF\_TAG}, \mathsf{pos},\; \mathsf{cm} \;||\; \mathsf{I2LEOSP}_{256}(\text{ρ}))
$$

$\mathsf{MerkleRehash}$ and $\textsf{LEAF\_TAG}$ are as on the [commitment tree's
page](commitment-tree-hash.md).

A valid instance of an IronwoodJoinSplit statement assures that given a primary input:

$$
\begin{array}{rl}
  ( \mathsf{rt^{rehashed}} \!\!\!\!&{\small ⦂}\; \mathsf{MerkleRehashNode^{Ironwood}}, \\
    \mathsf{nf}^{\mathsf{old}}_{0..1} \!\!\!\!&{\small ⦂}\; \mathbb{F}_{q_{\mathbb{P}}}^{[2]}, \\
    \mathsf{cm}^{\mathsf{new}}_{x,0..1} \!\!\!\!&{\small ⦂}\; \{ 0\,..\,q_{\mathbb{P}}-1 \}^{[2]}, \\
    \mathsf{v}^{\textit{IronwoodPoolBalance}} \!\!\!\!&{\small ⦂}\; \{ -2^{63}\,..\,2^{63}-1 \}, \\
    \mathsf{SigHash} \!\!\!\!&{\small ⦂}\; \mathsf{MessageHash} )
\end{array}
$$

the prover knows an auxiliary input:

$$
\begin{array}{rl}
  ( \mathsf{sk} \!\!\!\!&{\small ⦂}\; \mathbb{B}^{[\ell_{\mathsf{sk}}]}, \\
    \mathsf{path}_{0..1} \!\!\!\!&{\small ⦂}\; \big(\mathsf{MerkleRehashNode^{Ironwood}}^{[\mathsf{MerkleRehashDepth^{Ironwood}}]}\big)^{[2]}, \\
    \mathsf{pos}_{0..1} \!\!\!\!&{\small ⦂}\; \{ 0\,..\,2^{\mathsf{MerkleRehashDepth^{Ironwood}}}-1 \}^{[2]}, \\
    \mathsf{internal}_{0..1} \!\!\!\!&{\small ⦂}\; \mathbb{B}^{[2]}, \\
    \mathsf{rseed}^{\mathsf{old}}_{0..1} \!\!\!\!&{\small ⦂}\; \big(\mathbb{B}^{{\kern-0.1em\tiny\mathbb{Y}}[32]}\big)^{[2]}, \\
    \mathsf{g_d}^{\mathsf{old}}_{0..1} \!\!\!\!&{\small ⦂}\; {\mathbb{P}^*}^{[2]}, \\
    \mathsf{v}^{\mathsf{old}}_{0..1} \!\!\!\!&{\small ⦂}\; \{ 0\,..\,2^{\ell_{\mathsf{value}}}-1 \}^{[2]}, \\
    \text{ρ}^{\mathsf{old}}_{0..1} \!\!\!\!&{\small ⦂}\; \mathbb{F}_{q_{\mathbb{P}}}^{[2]}, \\
    \mathsf{g_d}^{\mathsf{new}}_{0..1} \!\!\!\!&{\small ⦂}\; {\mathbb{P}^*}^{[2]}, \\
    \mathsf{pk_d}^{\mathsf{new}}_{0..1} \!\!\!\!&{\small ⦂}\; \mathbb{P}^{[2]}, \\
    \mathsf{v}^{\mathsf{new}}_{0..1} \!\!\!\!&{\small ⦂}\; \{ 0\,..\,2^{\ell_{\mathsf{value}}}-1 \}^{[2]}, \\
    \mathsf{rseed}^{\mathsf{new}}_{0..1} \!\!\!\!&{\small ⦂}\; \big(\mathbb{B}^{{\kern-0.1em\tiny\mathbb{Y}}[32]}\big)^{[2]} )
\end{array}
$$

such that the following conditions hold.

For the keys, once:

$$
\begin{array}{l}
\{\;\,   \text{let } \mathsf{ak}^{\mathbb{P}} = [\mathsf{H^{ask}}(\mathsf{sk})]\, \mathcal{G}^{\mathsf{Orchard}} \\
\wedge\; \mathsf{ak}^{\mathbb{P}} \neq \mathcal{O}_{\mathbb{P}} \\
\wedge\; \text{let } \mathsf{ak} = \mathsf{Extract}_{\mathbb{P}}(\mathsf{ak}^{\mathbb{P}}) \\
\wedge\; \text{let } \mathsf{nk} = \mathsf{H^{nk}}(\mathsf{sk}) \\
\wedge\; \text{let } \mathsf{rivk\_ext} = \mathsf{H^{rivk\_legacy}}(\mathsf{sk}) \\
\wedge\; \text{let } \mathsf{rivk\_int} = \mathsf{H^{rivk\_int}_{rivk\_ext}}(\mathsf{ak}, \mathsf{nk}) \\
\wedge\; \text{let } \mathsf{ivk\_ext} = \mathsf{Commit^{ivk}_{rivk\_ext}}(\mathsf{ak}, \mathsf{nk}) \\
\wedge\; \text{let } \mathsf{ivk\_int} = \mathsf{Commit^{ivk}_{rivk\_int}}(\mathsf{ak}, \mathsf{nk}) \\
\wedge\; \mathsf{ivk\_ext} \notin \{0, \bot\} \\
\wedge\; \mathsf{ivk\_int} \notin \{0, \bot\}
\;\}
\end{array}
$$

For each input $i \in \{0, 1\}$:

$$
\begin{array}{l}
\{\;\,   \text{let } \mathsf{ivk}_i = \mathsf{ivk\_int} \text{ if } \mathsf{internal}_i = 1, \text{ otherwise } \mathsf{ivk\_ext} \\
\wedge\; \text{let } \underline{\text{ρ}}^{\mathsf{old}}_i = \mathsf{I2LEOSP}_{256}(\text{ρ}^{\mathsf{old}}_i) \\
\wedge\; \text{let } \mathsf{pk_d}^{\mathsf{old}}_i = [\mathsf{ivk}_i]\, \mathsf{g_d}^{\mathsf{old}}_i \\
\wedge\; \text{let } \text{ψ}^{\mathsf{old}}_i = \mathsf{H^{\text{ψ},Orchard}_{rseed^{old}_\mathit{i}}}(\underline{\text{ρ}}^{\mathsf{old}}_i) \\
\wedge\; \text{let } \mathsf{noterepr}^{\mathsf{old}}_i = \big(\mathsf{repr}_{\mathbb{P}}(\mathsf{g_d}^{\mathsf{old}}_i), \mathsf{repr}_{\mathbb{P}}(\mathsf{pk_d}^{\mathsf{old}}_i), \mathsf{v}^{\mathsf{old}}_i, \underline{\text{ρ}}^{\mathsf{old}}_i, \text{ψ}^{\mathsf{old}}_i\big) \\
\wedge\; \text{let } \mathsf{rcm}^{\mathsf{old}}_i = \mathsf{H^{rcm,Orchard}_{rseed^{old}_\mathit{i}}}(\mathsf{noterepr}^{\mathsf{old}}_i) \\
\wedge\; \text{let } \mathsf{cm}^{\mathsf{old}}_i = \mathsf{NoteCommit^{Orchard}_{rcm^{old}_\mathit{i}}}(\mathsf{noterepr}^{\mathsf{old}}_i) \\
\wedge\; \mathsf{cm}^{\mathsf{old}}_i \neq \bot \\
\wedge\; \text{let } \mathsf{leaf}_i = \mathsf{MerkleLeafHash^{Ironwood}}\big(\mathsf{pos}_i, \mathsf{Extract}_{\mathbb{P}}(\mathsf{cm}^{\mathsf{old}}_i), \text{ρ}^{\mathsf{old}}_i\big) \\
\wedge\; \big(\, \mathsf{v}^{\mathsf{old}}_i = 0 \;\vee\; (\mathsf{path}_i, \mathsf{pos}_i) \textsf{ is a valid Merkle path of depth } \mathsf{MerkleRehashDepth^{Ironwood}} \\
\qquad\qquad \textsf{from } \mathsf{leaf}_i \textsf{ to } \mathsf{rt^{rehashed}} \,\big) \\
\wedge\; \mathsf{nf}^{\mathsf{old}}_i = \mathsf{DeriveNullifier_{nk}}(\text{ρ}^{\mathsf{old}}_i, \text{ψ}^{\mathsf{old}}_i, \mathsf{cm}^{\mathsf{old}}_i)
\;\}
\end{array}
$$

For each output $j \in \{0, 1\}$:

$$
\begin{array}{l}
\{\;\,   \text{let } \text{ρ}^{\mathsf{new}}_j = \mathsf{nf}^{\mathsf{old}}_j \\
\wedge\; \text{let } \underline{\text{ρ}}^{\mathsf{new}}_j = \mathsf{I2LEOSP}_{256}(\text{ρ}^{\mathsf{new}}_j) \\
\wedge\; \text{let } \text{ψ}^{\mathsf{new}}_j = \mathsf{H^{\text{ψ},Orchard}_{rseed^{new}_\mathit{j}}}(\underline{\text{ρ}}^{\mathsf{new}}_j) \\
\wedge\; \text{let } \mathsf{noterepr}^{\mathsf{new}}_j = \big(\mathsf{repr}_{\mathbb{P}}(\mathsf{g_d}^{\mathsf{new}}_j), \mathsf{repr}_{\mathbb{P}}(\mathsf{pk_d}^{\mathsf{new}}_j), \mathsf{v}^{\mathsf{new}}_j, \underline{\text{ρ}}^{\mathsf{new}}_j, \text{ψ}^{\mathsf{new}}_j\big) \\
\wedge\; \text{let } \mathsf{rcm}^{\mathsf{new}}_j = \mathsf{H^{rcm,Orchard}_{rseed^{new}_\mathit{j}}}(\mathsf{noterepr}^{\mathsf{new}}_j) \\
\wedge\; \text{let } \mathsf{cm}^{\mathsf{new}}_j = \mathsf{NoteCommit^{Orchard}_{rcm^{new}_\mathit{j}}}(\mathsf{noterepr}^{\mathsf{new}}_j) \\
\wedge\; \mathsf{cm}^{\mathsf{new}}_j \neq \bot \\
\wedge\; \mathsf{cm}^{\mathsf{new}}_{x,j} = \mathsf{Extract}_{\mathbb{P}}(\mathsf{cm}^{\mathsf{new}}_j)
\;\}
\end{array}
$$

For balance, over the integers:

$$
\mathsf{v}^{\mathsf{old}}_0 + \mathsf{v}^{\mathsf{old}}_1 = \mathsf{v}^{\textit{IronwoodPoolBalance}} + \mathsf{v}^{\mathsf{new}}_0 + \mathsf{v}^{\mathsf{new}}_1
$$

The types carry some of the conditions. Each $\mathsf{g_d}$ is in $\mathbb{P}^*$, so it is a point
of the curve other than the identity, and each $\mathsf{pk_d}^{\mathsf{new}}$ is a point of the
curve. Each $\text{ρ}^{\mathsf{old}}$ is a field element, so its encoding is the canonical one. Each
value is in its range.

An incoming viewing key or a note commitment that is $\bot$ does not have a proof. The protocol
specification's Sinsemilla gives $\bot$ in its exceptional cases, and an adversary that can find
discrete logarithms can find such cases. So the statement does not accept them, where the Action
statement does, as [Elliptic curve operations](#elliptic-curve-operations) explains.

$\mathsf{SigHash}$ is not used in any condition. The proof is a signature of knowledge of the
auxiliary input on it.

The statement does not require its two inputs' nullifiers to differ. [Consensus accepts a nullifier
once](interim-shielded.md#a-nullifier-is-accepted-once), within a statement as well as between them,
so one note cannot be in both inputs.

## Flow diagram for the IronwoodJoinSplit statement

These diagrams show, approximately, the derivation of the Orchard protocol's keys, notes, note
commitments, and nullifiers, as the statement enforces it. They follow the flow diagram for the
Orchard protocol in ZIP 2005 [\[ZIP-2005\]](#ref-zip2005), which is of its Recovery Statement. That
statement leaves the key derivation to a signature of knowledge, and it does not have any outputs.
The diagrams omit type conversions between curve points, field elements, byte sequences, and bit
sequences, so they are not precise enough to be used directly as a guide for an implementation.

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
  dummyA( ) -->|in the Action statement| dummyB( )
  dummyC( ) ==>|only in this statement| dummyD( )
```

A thin line is a derivation that the Orchard protocol's Action statement enforces as well. A bold
line is one that only this statement enforces. The Action statement takes $\mathsf{ak}$,
$\mathsf{nk}$, $\mathsf{rivk}$, $\text{ψ}$, and $\mathsf{rcm}$ as auxiliary inputs, and its Merkle
path is in the commitment tree as that tree was built, and not in the rehashed one.

The first diagram is of one output. Its $\text{ρ}$ is an input's nullifier, which the second diagram
derives. $\mathsf{noterepr}$ stands for $\mathsf{g_d}$, $\mathsf{pk_d}$, $\mathsf{v}$, $\text{ρ}$,
and $\text{ψ}$ together. The $\mathsf{Orchard}$ superscripts on $\mathsf{H^{\text{ψ},Orchard}}$ and
$\mathsf{H^{rcm,Orchard}}$ are omitted.

```mermaid
graph BT
  classDef default stroke:#111111;
  classDef func fill:#d0ffb8;
  classDef sensitive fill:#ffb0b0;
  classDef circuit stroke:#000000, fill:#fffff0;
  classDef spacer opacity:0;
  %% The order of the lines below sets the layout, so it is not to be tidied.

  Output:::circuit
  subgraph Output["<div style='margin:1.1em;font-size:20px'><b>IronwoodJoinSplit per-output</b></div>"]
    direction BT
    gd([g<sub>d</sub>]) --> noterepr([noterepr])
    pkd([pk<sub>d</sub>]) --> noterepr
    v([#8239;v#8239;]) --> noterepr
    nf([nf<sup>old</sup>]) --> rho([#8239;ρ#8239;])
    rho --> noterepr
    rho ==> Hpsi["H<sup>ψ</sup>"]:::func
    rseed([rseed]) ==> Hpsi
    Hpsi ==> psi([#8239;ψ#8239;])
    psi --> noterepr
    noterepr ~~~ side1( ):::spacer
    side2( ):::spacer ~~~ NoteCommit:::func
    noterepr --> NoteCommit
    noterepr ==> Hrcm["H<sup>rcm</sup>"]:::func
    rseed ==> Hrcm
    Hrcm ==> rcm([rcm])
    rcm --> NoteCommit
    NoteCommit --> cm([cm])
    cm --> cmx([cm<sub>x</sub>])
    cmx ~~~ top1( ):::spacer
  end
```

The second diagram is of one input. It starts from the keys that the third diagram derives. A label
on a line into a conditional value is the condition under which the line applies. The
$\mathsf{Orchard}$ superscripts on $\mathsf{H^{\text{ψ},Orchard}}$ and $\mathsf{H^{rcm,Orchard}}$,
and the $\mathsf{Ironwood}$ superscript on $\mathsf{MerkleLeafHash^{Ironwood}}$, are omitted.

```mermaid
graph BT
  classDef default stroke:#111111;
  classDef func fill:#d0ffb8;
  classDef sensitive fill:#ffb0b0;
  classDef circuit stroke:#000000, fill:#fffff0;
  classDef spacer opacity:0;
  %% The order of the lines below sets the layout, so it is not to be tidied.

  Input:::circuit
  subgraph Input["<div style='margin:1.1em;font-size:20px'><b>IronwoodJoinSplit per-input</b></div>"]
    direction BT
    NoteCommit:::func
    DeriveNullifier:::func
    cm([cm])
    Hpsi["H<sup>ψ</sup>"]:::func
    Leaf[MerkleLeafHash]:::func
    rcm([rcm])
    ivk_int([ivk_int])
    path([path])
    rt([rt<sup>rehashed</sup>])
    psi([#8239;ψ#8239;])
    block( ):::spacer
    ivk{{ivk}}
    v([#8239;v#8239;])
    pkd([pk<sub>d</sub>])
    Hrcm["H<sup>rcm</sup>"]:::func
    Path[Merkle path check]:::func
    rseed([rseed])
    ivkmul["［ivk］g<sub>d</sub>"]:::func
    pos([pos])
    ivk_ext([ivk_ext])
    gd([g<sub>d</sub>])
    nf([nf])
    noterepr([noterepr])
    nk([nk])
    rho([#8239;ρ#8239;])
    leaf([leaf])
    rho ~~~ dummyRL( ):::spacer
    nf ~~~ top1( ):::spacer
    Hpsi ~~~ dummyL( ):::spacer
    Hpsi ==> psi
    Hpsi ~~~ block
    block ~~~ noterepr
    ivk_ext ==>|¬internal| ivk
    psi --> noterepr
    psi ~~~ dummyT( ):::spacer
    rseed ==> Hrcm
    dummyN1( ):::spacer ~~~ noterepr
    rho --> noterepr
    dummyR( ):::spacer ~~~ Hpsi
    rho ====> Hpsi
    rseed ==> Hpsi
    Path ==> rt
    ivk --> ivkmul
    rho --> DeriveNullifier
    gd --> ivkmul
    v --> noterepr
    pkd --> noterepr
    ivk_int ==>|internal| ivk
    psi --> DeriveNullifier
    rcm --> NoteCommit
    gd --> noterepr
    dummyN2( ):::spacer ~~~ noterepr
    noterepr ~~~ side1( ):::spacer
    rt ~~~ top2( ):::spacer
    nk --> DeriveNullifier
    NoteCommit --> cm
    pos ~~~ dummyP( ):::spacer
    pos ==> Path
    pos ==> Leaf
    cm ===> Leaf
    rho ==> Leaf
    leaf ==> Path
    DeriveNullifier --> nf
    cm --> DeriveNullifier
    noterepr --> NoteCommit
    Hrcm ==> rcm
    side2( ):::spacer ~~~ NoteCommit
    ivkmul --> pkd
    path ==> Path
    noterepr ==> Hrcm
    Leaf ==> leaf
  end
```

The third diagram is of the keys, which the statement derives once. This is identical to the [key
derivation for the OrchardRecovery
statement](statement-orchard-recovery.md#flow-diagram-for-the-orchardrecovery-statement).
$(\mathsf{ak}, \mathsf{nk})$ stands for the two together, as $\mathsf{H^{rivk\_int}}$ and
$\mathsf{Commit^{ivk}}$ take them.

```mermaid
graph BT
  classDef default stroke:#111111;
  classDef func fill:#d0ffb8;
  classDef sensitive fill:#ffb0b0;
  classDef circuit stroke:#000000, fill:#fffff0;
  classDef spacer opacity:0;
  %% The order of the lines below sets the layout, so it is not to be tidied.

  Keys:::circuit
  subgraph Keys["<div style='margin:1.1em;font-size:20px'><b>IronwoodJoinSplit key derivation</b></div>"]
    direction BT
    sk([sk]):::sensitive
    Hnk["H<sup>nk</sup>"]:::func
    nk([nk])
    Hask["H<sup>ask</sup>"]:::func
    ask([ask]):::sensitive
    DerivePublic:::func
    ak([ak])
    Hrivk["H<sup>rivk_legacy</sup>"]:::func
    rivk_ext([rivk_ext])
    fvk(["(ak, nk)"])
    Hint["H<sup>rivk_int</sup>"]:::func
    rivk_int([rivk_int])
    Cint["Commit<sup>ivk</sup>"]:::func
    ivk_int([ivk_int])
    Cext["Commit<sup>ivk</sup>"]:::func
    ivk_ext([ivk_ext])
    top1( ):::spacer
    top2( ):::spacer
    sk ==> Hnk
    Hnk ==> nk
    sk ==> Hask
    Hask ==> ask
    ask ==> DerivePublic
    DerivePublic ==> ak
    sk ==> Hrivk
    Hrivk ==> rivk_ext
    nk --> fvk
    ak --> fvk
    fvk --> Cint
    fvk ==> Hint
    rivk_ext ===> Hint
    Hint ==> rivk_int
    rivk_int --> Cint
    Cint --> ivk_int
    fvk ----> Cext
    rivk_ext ----> Cext
    Cext --> ivk_ext
    ivk_int ~~~ top1
    ivk_ext ~~~ top2
  end
```

## Design rationale

### Note commitment tree

The commitment tree is the Ironwood pool's, rehashed. It is not closed to note creation, since notes
are still added to it. So none of its levels can be selected from a static cap, as the highest
levels of a pool that is closed to note creation can, and $\mathsf{MerkleRehashDepth^{Ironwood}}$
has to leave room for the notes to come. So we choose it to
be <!--fig:ironwood_joinsplit_tree_height-->32<!--/fig-->, the same depth as the Orchard and
Ironwood commitment trees.

Consensus accepts as $\mathsf{rt^{rehashed}}$ the root of that tree at the end of the block
preceding activation of the interim PQ shielded protocol, or at the end of a later block that
precedes the transaction's own. [Commitment tree rehashing](commitment-tree-hash.md) gives the
reason for the first bound.

A level costs the circuit one hash for each
input, <!--fig:ijs_tree_level_pct-->1.0<!--/fig-->% of the circuit in Kishu at the 147-bit floor,
and doubles the tree's capacity. As a very conservative bound on how long the levels last: if blocks
of <!--fig:ijs_tree_bound_block_mb-->100<!--/fig--> Mbytes came
every <!--fig:ijs_tree_bound_block_s-->10<!--/fig--> seconds and held nothing but proofs of this
statement, each adding its two commitments, the tree would fill
in <!--fig:ijs_tree_bound_days-->185<!--/fig--> days. That is not a load to plan for: a chain that
had reduced its block time and raised its block size so far would also have changed the circuit, or
moved to another shielded pool.

The tree's hashes carry domain separators: one for the leaf of a note, which hashes the note's
$\mathsf{cm}_x$ and $\text{ρ}$, and one for the nodes of each level, which hash their children. So a
leaf cannot be taken for a node, nor a node of one level for a node of another. The separators cost
nothing under BLAKE3 or BLAKE2b, which take them outside the message.

A node hashes the roots of its two subtrees, and the root of an empty subtree is the empty byte
sequence. So a node with no right child hashes its left child alone, and the length of the input
tells the two cases apart. There is no empty leaf to hash.

### Elliptic curve operations

No curve operation in the circuit may rest its soundness on discrete logarithms being hard.

Inside a scalar multiplication an incomplete addition is sound where the scalar's range rules its
exceptional cases out. That argument assumes nothing about discrete logarithms, and the Ironwood
formalization proves it
([Zcash/Circuits/Ecc/MulIncompleteTheorems.lean](https://github.com/zcash/ironwood/blob/main/Zcash/Circuits/Ecc/MulIncompleteTheorems.lean),
[Zcash/Circuits/Ecc/MulFixed/Theorems.lean](https://github.com/zcash/ironwood/blob/main/Zcash/Circuits/Ecc/MulFixed/Theorems.lean))
for the Orchard circuit's scalar multiplications. So a circuit for this statement may use incomplete
additions there, as the model's does.

Sinsemilla is different. The protocol specification's incomplete additions are safe there only
because an exceptional case yields a discrete logarithm relation. An adversary who can find
discrete logarithms can find such cases, and could exploit them in a circuit that left them
unconstrained. So each addition of a Sinsemilla hash, and the addition of a commitment's
randomness to it, is an incomplete addition with a check that its operands' x-coordinates differ.
Two points whose x-coordinates differ are neither equal nor each other's negatives, so the
incomplete formula gives their sum, and that sum is not the identity. By induction from the
hash's first point, which is not the identity, no operand is the identity either. The check has
to be on every addition of the chain. Where the specification's Sinsemilla gives $\bot$, the
statement has no witness, as the specification has no note: $\mathsf{ivk\_ext}$,
$\mathsf{ivk\_int}$, and a note commitment cannot be $\bot$ in a valid proof.

An exceptional case then has no proof, so it bears on Spendability. Such cases can certainly be
constructed. Given discrete logarithms, finding entries of Sinsemilla's table whose sum meets one is
a subset-sum problem, and an adversary sending to an address of their own chooses much of a note
commitment's message: one of $\mathsf{g_d}$ and $\mathsf{pk_d}$, the value, a chunk of $\text{ρ}$ by
preparing many outputs, and a few chunks more by grinding. So the argument does not rest on such
messages being hard to find. It rests on who has to hash them:

- A note created by a circuit for this statement had its commitment computed in that circuit,
  with the checks. A spend adds nothing to a note commitment's message: it repeats the output's
  exactly. So a note that could be created can be spent.
- A note created by the Orchard circuit, in either pool, was created before discrete logarithms
  could be found, which this security model assumes. Were that assumption to fail, an
  unspendable note would be among the lesser consequences.
- The incoming viewing keys' commitments are over the spender's own keys, which no other party
  chooses.
- The commitment tree is rehashed, so a spend hashes no other party's commitments with
  Sinsemilla.

One case remains, which is a sender's and not a note's: an honest sender sending to an address
constructed by an adversary who can find discrete logarithms, and who may also choose the value. The
adversary can probably construct an address for which the note commitment meets an exceptional case.
An output whose note commitment cannot be computed has no proof, so the proof attempt fails. That is
not a useful attack. It matters only to a sender who pays several parties in one proof. Such a
sender can compute each output's whole note commitment before proving, by the hash that excludes
exceptional cases, and conclude that an output that has none cannot be included.

## What changes from the Recovery Statement

- **$\mathsf{derivation}$ in place of $\mathsf{use\_qsk}$.** An auxiliary input
  $\mathsf{derivation}$ is to choose how a spend is authorized, as the SaplingRecovery statement's
  [input of that name](statement-sapling-recovery.md#the-statement) chooses a key derivation. Its
  values are $\textsf{SK}$ and $\textsf{BONSAI\_LITE}$. A third value, $\textsf{QSK}$, is reserved,
  and it is not planned to be implemented initially. For the time being, the statement above is the
  case $\textsf{SK}$ alone. It proves the key derivations from $\mathsf{sk}$, which is ZIP 2005's
  $\mathsf{BindKeys^{sk}}$ taken into the statement, as where ZIP 2005 has
  $\mathsf{use\_qsk} = \mathsf{false}$. It has no $\mathsf{qk}$ and no $\mathsf{SoK^{qsk}}$. The
  [Bonsai Lite option](#the-bonsai-lite-option) describes the case $\textsf{BONSAI\_LITE}$.
- **No spend authorization signature.** RedDSA rests on discrete logarithms. So there is no
  $\mathsf{rk}$ and no $\alpha$, and knowledge of $\mathsf{sk}$ authorizes the spend.
- **Two inputs under one set of keys.** The inputs share $\mathsf{ak}$, $\mathsf{nk}$, and
  $\mathsf{rivk\_ext}$, and the statement derives both incoming viewing keys. Sharing one incoming
  viewing key instead would force both inputs to one scope, so that a received note could not be
  spent with the wallet's own change. Two inputs and two outputs let one proof make a payment
  with its change, and leak less about the values of notes than one input and one output would.
  A large part of the circuit is shared between inputs under the same spending key.
- **Dummy notes.** An input of value zero needs no path, as in Sprout and Orchard. Without that a
  wallet might be unable to spend its last note. It is also how value enters the pool: an
  IronwoodJoinSplit that makes notes for [recovered
  value](interim-shielded.md#recovering-into-the-ironwood-pool) can have both of its inputs of value
  zero. An output of value zero is an output like any other.
- **Outputs.** Each output is a new note's commitment. Its $\text{ρ}$ is an input's nullifier, as an
  Orchard action's is. Nothing restricts its address. Its $\text{ψ}$ and $\mathsf{rcm}$ are derived
  from its $\mathsf{rseed}$ in the statement, as an input's are. ZIP 2005 has no statement for
  outputs: it takes notes to be made while discrete logarithms are hard, by a circuit that leaves
  $\mathsf{rcm}$ free. This statement makes notes at a time when discrete logarithms may no longer
  be hard. A commitment whose $\mathsf{rcm}$ is free could then be made for one note and opened
  later, by these derivations, to another of greater value.
- **Balance in the statement.** The statement has the notes' values and one public value,
  $\mathsf{v}^{\textit{IronwoodPoolBalance}}$, the signed net value that leaves the pool, so there
  are no value commitments and no binding signature.

## What the model charges

The model charges each part in every arithmetization. In BitZ the circuit
is <!--fig:app_ironwood_joinsplit_bitz-->6.02 million<!--/fig--> bits, and in
Flock <!--fig:app_ironwood_joinsplit_flock-->941 million<!--/fig--> AND gates. The table below takes
one arithmetization as its example, and its counts are in digits: Kishu's as its one proof has it,
with multiplications by <!--fig:ijs_kishu_route-->fingerprint<!--/fig-->. In Kishu the circuit
is <!--fig:app_ironwood_joinsplit_kishu-->2.25 million<!--/fig--> digits. It is the same at every
[security floor](security-floors.md), since the [rehashed trees' hash](commitment-tree-hash.md) is
BLAKE3 at each.

| Part | Operations | Digits |
|---|---|---|
| The keys, once | <!--fig:ijs_ops_keys-->four BLAKE2b compressions ($\mathsf{H^{ask}}$, $\mathsf{H^{nk}}$, $\mathsf{H^{rivk\_legacy}}$, $\mathsf{H^{rivk\_int}}$); 51 Sinsemilla chunks; two fixed-base multiplications ($[\mathsf{ask}]\, \mathcal{G}$ and $\mathsf{Commit^{ivk}}$'s randomness); four reductions of hash outputs<!--/fig--> | <!--fig:ijs_keys_digits-->232,990<!--/fig--> |
| The second incoming viewing key | <!--fig:ijs_ops_second_ivk-->one fixed-base multiplication<!--/fig--> | <!--fig:ijs_second_ivk_digits-->17,272<!--/fig--> |
| An input, but for its path (each of two) | <!--fig:ijs_ops_input-->three BLAKE2b compressions ($\text{ψ}$, and two for $\mathsf{rcm}$); 109 Sinsemilla chunks; two fixed-base multiplications ($\mathsf{NoteCommit}$'s randomness and the nullifier's); one variable-base multiplication ($[\mathsf{ivk}]\, \mathsf{g_d}$); one Poseidon over Pallas's base field, the nullifier's; one complete addition (of $\mathsf{cm}$, in the nullifier); two reductions of hash outputs<!--/fig--> | <!--fig:ijs_input_rest_digits-->401,419<!--/fig--> |
| An input's path (each of two) | the leaf and <!--fig:ironwood_joinsplit_tree_height-->32<!--/fig--> levels, each hashed | <!--fig:ijs_path_digits-->374,352<!--/fig--> |
| An output (each of two) | <!--fig:ijs_ops_output-->three BLAKE2b compressions ($\text{ψ}$, and two for $\mathsf{rcm}$); 109 Sinsemilla chunks; one fixed-base multiplication ($\mathsf{NoteCommit}$'s randomness); two reductions of hash outputs<!--/fig--> | <!--fig:ironwood_output_digits-->223,242<!--/fig--> |
| Balance | a range check of each of the five values | <!--fig:ijs_balance_digits-->110<!--/fig--> |
| Dummy inputs, points of the curve, and canonical $\text{ρ}$ | <!--fig:ijs_check_mults-->21<!--/fig--> field multiplications: one for $\mathsf{ak}$, one for each input's path, and three for each of six points; and a range check of each input's $\text{ρ}$ | <!--fig:ijs_checks_digits-->1,955<!--/fig--> |
| **Total** | | <!--fig:ijs_total_digits-->2,250,354<!--/fig--> |

The two instances of $\mathsf{Commit^{ivk}}$ hash the same message, $\mathsf{ak}$ and $\mathsf{nk}$,
and differ only in their randomness. So the second shares the first's Sinsemilla hash and costs its
fixed-base multiplication alone. An input's two
parts, <!--fig:ijs_input_digits-->775,771<!--/fig--> digits together, are the recovery circuit's
part for a note without the multiplication $[\alpha]\, \mathcal{G}$.

The two outputs <!--guard:ironwood_joinsplit_outputs_small:8fcf90-->are under a third of the
circuit: <!--fig:ironwood_joinsplit_outputs_pct-->20<!--/fig-->%.<!--/guard-->

The model charges nothing for the selection of an input's incoming viewing key, which is one
multiplexer of a field element, or for the condition that an incoming viewing key is not $0$.

## What it costs to prove

No proof system has been selected for this circuit. The frontier page's transaction list has it, so
that its cost can be seen under any family and floor. Three families compete. Kishu and BitZ are
given here in one proof, with [no proof-carrying data](pareto-template.html#no-pcd), and Flock at
its best configuration, at the 147-bit floor with BLAKE3 and with zero knowledge, on one core:

| Proof system | Circuit | Steps | Time | Proof |
|---|---|---|---|---|
| Kishu, in one proof | <!--fig:app_ironwood_joinsplit_kishu-->2.25 million<!--/fig--> digits | 1 | <!--fig:tx_ironwood_joinsplit_one_step_s-->0.320<!--/fig--> s | <!--fig:tx_ironwood_joinsplit_one_step_kb-->74 kbytes<!--/fig--> |
| BitZ, in one proof | <!--fig:app_ironwood_joinsplit_bitz-->6.02 million<!--/fig--> bits | <!--fig:tx_ironwood_joinsplit_bitz_zk_steps-->1<!--/fig--> | <!--fig:tx_ironwood_joinsplit_bitz_zk_s-->0.0732<!--/fig--> s | <!--fig:tx_ironwood_joinsplit_bitz_zk_kb-->315 kbytes<!--/fig--> |
| Flock with ARC | <!--fig:app_ironwood_joinsplit_flock-->941 million<!--/fig--> AND gates | <!--fig:tx_ironwood_joinsplit_flock_zk_steps-->225<!--/fig--> | <!--fig:tx_ironwood_joinsplit_flock_zk_s-->72.4<!--/fig--> s | <!--fig:tx_ironwood_joinsplit_flock_zk_kb-->378 kbytes<!--/fig--> |

So <!--guard:ironwood_joinsplit_families:e3b5f4-->BitZ takes the least time, Kishu is next and has
the smallest proof, and Flock, which has no configuration that proves the circuit in one step, takes
over a hundred times as long as either.<!--/guard--> A proof with no proof-carrying data holds no
merge, and its time includes the opening proof, which there is no aggregator to make. BitZ's time is
probably optimistic. It rests on its proof of concept's measured commitment and opening, with its
PIOP's share taken from its paper's table for another workload.
[Hinoki](pareto-template.html#hinoki), an implementation of BitZ with BEEP for a circuit of this
statement with a BLAKE2s tree of <!--fig:zakura_tree_levels-->32<!--/fig--> levels,
takes <!--fig:hinoki_plotted_ijs_s-->0.304<!--/fig--> s on one worker of the same machine, with
zero-knowledge masking and without synthesis, <!--guard:bitz_probably_optimistic:95780a-->which is
over three times the model's figure for BitZ.<!--/guard--> Its proof
is <!--fig:zakura_with_2_js_kb-->59.6<!--/fig--> kbytes. Most of the circuit is arithmetic on the
Pallas curve, for Ironwood's keys and commitments, and a Boolean circuit pays for that arithmetic
gate by gate. The 170-bit floor is a lattice floor: BitZ and Flock are hash-based and have no level
that matches it.

### In one step

A deployment with no proof-carrying data proves the circuit in one step, with no merge, and makes
the opening proof itself. The circuit is the same at each floor, and the proof system is not: its
commitment and its transcript's hash are the floor's. Kishu so at each floor, with zero knowledge,
on one core:

| Floor, and the transcript's hash | Step | Time | Proof |
|---|---|---|---|
| 170 bits, BLAKE2b-384 | <!--fig:tx_ironwood_joinsplit_level3_one_step_rank-->$1.75 \times 2^{21}$<!--/fig--> digits | <!--fig:tx_ironwood_joinsplit_level3_one_step_s-->0.384<!--/fig--> s | <!--fig:tx_ironwood_joinsplit_level3_one_step_kb-->87 kbytes<!--/fig--> |
| 147 bits, BLAKE3 | <!--fig:tx_ironwood_joinsplit_one_step_rank-->$1.125 \times 2^{21}$<!--/fig--> digits | <!--fig:tx_ironwood_joinsplit_one_step_s-->0.320<!--/fig--> s | <!--fig:tx_ironwood_joinsplit_one_step_kb-->74 kbytes<!--/fig--> |

The proof's size is the frontier page's for that configuration. At the 170-bit floor the
step <!--guard:ironwood_joinsplit_level3_dearer:3adc97-->takes <!--fig:tx_ironwood_joinsplit_level3_one_step_x-->1.2<!--/fig-->
times as long as at the 147-bit floor, and its proof is larger.<!--/guard--> Of that time the
opening proof is <!--fig:tx_ironwood_joinsplit_level3_one_step_opening_s-->0.263<!--/fig--> s at the
170-bit floor and <!--fig:tx_ironwood_joinsplit_one_step_opening_s-->0.234<!--/fig--> s at the
147-bit floor. That is an extrapolation, by the committed digit, from one measurement of Akita's
opening prover on a dense polynomial.

With proof-carrying data, Kishu's best configuration at the 147-bit floor
is <!--guard:ironwood_joinsplit_one_step:afc8de--><!--fig:tx_ironwood_joinsplit_kishu_zk_steps-->2<!--/fig-->
steps of <!--fig:tx_ironwood_joinsplit_kishu_zk_rank-->$1.5 \times 2^{21}$<!--/fig--> digits,
by <!--fig:ijs_kishu_pcd_route-->limbs<!--/fig-->, which
take <!--fig:tx_ironwood_joinsplit_kishu_zk_s-->0.404<!--/fig--> s up to the handoff. The one proof
takes <!--fig:tx_ironwood_joinsplit_one_step_less_pct-->21<!--/fig-->% less time than that, and it
makes the opening proof as well.<!--/guard--> The steps' time leaves the opening proof to an
aggregator.

## The Bonsai Lite option

Proving the statement above needs $\mathsf{sk}$ where the proof is made. So a hardware wallet would
have to give its spending key to a host, or prove the statement itself.

The IronwoodJoinSplit with Bonsai Lite auth is this statement with a second way to authorize a
spend. A device signs $\mathsf{SigHash}$ and a range of input indices with [Bonsai
Lite](auth-bonsai-lite.md), and the host's proof verifies the signature.

It is one statement that allows either authorization. An auxiliary input $\mathsf{derivation}$
chooses between them, and it takes the place of ZIP 2005's $\mathsf{use\_qsk}$
[\[ZIP-2005\]](#ref-zip2005). Its value is $\textsf{SK}$ or $\textsf{BONSAI\_LITE}$. A third value,
$\textsf{QSK}$, is reserved, and it is not planned to be implemented initially. So a spend of either
kind is the same statement, and it does not show which kind of wallet made it. That improves
privacy, and it costs little beside the signature's verifier.

If $\mathsf{derivation} = \textsf{SK}$, the conditions are those above. If
$\mathsf{derivation} = \textsf{BONSAI\_LITE}$, the design that the model prices has these in place
of the derivations from $\mathsf{sk}$:

- $\mathsf{ak}$ and $\mathsf{nk}$ are auxiliary inputs.
- $\mathsf{qk}$ is a hash of the Bonsai Lite public key.
- $\mathsf{rivk\_ext}$ is ZIP 2005's $\mathsf{H^{rivk\_ext}_{qk}}(\mathsf{ak}, \mathsf{nk})$, with
  another first byte for its $\mathsf{PRF^{expand}}$. Each value of $\mathsf{derivation}$ is to have
  its own byte: ZIP 2005's $\mathtt{0x0D}$ is that of $\textsf{QSK}$, and $\mathtt{0x0E}$ is that of
  $\textsf{BONSAI\_LITE}$. So a full viewing key can be authorized only by the derivation that was
  intended for it.
- A Bonsai Lite signature verifies under the public key. It is over $\mathsf{SigHash}$ and a
  half-open range $i \leq \mathsf{index} < j$ of the transaction's Ironwood input indices, each end
  $i, j$ a 16-bit integer. Its signing context is
  $\texttt{“Zcash ZIP XXXX Bonsai Lite auth”}$, with the number of the ZIP that defines it.
- The statement has its starting index as a primary input, and $i$ and $j$ as auxiliary inputs.
  The range $i \leq \mathsf{index} < j$ has to cover all of the statement's Ironwood input
  indices. $\mathsf{SigHash}$ commits to the nullifiers in their positions. So one signature
  authorizes the inputs in its range and no others, and several proofs can share it.

The public key and the signature are auxiliary inputs, so the statement does not reveal either.

The option is priced, and it is not specified. The [page on Bonsai
Lite](auth-bonsai-lite.md#the-ironwoodjoinsplit-with-bonsai-lite-auth) has the design that the model
prices it by, in which the two authorizations share three compressions of BLAKE2b. It also has both
statements at three sizes, in each family. At this page's size, in Kishu at the 147-bit floor with
zero knowledge:

| | Circuit | One proof |
|---|---|---|
| The IronwoodJoinSplit | <!--fig:app_ironwood_joinsplit_kishu-->2.25 million<!--/fig--> digits | <!--fig:tx_ironwood_joinsplit_one_step_s-->0.320<!--/fig--> s |
| With Bonsai Lite auth | <!--fig:app_ijs_with_bonsai_lite_kishu-->9.16 million<!--/fig--> digits | <!--fig:tx_ijs_with_bonsai_lite_one_step_s-->0.654<!--/fig--> s |

Hinoki's prototype has a statement that allows either authorization, which it calls its payment
statement. Its [sizes and times](hinoki-measurements.md) are measured.

## The one-time viewing key option

A wallet may give out an address under a *one-time viewing key* of an account, so that the address
does not share an incoming viewing key with the account's other addresses. Since November 2026 the
Vizor wallet has offered that for the payout and refund addresses of a swap, as a setting of
software accounts and in the Ironwood pool only [\[vizor-swaps\]](#ref-vizor-swaps). A one-time
viewing key has the account's $\mathsf{ak}$ and $\mathsf{nk}$, and an $\mathsf{rivk}$ of its own
[\[one-time-ivk\]](#ref-one-time-ivk):

$$
\begin{array}{l}
\mathsf{H^{rivk\_onetime}_{rivk\_ext}}(\mathsf{ak}, \mathsf{nk}, \mathsf{id}) = \\
\qquad \mathsf{ToScalar^{Orchard}}\big(\mathsf{PRF^{expand}_{rivk\_ext}}\big([\mathtt{0x85}] \,||\, \mathsf{I2LEOSP}_{256}(\mathsf{ak}) \,||\, \mathsf{I2LEOSP}_{256}(\mathsf{nk}) \,||\, \mathsf{id}\big)\kern-0.15em\big)
\end{array}
$$

That is $\mathsf{H^{rivk\_int}_{rivk\_ext}}$ with another first byte, and with nine bytes
$\mathsf{id}$ after $\mathsf{nk}$ that name the key. In the wallet's convention they are a byte for
the key's purpose, and then a 64-bit index in little-endian order. The key's incoming viewing key is
$\mathsf{Commit^{ivk}}$ of $\mathsf{ak}$ and $\mathsf{nk}$ with that randomness.

With the account's spending key, [the statement](#the-statement) has no witness for a note at such
an address, since the note's $\mathsf{pk_d}$ is under neither $\mathsf{ivk\_ext}$ nor
$\mathsf{ivk\_int}$. The Action statement can spend the note, since it does not constrain how
$\mathsf{rivk}$ is derived, but it [stops at
activation](interim-shielded.md#when-each-statement-is-accepted). So as the interim protocol stands,
a note of a one-time viewing key that is unspent at activation could not be spent afterwards. This
option gives it a witness.

The option is one auxiliary input,

$$
\mathsf{onetime} \;{\small ⦂}\; \mathbb{B}^{{\kern-0.1em\tiny\mathbb{Y}}[9]} \cup \{\bot\}
$$

and one changed condition. Among [the statement](#the-statement)'s conditions for the keys, the
definition of $\mathsf{rivk\_int}$ becomes:

$$
\text{let } \mathsf{rivk\_int} = \begin{cases}
  \mathsf{H^{rivk\_int}_{rivk\_ext}}(\mathsf{ak}, \mathsf{nk}), &\text{if } \mathsf{onetime} = \bot \\
  \mathsf{H^{rivk\_onetime}_{rivk\_ext}}(\mathsf{ak}, \mathsf{nk}, \mathsf{onetime}), &\text{otherwise}
\end{cases}
$$

Nothing else changes. So a one-time viewing key takes the internal key's place in a proof:
$\mathsf{ivk\_int}$ is then its incoming viewing key, and an input with $\mathsf{internal}_i = 1$ is
a note of that key. In the wallet's convention that incoming viewing key is the external one of the
full viewing key that the one-time $\mathsf{rivk}$ gives. A note under that full viewing key's
internal key has no witness here, and the convention gives out no address under it. One proof spends
notes of the external key and of one other key. So a wallet that holds a note at an internal address
and a note of a one-time viewing key spends them in two proofs. $\mathsf{onetime}$ is an auxiliary
input, so a proof does not show which key it used. The changed condition is not one that [the Bonsai
Lite option](#the-bonsai-lite-option) replaces, so a statement can have both options.

The statement accepts any $\mathsf{id}$, and does not check the wallet's convention. This is what
the option changes for the statement's security, and what it leaves as it was:

- **Secrets.** $\mathsf{ak}$, $\mathsf{nk}$, and $\mathsf{rivk\_ext}$ are derived as before. A
  one-time $\mathsf{rivk}$ is a hash of those three and of $\mathsf{id}$, which is not a secret. So
  the option adds no secret: a witness for a note of a one-time viewing key needs what a witness for
  the account's other notes needs, and $\mathsf{id}$. A wallet has to keep $\mathsf{id}$, or be able
  to derive it again.
- **Key binding.** ZIP 2005's argument [\[ZIP-2005\]](#ref-zip2005) models each derivation of
  $\mathsf{rivk}$ as a random oracle, and bounds a break by the number of the adversary's queries.
  The one-time derivation would be one more such oracle. Its input has $\mathsf{ak}$ and
  $\mathsf{nk}$, as the internal one's has, and no other use of $\mathsf{PRF^{expand}}$ in the
  protocol specification or the ZIPs has its first byte. It differs in that the prover chooses a
  part of its input. The argument tells which derivation a witness used from the value of
  $\mathsf{rivk}$. With this option the argument would need $\mathsf{id}$ as well, so a witness
  would have to carry $\mathsf{onetime}$, and queries at any $\mathsf{id}$ would count among the
  adversary's. This extension is not written out.
- **Nullifiers and balance.** A note of a one-time viewing key has its nullifier under the account's
  $\mathsf{nk}$, as the account's other notes have. The conditions on notes, paths, nullifiers, and
  values do not change.
- **Other notes.** With $\mathsf{onetime} = \bot$ the conditions are those of [the
  statement](#the-statement). So the option takes no witness away from a note that has one.

The option costs a selection between the two derivations and at most one compression of BLAKE2b,
since the hash's input is 106 bytes. A circuit that has the option pays that in every proof. With
the selection before the reduction to a scalar, the option adds neither a reduction nor a fixed-base
multiplication. A third incoming viewing key would add one of each, which is why a one-time viewing
key takes the internal key's place.

The option is not priced by the model. Hinoki's prototype has it in a later revision than the one
measured here [\[Hinoki-one-time\]](#ref-hinoki-one-time).

## What is not settled

- **The Bonsai Lite option.** [The option](#the-bonsai-lite-option) is priced by a design that has
  not been built, and its conditions are not written out as a statement. The verification of a
  Bonsai Lite signature is given by reference to the scheme, and it has to be spelled out as
  conditions. The values of $\mathsf{derivation}$ do not have an encoding yet. The signed range is
  defined for Ironwood inputs alone, and its form for another pool is left for later. Bonsai Lite is
  an experimental profile, which its authors describe as pending independent review.
- **What an output's memo and ciphertext need.** The statement says nothing about note encryption.
- **The one-time viewing key option.** [The option](#the-one-time-viewing-key-option) is not priced,
  and the Lean formalization does not have it. The derivation of a one-time viewing key is a
  wallet's convention, and its first byte $\mathtt{0x85}$ is not reserved. How ZIP 2005's
  key-binding argument extends to the option is outlined above and not written out.

## References

- <a id="ref-zip2005"></a>[ZIP-2005] Daira-Emma Hopwood, Jack Grigg. ZIP 2005: Ironwood Quantum
  Recoverability. <https://zips.z.cash/zip-2005>
- <a id="ref-one-time-ivk"></a>[one-time-ivk] zakura-core/wallet-libraries at a revision of December
  2026, the one-time IVK
  convention. <https://github.com/zakura-core/wallet-libraries/tree/7ab5160ed81aca5b2b2bb8b22133903e160fe4fe/zakura/one-time-ivk>
- <a id="ref-vizor-swaps"></a>[vizor-swaps] chainapsis/vizor-wallet at release 0.0.65 of November
  2026, its page on swap
  addresses. <https://github.com/chainapsis/vizor-wallet/blob/d0edb5b13890dd33d9bb93b5c4e50fd9973fa4e6/docs/near-swap-receiving.md>
- <a id="ref-hinoki-one-time"></a>[Hinoki-one-time] The viewing keys of the IronwoodJoinSplit in the
  Hinoki prototype, in the repository zakura-core/common:
  [`ironwood_joinsplit/mod.rs`](https://github.com/zakura-core/common/blob/a71b2fe4381f7d80ca62083b8b0bb8b1fc1c08a6/crates/orchard/src/circuit/halo2/pq_shielded/ironwood_joinsplit/mod.rs#L619-L706).
