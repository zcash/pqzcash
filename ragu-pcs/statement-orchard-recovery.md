# The OrchardToIronwood statement

The OrchardToIronwood statement spends notes of the Orchard pool without relying for its security on
the hardness of finding discrete logarithms, on one assumption: that nobody could find them while
notes could still be added to the pool.

Orchard notes were made before ZIP 2005 [\[ZIP-2005\]](#ref-zip2005), so the randomness of their
commitments is derived as Orchard derives it, from $\mathsf{rseed}$ and $\text{ρ}$ alone. That
leaves the address and the value out of the hash, and a commitment then binds a note less firmly
than the [IronwoodJoinSplit](statement-ironwood-joinsplit.md)'s does. So the statement takes the
note from the note's ciphertext, by decrypting it in the circuit with the spender's incoming
viewing key, as the [SaplingToIronwood statement](statement-sapling-recovery.md) does.

This page gives a first draft, from the study's working notes. It is not a specification, and
nothing about it has been proved. [What the model charges](#what-the-model-charges) is a first
count. [What is not settled](#what-is-not-settled) lists the points that are open.

## The mechanism

The pool's tree is [rehashed once](commitment-tree-hash.md), after the Orchard pool has been *closed
to note creation*. A leaf of the rehashed tree holds a note commitment, with the note's ephemeral
key and the first 52 bytes of its ciphertext, as for Sapling:

$$
\begin{array}{l}
\mathsf{MerkleLeafHash^{Orchard}}(\mathsf{pos}, \mathsf{cm}, \mathsf{ephemeralKey}, \mathsf{C}) = \\
\qquad \mathsf{MerkleRehash^{Orchard}}(\textsf{LEAF\_TAG}, \mathsf{pos},\; \mathsf{cm} \;||\; \mathsf{ephemeralKey} \;||\; \mathsf{C})
\end{array}
$$

Here $\mathsf{C}$ is the first 52 bytes of the note's ciphertext. $\mathsf{MerkleRehash}$ and
$\textsf{LEAF\_TAG}$ are as on the [commitment tree's page](commitment-tree-hash.md).

The statement derives the ciphertext's key from an incoming viewing key, decrypts the 52 bytes,
computes the diversified base from the diversifier that they hold, and accepts only if the note that
they encode opens the commitment. The reasoning is on the [SaplingToIronwood
statement](statement-sapling-recovery.md#the-mechanism)'s page. As there, the authentication tag and
the memo are not checked. The same argument applies to what closing the Orchard pool to note
creation has to mean: a note made afterward cannot be spent at all, as [What closing a pool has to
mean](toironwood-security.md#what-closing-a-pool-has-to-mean) explains.

## The statement

The notation and the types are the protocol specification's [\[Zcash\]](#ref-zcash), and the
functions $\mathsf{H^{ask}}$, $\mathsf{H^{nk}}$, $\mathsf{H^{rivk\_legacy}}$, and
$\mathsf{H^{rivk\_int}_{rivk\_ext}}$ are those that ZIP 2005 defines or imports. Inputs are indexed
by $i \in \{0, 1\}$ and outputs by $j \in \{0, 1\}$. The outputs are Ironwood notes, and their part
of the statement is the [IronwoodJoinSplit](statement-ironwood-joinsplit.md)'s.
$\mathsf{MerkleRehashNode^{Orchard}}$ is the type of the rehashed tree's hashes and
$\mathsf{MerkleRehashDepth^{Orchard}}$ its depth. The commitment tree's page [defines a valid Merkle
path](commitment-tree-hash.md#merkle-paths) in that tree. An entry of a path is $\bot$ where the
node on the path has no sibling. $\mathsf{ChaCha20Block}_{\mathsf{K}}(c)$ is the ChaCha20 block of
key $\mathsf{K}$, an all-zero nonce, and counter $c$.

A valid instance of an OrchardToIronwood statement assures that given a primary input:

$$
\begin{array}{rl}
  ( \mathsf{rt^{rehashed}} \!\!\!\!&{\small ⦂}\; \mathsf{MerkleRehashNode^{Orchard}}, \\
    \mathsf{nf}^{\mathsf{old}}_{0..1} \!\!\!\!&{\small ⦂}\; \mathbb{F}_{q_{\mathbb{P}}}^{[2]}, \\
    \mathsf{cm}^{\mathsf{new}}_{x,0..1} \!\!\!\!&{\small ⦂}\; \{ 0\,..\,q_{\mathbb{P}}-1 \}^{[2]}, \\
    \mathsf{v}^{\textit{OrchardPoolBalance}} \!\!\!\!&{\small ⦂}\; \{ -2^{63}\,..\,2^{63}-1 \}, \\
    \mathsf{v}^{\textit{IronwoodPoolBalance}} \!\!\!\!&{\small ⦂}\; \{ -2^{63}\,..\,2^{63}-1 \}, \\
    \mathsf{SigHash} \!\!\!\!&{\small ⦂}\; \mathsf{MessageHash} )
\end{array}
$$

the prover knows an auxiliary input:

$$
\begin{array}{rl}
  ( \mathsf{sk} \!\!\!\!&{\small ⦂}\; \mathbb{B}^{[\ell_{\mathsf{sk}}]}, \\
    \mathsf{path}_{0..1} \!\!\!\!&{\small ⦂}\; \big((\mathsf{MerkleRehashNode^{Orchard}} \cup \{\bot\})^{[\mathsf{MerkleRehashDepth^{Orchard}}]}\big)^{[2]}, \\
    \mathsf{pos}_{0..1} \!\!\!\!&{\small ⦂}\; \{ 0\,..\,2^{\mathsf{MerkleRehashDepth^{Orchard}}}-1 \}^{[2]}, \\
    \mathsf{internal}_{0..1} \!\!\!\!&{\small ⦂}\; \mathbb{B}^{[2]}, \\
    \mathsf{epk}_{0..1} \!\!\!\!&{\small ⦂}\; {\mathbb{P}^*}^{[2]}, \\
    \mathsf{C}_{0..1} \!\!\!\!&{\small ⦂}\; \big(\mathbb{B}^{{\kern-0.1em\tiny\mathbb{Y}}[52]}\big)^{[2]}, \\
    \mathsf{d}_{0..1} \!\!\!\!&{\small ⦂}\; \big(\mathbb{B}^{[88]}\big)^{[2]}, \\
    \mathsf{v}^{\mathsf{old}}_{0..1} \!\!\!\!&{\small ⦂}\; \{ 0\,..\,2^{\ell_{\mathsf{value}}}-1 \}^{[2]}, \\
    \mathsf{rseed}^{\mathsf{old}}_{0..1} \!\!\!\!&{\small ⦂}\; \big(\mathbb{B}^{{\kern-0.1em\tiny\mathbb{Y}}[32]}\big)^{[2]}, \\
    \text{ρ}^{\mathsf{old}}_{0..1} \!\!\!\!&{\small ⦂}\; \mathbb{F}_{q_{\mathbb{P}}}^{[2]} )
\end{array}
$$

and the IronwoodJoinSplit's auxiliary inputs for its outputs,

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
\wedge\; \mathsf{ivk\_ext} \neq 0 \\
\wedge\; \mathsf{ivk\_int} \neq 0
\;\}
\end{array}
$$

These are the IronwoodJoinSplit's conditions for the keys.

For each input $i \in \{0, 1\}$:

$$
\begin{array}{l}
\{\;\,   \text{let } \mathsf{ivk}_i = \mathsf{ivk\_int} \text{ if } \mathsf{internal}_i = 1, \text{ otherwise } \mathsf{ivk\_ext} \\
\wedge\; \text{let } \mathsf{K}_i = \mathsf{KDF^{Orchard}}\big([\mathsf{ivk}_i]\, \mathsf{epk}_i,\; \mathsf{repr}_{\mathbb{P}}(\mathsf{epk}_i)\big) \\
\wedge\; \text{let } \mathsf{P}_i = \mathsf{C}_i \oplus \text{the first 52 bytes of } \mathsf{ChaCha20Block}_{\mathsf{K}_\mathit{i}}(1) \\
\wedge\; \mathsf{P}_i = [\mathtt{0x02}] \;||\; \mathsf{LEBS2OSP}_{88}(\mathsf{d}_i) \;||\; \mathsf{I2LEOSP}_{64}(\mathsf{v}^{\mathsf{old}}_i) \;||\; \mathsf{rseed}^{\mathsf{old}}_i \\
\wedge\; \text{let } \mathsf{g_d}^{\mathsf{old}}_i = \mathsf{DiversifyHash^{Orchard}}(\mathsf{d}_i) \\
\wedge\; \text{let } \mathsf{pk_d}^{\mathsf{old}}_i = [\mathsf{ivk}_i]\, \mathsf{g_d}^{\mathsf{old}}_i \\
\wedge\; \text{let } \underline{\text{ρ}}^{\mathsf{old}}_i = \mathsf{I2LEOSP}_{256}(\text{ρ}^{\mathsf{old}}_i) \\
\wedge\; \text{let } \text{ψ}^{\mathsf{old}}_i = \mathsf{ToBase^{Orchard}}\big(\mathsf{PRF^{expand}_{rseed^{old}_\mathit{i}}}([\mathtt{0x09}] \,||\, \underline{\text{ρ}}^{\mathsf{old}}_i)\big) \\
\wedge\; \text{let } \mathsf{rcm}^{\mathsf{old}}_i = \mathsf{ToScalar^{Orchard}}\big(\mathsf{PRF^{expand}_{rseed^{old}_\mathit{i}}}([\mathtt{0x05}] \,||\, \underline{\text{ρ}}^{\mathsf{old}}_i)\big) \\
\wedge\; \text{let } \mathsf{cm}^{\mathsf{old}}_i = \mathsf{NoteCommit^{Orchard}_{rcm^{old}_\mathit{i}}}\big(\mathsf{repr}_{\mathbb{P}}(\mathsf{g_d}^{\mathsf{old}}_i), \mathsf{repr}_{\mathbb{P}}(\mathsf{pk_d}^{\mathsf{old}}_i), \mathsf{v}^{\mathsf{old}}_i, \text{ρ}^{\mathsf{old}}_i, \text{ψ}^{\mathsf{old}}_i\big) \\
\wedge\; \mathsf{cm}^{\mathsf{old}}_i \neq \bot \\
\wedge\; \text{let } \mathsf{leaf}_i = \mathsf{MerkleLeafHash^{Orchard}}\big(\mathsf{pos}_i, \mathsf{Extract}_{\mathbb{P}}(\mathsf{cm}^{\mathsf{old}}_i), \mathsf{repr}_{\mathbb{P}}(\mathsf{epk}_i), \mathsf{C}_i\big) \\
\wedge\; \big(\, \mathsf{v}^{\mathsf{old}}_i = 0 \;\vee\; (\mathsf{path}_i, \mathsf{pos}_i) \textsf{ is a valid Merkle path of depth } \mathsf{MerkleRehashDepth^{Orchard}} \textsf{ from } \mathsf{leaf}_i \textsf{ to } \mathsf{rt^{rehashed}} \,\big) \\
\wedge\; \mathsf{nf}^{\mathsf{old}}_i = \mathsf{DeriveNullifier_{nk}}(\text{ρ}^{\mathsf{old}}_i, \text{ψ}^{\mathsf{old}}_i, \mathsf{cm}^{\mathsf{old}}_i)
\;\}
\end{array}
$$

For each output $j \in \{0, 1\}$: the conditions of the IronwoodJoinSplit for an output, with its
$\text{ρ}$ made from the input's nullifier by a [hash to the twist of Pallas](output-rho.md):

$$
\text{ρ}^{\mathsf{new}}_j = \mathsf{HashToTwist}_x(\texttt{“Orchard”}, \mathsf{nf}^{\mathsf{old}}_j)
$$

For balance, over the integers:

$$
\begin{array}{l}
\{\;\,   \mathsf{v}^{\textit{OrchardPoolBalance}} = \mathsf{v}^{\mathsf{old}}_0 + \mathsf{v}^{\mathsf{old}}_1 \\
\wedge\; \mathsf{v}^{\textit{IronwoodPoolBalance}} = -(\mathsf{v}^{\mathsf{new}}_0 + \mathsf{v}^{\mathsf{new}}_1)
\;\}
\end{array}
$$

A pool's balance value is the net value that leaves that pool, as in the protocol specification. So
$\mathsf{v}^{\textit{OrchardPoolBalance}}$ is the value that leaves the Orchard pool, which is not
negative, and $\mathsf{v}^{\textit{IronwoodPoolBalance}}$ is not positive, since value only enters
the Ironwood pool here. Their sum is the net value that leaves the shielded pools altogether.

The types carry some of the conditions. Each $\mathsf{epk}$ is in $\mathbb{P}^*$, so it is a point
of the curve other than the identity. Each $\text{ρ}^{\mathsf{old}}$ is a field element, so its
encoding is the canonical one. Each value is in its range.

An input's diversified base $\mathsf{g_d}^{\mathsf{old}}_i$ is computed, and is not an auxiliary
input as it is in the IronwoodJoinSplit. $\mathsf{DiversifyHash^{Orchard}}$ does not give $\bot$ or
the identity, so the statement needs no condition for that.

$\mathsf{SigHash}$ is not used in any condition. The proof is a signature of knowledge of the
auxiliary input on it.

The auxiliary inputs $\mathsf{rseed}^{\mathsf{old}}_i$ and $\mathsf{v}^{\mathsf{old}}_i$ are the
IronwoodJoinSplit's, and here they are checked against the decrypted plaintext, so they and the
diversifier are not free. The derivations of $\text{ψ}$ and $\mathsf{rcm}$ are Orchard's. The
nullifier is the Orchard pool's own, so that a note spent before the pool was closed to note
creation cannot be recovered as well.

## Flow diagram for the Orchard protocol

These diagrams show, approximately, the derivation of the Orchard protocol's keys, notes, note
commitments, and nullifiers, as the statement enforces it. They follow the flow diagram for the
Orchard protocol in ZIP 2005 [\[ZIP-2005\]](#ref-zip2005), which is of its Recovery Statement. They
omit type conversions between curve points, field elements, byte sequences, and bit sequences, so
they are not precise enough to be used directly as a guide for an implementation.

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
$\mathsf{nk}$, $\mathsf{rivk}$, $\mathsf{g_d}$, $\text{ψ}$, and $\mathsf{rcm}$ as auxiliary inputs,
and does not read a ciphertext. Its Merkle path is in the commitment tree as that tree was built,
and not in the rehashed one.

The first diagram is of one input. It starts from $\mathsf{nk}$ and the two incoming viewing keys,
which the second diagram derives. A label on a line into a conditional value is the condition under
which the line applies. An input's $\text{ρ}$ is an auxiliary input, since it is not in the note's
ciphertext.

```mermaid
graph BT
  classDef default stroke:#111111;
  classDef func fill:#d0ffb8;
  classDef sensitive fill:#ffb0b0;
  classDef circuit stroke:#000000, fill:#fffff0;
  classDef spacer opacity:0;
  %% The order of the lines below sets the layout, so it is not to be tidied.

  Input:::circuit
  subgraph Input["<div style='margin:1.1em;font-size:20px'><b>OrchardToIronwood per-input</b></div>"]
    direction BT
    rho([#8239;ρ#8239;])
    Hpsi["PRF<sup>expand</sup>［0x09］"]:::func
    psi([#8239;ψ#8239;])
    Hrcm["PRF<sup>expand</sup>［0x05］"]:::func
    rcm([rcm])
    rseed([rseed])
    ivk_int([ivk_int])
    ivk{{ivk}}
    ivkmul["［ivk］g<sub>d</sub>"]:::func
    DiversifyHash:::func
    gd([g<sub>d</sub>])
    pkd([pk<sub>d</sub>])
    d([#8239;d#8239;])
    v([#8239;v#8239;])
    ivk_ext([ivk_ext])
    KA["KA<sup>Orchard</sup>.Agree"]:::func
    KDF["KDF<sup>Orchard</sup>"]:::func
    K([#8239;K#8239;])
    Decrypt[ChaCha20]:::func
    epk([epk])
    C([#8239;C#8239;])
    NoteCommit:::func
    cm([cm])
    nk([nk])
    DeriveNullifier:::func
    nf([nf])
    pos([pos])
    Leaf[MerkleLeafHash]:::func
    leaf([leaf])
    path([path])
    Path[Merkle path check]:::func
    rt([rt<sup>rehashed</sup>])
    top1( ):::spacer
    top2( ):::spacer
    rho --> DeriveNullifier
    rho ===> Hpsi
    rseed ===> Hpsi
    Hpsi ==> psi
    rho ===> Hrcm
    rseed ===> Hrcm
    psi --> DeriveNullifier
    psi --> NoteCommit
    Hrcm ==> rcm
    rho --> NoteCommit
    rcm --> NoteCommit
    Decrypt ==> rseed
    ivk_ext ==>|¬internal| ivk
    ivk_int ==>|internal| ivk
    ivk --> ivkmul
    gd --> ivkmul
    ivkmul --> pkd
    pkd --> NoteCommit
    gd --> NoteCommit
    Decrypt ==> d
    d ==> DiversifyHash
    DiversifyHash ==> gd
    Decrypt ==> v
    v --> NoteCommit
    ivk ==> KA
    KA ==> KDF
    epk ==> KDF
    KDF ==> K
    K ==> Decrypt
    C ==> Decrypt
    nf ~~~ top1
    NoteCommit --> cm
    nk --> DeriveNullifier
    cm --> DeriveNullifier
    DeriveNullifier --> nf
    pos ==> Path
    pos ==> Leaf
    cm ===> Leaf
    C ==> Leaf
    epk ==> Leaf
    Leaf ==> leaf
    epk ==> KA
    leaf ==> Path
    path ==> Path
    Path ==> rt
    rt ~~~ top2
  end
```

The second diagram is of the keys, which the statement derives once, as the IronwoodJoinSplit does.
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
  subgraph Keys["<div style='margin:1.1em;font-size:20px'><b>OrchardToIronwood key derivation</b></div>"]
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
    rivk_ext ==> Hint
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

The outputs are the IronwoodJoinSplit's. [Its
page](statement-ironwood-joinsplit.md#flow-diagram-for-the-ironwoodjoinsplit) has their diagram, in
which an output's $\text{ρ}$ is an input's nullifier. Here it is the hash to the twist of that
nullifier.

## Why each condition is there

- **The keys.** Orchard's $\mathsf{Commit^{ivk}}$ is not binding against a
  discrete-logarithm-breaking adversary. So a witnessed $\mathsf{ak}$ and $\mathsf{nk}$ would not
  fix a note's nullifier: another $\mathsf{nk}$ with the same $\mathsf{ivk}$ would spend the note
  again. The statement derives the keys from $\mathsf{sk}$ by hashing, as ZIP 2005's Recovery
  Statement and the IronwoodJoinSplit do. The derivation of $\mathsf{ask}$ also keeps a holder of
  the full viewing key from spending. Such a holder could find $\mathsf{ask}$ from $\mathsf{ak}$ as
  a discrete logarithm, but would not have an $\mathsf{sk}$ that hashes to it. The
  [SaplingToIronwood statement's page](statement-sapling-recovery.md#why-each-condition-is-there)
  has the same reasoning. The statement derives both incoming viewing keys, so that an input can be
  a note at an external or an internal address.
- **Decryption.** The shared secret, the key derivation, and one ChaCha20 block give the 52 bytes
  that encode the note, as under [The mechanism](#the-mechanism). The lead byte is
  $\mathtt{0x02}$, which every note of the Orchard pool has.
- **The diversified base.** $\mathsf{g_d}$ is computed from the plaintext's diversifier, for the
  reason under [Pinning the diversified base](#pinning-the-diversified-base).
- **$\text{ρ}$.** An Orchard note's $\text{ρ}$ is not in its ciphertext: it is the nullifier that
  the note's action revealed. So it is an auxiliary input. It is in the commitment's message, and
  in the hashes that give $\text{ψ}$ and $\mathsf{rcm}$.
- **The commitment's randomness.** $\text{ψ}$ and $\mathsf{rcm}$ are derived from
  $\mathsf{rseed}$ and $\text{ρ}$ as Orchard derives them, and not as ZIP 2005 does.
- **The path.** An input of value zero needs no path, as in the IronwoodJoinSplit.
- **The nullifier** is the Orchard pool's own, in the pool's own nullifier set, so that a note
  spent before the pool was closed to note creation cannot be recovered as well.
- **Not checked**: the authentication tag, the memo, and the ephemeral key's derivation. The
  statement's checks are meant to be a subset of what recipients' wallets checked, as on the
  [SaplingToIronwood statement's page](statement-sapling-recovery.md#why-each-condition-is-there).

## Pinning the diversified base

Decryption fixes $\mathsf{rseed}$ and $\mathsf{v}$, but for a fixed $\mathsf{ivk}$ a free
$\mathsf{g_d}$ still changes the commitment's opening without changing $\mathsf{rcm}$. So
$\mathsf{g_d}$ has to be pinned. With it pinned, a note is a function of $\mathsf{ivk}$, the
ciphertext, and $\text{ρ}$, so each query to the hash that gives $\mathsf{rcm}$ has one opening to
try. With it free, an opening is a claw between that hash and Sinsemilla's part of the commitment,
and the argument would need an assumption about the second.

**By the diversifier**, which is the statement's way. The plaintext's diversifier gives the base:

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
as a function of $\text{ρ}$. It is available here because every Orchard note is under ZIP 212
and so has a derived $\mathsf{esk}$. The
[SaplingToIronwood statement](statement-sapling-recovery.md#why-each-condition-is-there) has no
such choice: a Sapling note from before Canopy has no derived $\mathsf{esk}$, so that
statement pins the base by the diversifier.

With the base pinned by the diversifier, this equation binds nothing more: the ephemeral key is in
the leaf, and the diversifier gives the base. So the statement does not check it, though a
recipient's wallet does. A note that fails it alone is accepted, as discussed in [the next
section](#notes-that-a-receiver-would-reject). Computing the shared secret as
$[\mathsf{esk}]\, \mathsf{pk_d}$ without this check does not work: the shared secret becomes free.

## Notes that a receiver would reject

The statement accepts some notes that an honest receiver's wallet would reject on decrypting them,
by § 4.20.2 of the protocol specification. They are notes whose commitment the statement can open
from the leaf's bytes, and which fail a check that the statement does not make:

- a ciphertext whose authentication tag does not verify;
- a note whose ephemeral key was not derived from its $\mathsf{rseed}$.

Accepting them is not meant to weaken the statement. The argument below is a sketch, as the
[argument for the statement](toironwood-security.md) is, and it follows the SaplingToIronwood
statement's argument for [its own such
notes](statement-sapling-recovery.md#notes-that-a-receiver-would-reject).

**Balance.** A note's commitment was made by an Action statement that also committed its value, so
the value that the commitment opens to was taken from the sender. While notes could be added,
nobody could open the commitment in two ways, so the opening that the sender knew is the only one
that any ciphertext made then can decrypt to. After that the leaf's bytes are fixed, and another
opening needs a candidate key and a candidate $\text{ρ}$ whose one note happens to open the
commitment. None of this uses a check that a receiver makes and the statement does not. So a note
that the statement accepts is spent for the value that was committed, whether a receiver would
have accepted it or not.

It is spent once, and here the argument differs from Sapling's. The opening fixes
$\mathsf{pk_d}$ and $\mathsf{g_d}$ and so $\mathsf{ivk}$. That does not fix $\mathsf{nk}$ by a
property of $\mathsf{Commit^{ivk}}$, which a discrete-logarithm-breaking adversary can open in
other ways. It is the derivation of the keys from $\mathsf{sk}$ that has to fix it: a second
nullifier for the note needs another $\mathsf{sk}$ whose derived keys commit to the same
$\mathsf{ivk}$.

**Spend authority.** The statement requires the keys derived from $\mathsf{sk}$, for the
$\mathsf{ivk}$ of the address in the commitment. That is the same for a note that a receiver would
reject. Its sender knows the note and not the recipient's $\mathsf{sk}$.

**Spendability.** Faerie Gold needs two notes that a receiver accepted, and a note that the
receiver rejected is not one of them. A roadblock needs the adversary's note to have the nullifier
of a receiver's valid note. An Orchard note's $\text{ρ}$ is the nullifier that its action
revealed, and consensus kept those distinct, so two leaves hold notes of different $\text{ρ}$. A
collision between their nullifiers had to be arranged when the notes were made, while discrete
logarithms were hard, against Orchard's own argument for its nullifiers. The same leaf under
another key or another $\text{ρ}$ is a second opening, which is Balance's case above.

What does change is that a recipient can spend a note that their wallet never counted. The value
is theirs: it was committed to their address. The pool's balance is unaffected, since the value
was in the pool from the time the note was made.

## An alternative that was not taken: the derivations alone

The statement could leave the ciphertext out. A leaf of the rehashed tree would then hold the note
commitment alone, the diversified base would be an auxiliary input as in the IronwoodJoinSplit, and
an input's conditions would be those above without the ciphertext's key, the decryption, and
$\mathsf{DiversifyHash}$.

That form binds a note less firmly. ZIP 2005 derives $\mathsf{rcm}$ from the whole note, with a
lead byte of its own. Orchard derives it from $\mathsf{rseed}$ and $\text{ρ}$, which leaves the
address and the value out of the hash. So a second opening of a commitment is a solution of an
equation whose two sides have independent inputs: one side is a hash of $\mathsf{rseed}'$, and the
other is a function of $\mathsf{g_d}'$ and $\mathsf{v}'$. A discrete-logarithm-breaking adversary
can look for a match between the two sides, which is a claw, at about $2^{126}$ work by the notes'
estimate. The note is still bound, but to that bound and not to the hash's collision resistance,
and an argument like ZIP 2005's cannot be made for it without a further heuristic, about
Sinsemilla's part of the commitment.

## What the model charges

The model counts the circuit from its operations, as it counts the
[IronwoodJoinSplit](statement-ironwood-joinsplit.md#what-the-model-charges). The table below is in
the same digits: Kishu's as its one proof has it, with multiplications
by <!--fig:ijs_kishu_route-->fingerprint<!--/fig-->. It is the same at every [security
floor](security-floors.md), since the [rehashed trees' hash](commitment-tree-hash.md) is BLAKE3 at
each.

| Part | Operations | Digits |
|---|---|---|
| The keys, once | <!--fig:ijs_ops_keys-->four BLAKE2b compressions ($\mathsf{H^{ask}}$, $\mathsf{H^{nk}}$, $\mathsf{H^{rivk\_legacy}}$, $\mathsf{H^{rivk\_int}}$); 51 Sinsemilla chunks; two fixed-base multiplications ($[\mathsf{ask}]\, \mathcal{G}$ and $\mathsf{Commit^{ivk}}$'s randomness); four reductions of hash outputs<!--/fig--> | <!--fig:orchard_ironwood_keys_digits-->232,990<!--/fig--> |
| The second incoming viewing key | <!--fig:ijs_ops_second_ivk-->one fixed-base multiplication<!--/fig--> | <!--fig:orchard_ironwood_second_ivk_digits-->17,272<!--/fig--> |
| An input, but for its path (each of two) | <!--fig:orchard_ironwood_ops_input-->six BLAKE2b compressions ($\text{ψ}$, $\mathsf{rcm}$, the ciphertext's key, and three for $\mathsf{DiversifyHash}$); one ChaCha20 block; 109 Sinsemilla chunks; two fixed-base multiplications ($\mathsf{NoteCommit}$'s randomness and the nullifier's); two variable-base multiplications ($[\mathsf{ivk}]\, \mathsf{g_d}$ and $[\mathsf{ivk}]\, \mathsf{epk}$); one Poseidon over Pallas's base field, the nullifier's; two complete additions (of $\mathsf{cm}$ in the nullifier, and in $\mathsf{DiversifyHash}$); four reductions of hash outputs; 106 other multiplications over Pallas's base field ($\mathsf{DiversifyHash}$'s two maps and isogenies); three field elements' bits (two points' encodings, and the commitment's coordinate); one hash of the leaf<!--/fig--> | <!--fig:orchard_ironwood_input_digits-->702,696<!--/fig--> |
| An input's path (each of two) | <!--fig:sprout_ironwood_tree_height-->27<!--/fig--> levels of a tree that takes no more notes, from the leaf's hash | <!--fig:orchard_ironwood_path_digits-->158,993<!--/fig--> |
| An output's $\text{ρ}$ (each of two) | two BLAKE2b compressions and a reduction, for the hash to the field; and <!--fig:sprout_ironwood_rho_mults-->42<!--/fig--> field multiplications, for the map and the isogeny | <!--fig:orchard_ironwood_rho_digits-->81,293<!--/fig--> |
| An output (each of two) | <!--fig:ijs_ops_output-->three BLAKE2b compressions ($\text{ψ}$, and two for $\mathsf{rcm}$); 109 Sinsemilla chunks; one fixed-base multiplication ($\mathsf{NoteCommit}$'s randomness); two reductions of hash outputs<!--/fig--> | <!--fig:orchard_ironwood_output_digits-->223,242<!--/fig--> |
| Balance | a range check of each of the five values | <!--fig:orchard_ironwood_balance_digits-->110<!--/fig--> |
| Dummy inputs, points of the curve, and canonical $\text{ρ}$ | <!--fig:orchard_ironwood_check_mults-->23<!--/fig--> field multiplications: one for $\mathsf{ak}$, five for each input's path and ephemeral key, and three for each of the outputs' four points; and a range check of each input's $\text{ρ}$ | <!--fig:orchard_ironwood_checks_digits-->2,125<!--/fig--> |
| **Total** | | <!--fig:orchard_ironwood_total_digits-->2,584,944<!--/fig--> |

That is <!--fig:orchard_ironwood_over_ijs_pct-->115<!--/fig-->% of the IronwoodJoinSplit's digits.

The counts are first ones, and several rest on choices that are not final:

- **The alternative by the derivations alone** is not counted. It is this circuit without the
  shared secret, the ciphertext's key, the ChaCha20 block, $\mathsf{DiversifyHash}$, and the leaf's
  ciphertext.
- **$\mathsf{DiversifyHash}$** is three BLAKE2b compressions and two reductions for its hash to the
  field, and <!--fig:diversify_hash_map_mults-->52<!--/fig--> field multiplications for each of its
  two maps with their isogenies, a count by hand that is taken from the [hash to the
  twist](output-rho.md)'s. No gadget for it has been written.
- **The ChaCha20 block**, **the leaf's hash**, and **the path** are as on the
  [SaplingToIronwood statement's page](statement-sapling-recovery.md#what-the-model-charges).
- **Not counted**: a point's encoding beyond its coordinate's bits, which is the sign of its other
  coordinate; and a sixth range check, since the statement has two public balance values where the
  count has one.

## What is not settled

- **An output's $\text{ρ}$.** The [hash to the twist](output-rho.md) has its own list of what is
  not settled.
- **The shape.** Two notes in and two Ironwood notes out is the IronwoodJoinSplit's shape, taken
  here so that the statements can be compared. It has not been decided for recovery.
- **The key binding.** Orchard's $\mathsf{Commit^{ivk}}$ is not binding against a
  discrete-logarithm-breaking adversary, so a witnessed $\mathsf{ivk}$ would give a note as many
  nullifiers as wanted. Balance needs the keys derived from $\mathsf{sk}$, as ZIP 2005's Recovery
  Statement has them and the IronwoodJoinSplit's conditions for the keys do. ZIP 32
  [\[ZIP-32\]](#ref-zip32) derives every Orchard key as an $\mathsf{sk}$, so a wallet that follows
  it has keys of that form. What is open is a key that was made in another way, for example by a
  distributed key generation, which does not give an $\mathsf{sk}$ for its $\mathsf{ask}$. Such a
  key is a [lone key](toironwood-security.md#witnessed-keys-and-lone-keys).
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
- **Notes that a receiver would reject.** The sketch [above](#notes-that-a-receiver-would-reject)
  was adapted from the SaplingToIronwood statement's. Its steps that are particular to Orchard
  have not been checked: that the keys' derivation gives a note one nullifier, and that two
  leaves' nullifiers differ.

## References

- <a id="ref-zip2005"></a>[ZIP-2005] Daira-Emma Hopwood, Jack Grigg. ZIP 2005: Ironwood Quantum
  Recoverability. <https://zips.z.cash/zip-2005>
- <a id="ref-zcash"></a>[Zcash] Daira-Emma Hopwood, Sean Bowe, Taylor Hornby, Nathan Wilcox. Zcash
  Protocol Specification. <https://zips.z.cash/protocol/protocol.pdf>
- <a id="ref-zip32"></a>[ZIP-32] Jack Grigg, Daira-Emma Hopwood. ZIP 32: Shielded Hierarchical
  Deterministic Wallets. <https://zips.z.cash/zip-0032>
