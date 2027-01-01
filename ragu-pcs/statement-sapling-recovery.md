# The SaplingRecovery statement

The SaplingRecovery statement spends notes of the Sapling pool without relying for its security on
the hardness of finding discrete logarithms, on the assumption that nobody could find them while
notes could still be added to the pool.

Sapling's note commitments are Pedersen commitments, which a discrete-logarithm-breaking adversary
can open to any note. So the statement cannot take a note from its commitment alone. It takes the
note from the note's ciphertext, which is on the chain beside the commitment, by decrypting it in
the circuit with the spender's incoming viewing key.

There is one exception, which is by design. Consensus gives the statement a limit. A statement that
takes at most that value out of the pool can be authorized as the Sapling protocol authorizes a
spend, by a spend authorizing key alone. [The pre-quantum spend limit](#the-pre-quantum-spend-limit)
says what that allows and what it risks.

This page gives a first draft of the statement. It is not a specification, and nothing about it has
been proved. [What the model charges](#what-the-model-charges) is a first count. [What is not
settled](#what-is-not-settled) lists the points that are open.

## The mechanism

The pool's tree is [rehashed once](commitment-tree-hash.md), after the Sapling pool has been *closed
to note creation*. A leaf of the rehashed tree holds a note commitment, with the note's ephemeral
key and the first 52 bytes of its ciphertext:

$$
\begin{array}{l}
\MerkleLeafHash{Sapling}(\pos, \mathsf{cm}, \mathsf{ephemeralKey}, \mathsf{C}) = \\
\qquad \MerkleRehash{Sapling}(\textsf{LEAF\_TAG}, \pos,\; \mathsf{cm} \;||\; \mathsf{ephemeralKey} \;||\; \mathsf{C})
\end{array}
$$

Here $\mathsf{C}$ is the first 52 bytes of the note's ciphertext. $\mathsf{MerkleRehash}$ and
$\textsf{LEAF\_TAG}$ are as on the [commitment tree's page](commitment-tree-hash.md).

Only the first 52 bytes of the ciphertext carry the note: its lead byte, its diversifier, its
value, and its $\mathsf{rseed}$ or $\mathsf{rcm}$. The rest is the memo and the authentication tag,
which the statement does not read, so the leaf does not hold them.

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
  as a random function of the key, when an adversary knows and can influence the key. That is not an
  assumption about discrete logarithms, so this argument is not excluded for a
  discrete-logarithm-breaking adversary. The block of a given key is a particular function and not a
  random one, so a proof has to model it, for example as a random oracle.

The first two points rely on what it means for the pool to be closed to note creation: a note made
afterward cannot be spent at all. It is not enough for such a note to have zero value, as [What
closing a pool has to mean](recovery-security.md#what-closing-a-pool-has-to-mean) explains.

**A note that was sent out of band cannot be recovered.** The statement takes a note from its
ciphertext on the chain, and from nothing else. That is the ciphertext to the note's recipient. The
statement does not use the outgoing ciphertext, which a sender need not make decryptable. A
recipient can be given a note in another way, with a ciphertext on the chain that does not encrypt
the note to the recipient's key. The Spend statement could spend such a note, since it does not read
a ciphertext. This statement cannot.

## The statement

The notation and the types are the protocol specification's [\[Zcash\]](#ref-zcash). The key
derivation is that of its § 4.2.2, or ZIP 32's [\[ZIP-32\]](#ref-zip32).
$\mathsf{Derive\_rcm^{Sapling}}$ is as ZIP 2005 [\[ZIP-2005\]](#ref-zip2005) defines it.
$\mathsf{PRF^{nfSaplingDummy}}$ is $\mathsf{PRF^{nfSapling}}$ with the BLAKE2s personalization
$\texttt{“ZcashDnf”}$ in place of $\texttt{“Zcash\_nf”}$. The auxiliary input $\mathsf{derivation}$
says which, and its values $\textsf{ZIP32}$ and $\textsf{PROTOCOL\_SPEC\_422}$ are encoded as $0$
and $1$. Inputs are indexed by $i \in \{0, 1\}$. Each input has its own $\mathsf{nk}_i$, so that an
input can be a note at an external address or at an internal one, which ZIP 32 derives for a
wallet's internal transfers, such as change. The statement does not have any outputs. The value that
it takes out of the pool is public. Where that value goes into the Ironwood pool, an
IronwoodJoinSplit in the same transaction [makes the notes that receive
it](interim-shielded.md#recovering-into-the-ironwood-pool). $\MerkleRehashNode{Sapling}$ is the type
of the rehashed tree's hashes and $\MerkleRehashDepth{Sapling}$ its depth. The commitment tree's
page [defines a valid Merkle path](commitment-tree-hash.md#merkle-paths) in that tree. An entry of a
path is the empty byte sequence $\emptyseq$ where the node on the path has no sibling.
$\MerkleRehashLast{Sapling}$ is the position of that tree's last leaf, which is a constant, since
the tree does not take any more notes. $\mathsf{ChaCha20Block}_{\mathsf{K}}(c)$ is the ChaCha20
block of key $\mathsf{K}$, an all-zero nonce, and counter $c$. Let the Jubjub cofactor
$h_{\mathbb{J}}$ be as defined in § 5.4.9.3 ‘Jubjub’. $\mathsf{saplingPreQuantumSpendLimit}$ is a
value that consensus sets, as [The pre-quantum spend limit](#the-pre-quantum-spend-limit) describes.

A valid instance of a SaplingRecovery statement assures that given a primary input:

$$
\begin{array}{rl}
  ( \mathsf{rt^{rehashed}} \!\!\!\!&{\small ⦂}\; \MerkleRehashNode{Sapling}, \\
    \mathsf{nf}^{\mathsf{old}}_{0..1} \!\!\!\!&{\small ⦂}\; \big(\mathbb{B}^{{\kern-0.1em\tiny\mathbb{Y}}[32]}\big)^{[2]}, \\
    \mathsf{v}^{\textit{SaplingPoolBalance}} \!\!\!\!&{\small ⦂}\; \{ -2^{63}\,..\,2^{63}-1 \}, \\
    \mathsf{saplingPreQuantumSpendLimit} \!\!\!\!&{\small ⦂}\; \{ 0\,..\,2^{63}-1 \}, \\
    \mathsf{SigHash} \!\!\!\!&{\small ⦂}\; \mathsf{MessageHash} )
\end{array}
$$

the prover knows an auxiliary input:

$$
\begin{array}{rl}
  ( \mathsf{derivation} \!\!\!\!&{\small ⦂}\; \{ \textsf{ZIP32}, \textsf{PROTOCOL\_SPEC\_422} \}, \\
    \mathsf{sk} \!\!\!\!&{\small ⦂}\; \mathbb{B}^{[\ell_{\mathsf{sk}}]}, \\
    \mathsf{ask_{par}}, \mathsf{nsk_{par}} \!\!\!\!&{\small ⦂}\; \mathbb{F}_{r_{\mathbb{J}}}, \\
    \mathsf{ovk_{par}}, \mathsf{dk_{par}}, \mathsf{c_{par}} \!\!\!\!&{\small ⦂}\; \mathbb{B}^{{\kern-0.1em\tiny\mathbb{Y}}[32]}, \\
    \mathsf{index} \!\!\!\!&{\small ⦂}\; \{ 2^{31}\,..\,2^{32}-1 \}, \\
    \mathsf{ask} \!\!\!\!&{\small ⦂}\; \mathbb{F}^{\ast}_{r_{\mathbb{J}}}, \\
    \mathsf{path}_{0..1} \!\!\!\!&{\small ⦂}\; \big(\MerkleRehashNode{Sapling}^{[\MerkleRehashDepth{Sapling}]}\big)^{[2]}, \\
    \pos_{0..1} \!\!\!\!&{\small ⦂}\; \{ 0\,..\,\MerkleRehashLast{Sapling} \}^{[2]}, \\
    \mathsf{pre\_nk}_{0..1} \!\!\!\!&{\small ⦂}\; \mathbb{J}^{[2]}, \\
    \mathsf{epk}_{0..1} \!\!\!\!&{\small ⦂}\; \mathbb{J}^{[2]}, \\
    \mathsf{C}_{0..1} \!\!\!\!&{\small ⦂}\; \big(\mathbb{B}^{{\kern-0.1em\tiny\mathbb{Y}}[52]}\big)^{[2]}, \\
    \mathsf{leadByte}_{0..1} \!\!\!\!&{\small ⦂}\; \mathbb{B}^{{\kern-0.1em\tiny\mathbb{Y}}[2]}, \\
    \mathsf{d}_{0..1} \!\!\!\!&{\small ⦂}\; \big(\mathbb{B}^{[88]}\big)^{[2]}, \\
    \mathsf{v}^{\mathsf{old}}_{0..1} \!\!\!\!&{\small ⦂}\; \{ 0\,..\,2^{64}-1 \}^{[2]}, \\
    \mathsf{rseed}_{0..1} \!\!\!\!&{\small ⦂}\; \big(\mathbb{B}^{{\kern-0.1em\tiny\mathbb{Y}}[32]}\big)^{[2]} )
\end{array}
$$

such that the following conditions hold.

For the keys, once:

$$
\begin{array}{l}
\{\;\,   \text{let } I = \mathsf{PRF^{expand}_{c_{par}}}\big([\mathtt{0x11}] \,||\, \mathsf{EncodeExtSKParts}(\mathsf{ask_{par}}, \mathsf{nsk_{par}}, \mathsf{ovk_{par}}, \mathsf{dk_{par}}) \\
\qquad\qquad \,||\, \mathsf{I2LEOSP}_{32}(\mathsf{index})\big) \\
\wedge\; \text{let } I_L = \mathsf{truncate}_{32}(I) \\
\wedge\; \text{let } \mathsf{ask^{derived}} = \\
\qquad \begin{cases}
  \big(\mathsf{ToScalar^{Sapling}}(\mathsf{PRF^{expand}}_{I_L}([\mathtt{0x13}])) + \mathsf{ask_{par}}\big) \bmod r_{\mathbb{J}}, &\text{if } \mathsf{derivation} = \textsf{ZIP32} \\
  \mathsf{ToScalar^{Sapling}}(\mathsf{PRF^{expand}_{sk}}([\mathtt{0x00}])), &\text{otherwise}
\end{cases} \\
\wedge\; \big(\, \mathsf{v}^{\textit{SaplingPoolBalance}} \leq \mathsf{saplingPreQuantumSpendLimit} \;\vee\; \mathsf{ask} = \mathsf{ask^{derived}} \,\big) \\
\wedge\; \text{let } \mathsf{ak} = [\mathsf{ask}]\, \mathcal{G}^{\mathsf{Sapling}} \\
\wedge\; \text{let } \mathsf{ak}{\star} = \mathsf{repr}_{\mathbb{J}}(\mathsf{ak})
\;\}
\end{array}
$$

If $\mathsf{derivation} = \textsf{ZIP32}$, no condition depends on $\mathsf{sk}$. Otherwise, no
condition depends on the parent's key, $\mathsf{c_{par}}$, or $\mathsf{index}$. If
$\mathsf{v}^{\textit{SaplingPoolBalance}} \leq \mathsf{saplingPreQuantumSpendLimit}$, no condition
depends on any of those, or on $\mathsf{derivation}$.

For each input $i \in \{0, 1\}$:

$$
\begin{array}{l}
\{\;\,   \text{let } \mathsf{nk}_i = [h_{\mathbb{J}}]\, \mathsf{pre\_nk}_i \\
\wedge\; \text{let } \mathsf{nk}{\star}_i = \mathsf{repr}_{\mathbb{J}}(\mathsf{nk}_i) \\
\wedge\; \text{let } \mathsf{ivk}_i = \mathsf{CRH^{ivk}}(\mathsf{ak}{\star}, \mathsf{nk}{\star}_i) \\
\wedge\; \mathsf{ivk}_i \neq 0 \\
\wedge\; \text{let } \mathsf{K}_i = \mathsf{KDF^{Sapling}}\big([h_{\mathbb{J}} \cdot \mathsf{ivk}_i]\, \mathsf{epk}_i,\; \mathsf{repr}_{\mathbb{J}}(\mathsf{epk}_i)\big) \\
\wedge\; \text{let } \mathsf{P}_i = \mathsf{C}_i \oplus \mathsf{truncate}_{52}\big(\mathsf{ChaCha20Block}_{\mathsf{K}_\mathit{i}}(1)\big) \\
\wedge\; \mathsf{P}_i = [\mathsf{leadByte}_i] \;||\; \mathsf{LEBS2OSP}_{88}(\mathsf{d}_i) \;||\; \mathsf{I2LEOSP}_{64}(\mathsf{v}^{\mathsf{old}}_i) \;||\; \mathsf{rseed}_i \\
\wedge\; \mathsf{leadByte}_i \in \{ \mathtt{0x01}, \mathtt{0x02} \} \\
\wedge\; \text{let } \mathsf{g_d}_i = \mathsf{DiversifyHash^{Sapling}}(\mathsf{d}_i) \\
\wedge\; \mathsf{g_d}_i \neq \bot \\
\wedge\; \text{let } \mathsf{pk_d}_i = [\mathsf{ivk}_i]\, \mathsf{g_d}_i \\
\wedge\; \text{let } \mathsf{rcm}_i = \mathsf{Derive\_rcm^{Sapling}_{rseed_\mathit{i}}}(\mathsf{leadByte}_i) \\
\wedge\; \mathsf{rcm}_i < r_{\mathbb{J}} \\
\wedge\; \text{let } \mathsf{cm}^{\mathsf{old}}_i = \mathsf{NoteCommit^{Sapling}_{rcm_\mathit{i}}}\big(\mathsf{repr}_{\mathbb{J}}(\mathsf{g_d}_i), \mathsf{repr}_{\mathbb{J}}(\mathsf{pk_d}_i), \mathsf{v}^{\mathsf{old}}_i\big) \\
\wedge\; \text{let } \mathsf{leaf}_i = \MerkleLeafHash{Sapling}\big(\pos_i, \mathsf{Extract}_{\mathbb{J}^{(r)}}(\mathsf{cm}^{\mathsf{old}}_i), \mathsf{repr}_{\mathbb{J}}(\mathsf{epk}_i), \mathsf{C}_i\big) \\
\wedge\; \big(\, \mathsf{v}^{\mathsf{old}}_i = 0 \;\vee\; (\mathsf{path}_i, \pos_i) \textsf{ is a valid Merkle path of depth } \MerkleRehashDepth{Sapling} \\
\qquad\qquad \textsf{from } \mathsf{leaf}_i \textsf{ to } \mathsf{rt^{rehashed}} \,\big) \\
\wedge\; \text{let } \text{ρ}{\star}_i = \mathsf{repr}_{\mathbb{J}}\big(\mathsf{MixingPedersenHash}(\mathsf{cm}^{\mathsf{old}}_i, \pos_i)\big) \\
\wedge\; \mathsf{nf}^{\mathsf{old}}_i = \begin{cases}
  \mathsf{PRF^{nfSapling}_{nk{\star}_\mathit{i}}}(\text{ρ}{\star}_i), &\text{if } \mathsf{v}^{\mathsf{old}}_i \neq 0 \\
  \mathsf{PRF^{nfSaplingDummy}_{nk{\star}_\mathit{i}}}(\text{ρ}{\star}_i), &\text{otherwise}
\end{cases}
\;\}
\end{array}
$$

For balance, over the integers:

$$
\mathsf{v}^{\textit{SaplingPoolBalance}} = \mathsf{v}^{\mathsf{old}}_0 + \mathsf{v}^{\mathsf{old}}_1
$$

A pool's balance value is the net value that leaves that pool, as in the protocol specification. So
$\mathsf{v}^{\textit{SaplingPoolBalance}}$ is the value that leaves the Sapling pool, which is not
negative.

The types carry some of the conditions. Each $\mathsf{epk}_i$ and each $\mathsf{pre\_nk}_i$ is in
$\mathbb{J}$, so the statement checks that it is a point of the curve. Each value is in its range.
$\mathsf{ask}$ is not zero, so $\mathsf{ak}$ is a point of the subgroup of prime order other than
the identity.

$\mathsf{SigHash}$ is not used in any condition. The proof is a signature of knowledge of the
auxiliary input on it.

The statement does not require its two inputs' nullifiers to differ. [Consensus accepts a nullifier
once](interim-shielded.md#a-nullifier-is-accepted-once), within a statement as well as between them,
so one note cannot be in both inputs.

For an input of value zero, $\mathsf{nf}^{\mathsf{old}}_i$ is not the nullifier of a note. It is a
value of another domain, for the reason under [Why each condition is
there](#why-each-condition-is-there). Consensus treats it as a nullifier, since a statement does not
show which of its inputs have value zero.

## The pre-quantum spend limit

The statement ties $\mathsf{ask}$ to a secret by hashing, so that a viewing key does not let its
holder spend, even with discrete logarithms. A user who has a key and not such a secret cannot meet
that condition. The key is then a [lone key](recovery-security.md#witnessed-keys-and-lone-keys),
such as an extended spending key that was exported without its wallet's seed.

The limit is for such a user. $\mathsf{saplingPreQuantumSpendLimit}$ is a primary input, and
consensus sets it. A statement that takes at most that value out of the Sapling pool does not have
to derive $\mathsf{ask}$. Any $\mathsf{ask}$ with
$\mathsf{ak} = [\mathsf{ask}]\, \mathcal{G}^{\mathsf{Sapling}}$ is accepted, as in the Sapling
protocol's Spend statement. A statement that takes more out of the pool has to derive
$\mathsf{ask}$.

- **What it costs.** At or under the limit, spend authority rests on discrete logarithms. A
  discrete-logarithm-breaking adversary that holds a note's full viewing key can find $\mathsf{ask}$
  from $\mathsf{ak}$, and spend the note in such a statement. That holds for the notes of any key,
  and not only for those of lone keys, in any statement that takes at most the limit out of the
  pool. That is an accepted limitation.
- **What it does not cost.** Balance does not depend on the derivation of $\mathsf{ask}$. An
  input's address still fixes its $\mathsf{ivk}_i$, and so its $\mathsf{nk}_i$ and its nullifier,
  as under [Balance](#notes-that-a-receiver-would-reject). So the limit puts notes at risk of theft,
  and does not let value be created.
- **The same exposure as before.** The Sapling protocol's Spend statement accepts any
  $\mathsf{ask}$ for a note's $\mathsf{ak}$, at any value. So the limit does not add an exposure.
  It keeps a part of the earlier one open, for small values. The remedy is the same in both cases:
  to move funds to the Ironwood pool before such an adversary exists.
- **What it reveals.** It does not reveal anything more. The value that leaves the pool is already a
  primary input, and a proof does not show whether its $\mathsf{ask}$ was derived.
- **Whom it serves.** A holder of $\mathsf{ask}$ itself. A group that shares $\mathsf{ask}$ by a
  threshold scheme does not hold it in one place, and would have to reconstruct it. The limit is on
  the total that a statement takes out of the pool, over both of its inputs. So a note of more value
  than the limit cannot be spent in this way, since a note is spent whole.
- **Who sets it.** The limit is a primary input, so the circuit does not fix it. A network upgrade
  can set it, and a soft fork can lower it. At zero, every statement that takes value out of the
  pool has to derive $\mathsf{ask}$.
- **Only for this statement.** The OrchardRecovery statement does not have such a limit, because
  its key derivation checks are not only required for spend authentication. They are also required
  for Balance, since they fix the nullifier as well.

The limit is for one statement, so by itself it does not bound the value that leaves the pool in
this way over time. How consensus chooses the limit for each statement is [not
settled](#what-is-not-settled).

## Flow diagram for the SaplingRecovery statement

These diagrams show, approximately, the derivation of Sapling-protocol keys, addresses, notes, note
commitments, and nullifiers, as the statement enforces it. They follow the flow diagram for the
Orchard protocol in ZIP 2005 [\[ZIP-2005\]](#ref-zip2005). They omit type conversions between curve
points, field elements, byte sequences, and bit sequences, so they are not precise enough to be used
directly as a guide for an implementation.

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
  dummyA( ) -->|in the Spend statement| dummyB( )
  dummyC( ) ==>|only in this statement| dummyD( )
```

A thin line is a derivation that the Sapling protocol's Spend statement enforces as well. A bold
line is one that only this statement enforces. The Spend statement takes $\mathsf{ak}$,
$\mathsf{g_d}$, and $\mathsf{rcm}$ as auxiliary inputs, makes $\mathsf{nk}$ from $\mathsf{nsk}$, and
does not read a ciphertext.

The first diagram is of one input. It starts from $\mathsf{ak}$, which the second diagram derives.
The $\mathsf{Sapling}$ superscripts on $\mathsf{Derive\_rcm^{Sapling}}$ and
$\MerkleLeafHash{Sapling}$ are omitted. $\mathsf{Derive\_rcm^{Sapling}}$ takes the note's lead byte
and its $\mathsf{rseed}$, which are drawn as one value. Where the lead byte is $\mathtt{0x01}$, the
plaintext's $\mathsf{rseed}$ holds $\mathsf{rcm}$ itself (as a byte sequence). The diagram is of an
input of value other than zero. An input of value zero has $\mathsf{PRF^{nfSaplingDummy}}$ in place
of $\mathsf{PRF^{nfSapling}}$, and its path is not checked.

```mermaid
graph BT
  classDef default stroke:#111111;
  classDef func fill:#d0ffb8;
  classDef sensitive fill:#ffb0b0;
  classDef circuit stroke:#000000, fill:#fffff0;
  classDef spacer opacity:0;
  %% The order of the lines below sets the layout, so it is not to be tidied.

  Input:::circuit
  subgraph Input["<div style='margin:1.1em;font-size:20px'><b>SaplingRecovery per-input</b></div>"]
    direction BT
    Hrcm["Derive_rcm"]:::func
    rcm([rcm])
    r(["(leadByte, rseed)"])
    ivk([ivk])
    ivkmul["［ivk］g<sub>d</sub>"]:::func
    DiversifyHash:::func
    gd([g<sub>d</sub>])
    pkd([pk<sub>d</sub>])
    d([#8239;d#8239;])
    v([#8239;v#8239;])
    KA["KA<sup>Sapling</sup>.Agree"]:::func
    KDF["KDF<sup>Sapling</sup>"]:::func
    K([#8239;K#8239;])
    Decrypt[ChaCha20]:::func
    epk([epk])
    C([#8239;C#8239;])
    NoteCommit:::func
    cm([cm])
    nk([nk])
    CRHivk["CRH<sup>ivk</sup>"]:::func
    ak([ak])
    nkh([pre_nk])
    mulh["［h<sub>𝕁</sub>］pre_nk"]:::func
    Mix[MixingPedersenHash]:::func
    rho([#8239;ρ#8239;])
    PRFnf["PRF<sup>nfSapling</sup>"]:::func
    nf([nf])
    pos([pos])
    Leaf[MerkleLeafHash]:::func
    leaf([leaf])
    path([path])
    Path[Merkle path check]:::func
    rt([rt<sup>rehashed</sup>])
    top1( ):::spacer
    top2( ):::spacer
    r ==> Hrcm
    Hrcm ==> rcm
    rcm --> NoteCommit
    Decrypt ==> r
    dummyC1( ):::spacer ~~~ CRHivk
    nk --> CRHivk
    ak --> CRHivk
    dummyC2( ):::spacer ~~~ CRHivk
    dummyC3( ):::spacer ~~~ CRHivk
    CRHivk --> ivk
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
    nkh ==> mulh
    mulh ==> nk
    nk --> PRFnf
    dummyM1( ):::spacer ~~~ Mix
    cm ---> Mix
    dummyM2( ):::spacer ~~~~~ Mix
    pos --> Mix
    Mix --> rho
    rho --> PRFnf
    PRFnf --> nf
    pos ==> Path
    pos ==> Leaf
    pos ~~~ dummyp( ):::spacer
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

The second diagram is of the keys, which the statement derives once. $\mathsf{CKDsk}$ is ZIP 32's
derivation of a child's extended spending key [\[ZIP-32\]](#ref-zip32). The statement enforces the
part of it that gives $\mathsf{ask^{derived}}$. A label on a line into $\mathsf{ask^{derived}}$ is
the value of $\mathsf{derivation}$ for which the line applies. The dotted line is a constraint that
holds only under the condition on its label: $\mathsf{ask}$ has to be $\mathsf{ask^{derived}}$ when
the statement takes more than the [limit](#the-pre-quantum-spend-limit) out of the pool. At or under
the limit, $\mathsf{ask}$ is an auxiliary input that is not constrained in that way.

```mermaid
graph BT
  classDef default stroke:#111111;
  classDef func fill:#d0ffb8;
  classDef sensitive fill:#ffb0b0;
  classDef circuit stroke:#000000, fill:#fffff0;
  classDef spacer opacity:0;

  Keys:::circuit
  subgraph Keys["<div style='margin:1.1em;font-size:20px'><b>SaplingRecovery key derivation</b></div>"]
    direction BT
    sk([sk]):::sensitive ==> Hask["PRF<sup>expand</sup>［0x00］"]:::func
    par(["(ask<sub>par</sub>, nsk<sub>par</sub>, ovk<sub>par</sub>, dk<sub>par</sub>, c<sub>par</sub>)"]):::sensitive
    par ==> CKDsk:::func
    index([index]) ==> CKDsk
    Hask ==>|"derivation =<br>PROTOCOL_SPEC_422"| askd{{"ask<sup>derived</sup>"}}:::sensitive
    CKDsk ==>|"derivation =<br>ZIP32"| askd
    askd ==>|"constrained if<br>v<sup>SaplingPoolBalance</sup> #gt;<br>saplingPreQuantumSpendLimit"| ask([ask]):::sensitive
    ask ==> DerivePublic:::func ==> ak([ak])
    ak ~~~ top( ):::spacer
  end
  %% The sixth link, from the derived value to ask, is dotted: it is a constraint that applies
  %% only under the condition on its label. A link's number is its place among the links above.
  linkStyle 5 stroke-dasharray: 9 6;
```

## Why each condition is there

- **The keys.** Sapling's $\mathsf{ivk}$ is a BLAKE2s hash of $\mathsf{ak}$ and $\mathsf{nk}$. That
  hash does not rest on discrete logarithms, so a witnessed $\mathsf{ak}$ and $\mathsf{nk}$ would
  already fix a note's nullifier, and balance would hold. Spend authority needs more. A holder of
  the full viewing key has $\mathsf{ak}$ and $\mathsf{nk}$, and could find $\mathsf{ask}$ and
  $\mathsf{nsk}$ as discrete logarithms. The binding of $\mathsf{CRH^{ivk}}$ does not help against a
  party that already has the values that it binds. So the statement derives $\mathsf{ask}$ by
  hashing, from a secret that a viewing key does not give, in one of two ways. The first is the
  protocol specification's, from a spending key (§ 4.2.2). The second is one ZIP 32 step from a
  parent's key: a child's $\mathsf{ask}$ is its parent's plus a hash output. So the key binding is a
  proof of one of the two derivations. A statement at or under the [pre-quantum spend
  limit](#the-pre-quantum-spend-limit) is excepted from it.
- **$\mathsf{ask}$ is not zero**, as in § 4.2.2 of the protocol specification. So $\mathsf{ak}$ is a
  point of the subgroup of prime order other than the identity. That is what § 5.6.3.3 of the
  specification requires of a full viewing key's $\mathsf{ak}$, and what the Spend statement's check
  that $\mathsf{ak}$ is not of small order gives. The security argument does not need it. The
  identity is well defined as a RedJubjub key, and $\mathsf{ak}$ is in elliptic curve arithmetic
  only where it is derived.
- **$\mathsf{nk}$ is not derived.** The statement does not derive an input's $\mathsf{nk}_i$, and
  does not require an $\mathsf{nsk}$ for it. Balance does not need more: an input's address fixes
  its $\mathsf{ivk}_i$, and so $\mathsf{ak}{\star}$ and $\mathsf{nk}{\star}_i$, as under
  [Balance](#notes-that-a-receiver-would-reject). Spend authority does not need more either. A
  holder of the full viewing key, or of the proof authorizing key, does not have a derivation of
  $\mathsf{ask}$. A discrete-logarithm-breaking adversary could find $\mathsf{nsk}$ from
  $\mathsf{nk}$, so a condition on $\mathsf{nsk}$ would not exclude anybody. This also has the
  advantage of removing the complexity that would otherwise be needed to account for [derivation of
  internal spending keys](https://zips.z.cash/zip-0032#deriving-a-sapling-internal-spending-key).

  Spendability is another matter: a free $\mathsf{nk}$ is one of the things that a roadblock by an
  input of value zero would use. That is why such an input does not reveal a nullifier.
- **$\mathsf{nk}$ is in the subgroup.** The Spend statement's $\mathsf{nk}$ is
  $[\mathsf{nsk}]\, \mathcal{H}^{\mathsf{Sapling}}$, which can be any point of the subgroup of prime
  order. This statement accepts the same points. The auxiliary input $\mathsf{pre\_nk}_i$ is checked
  to be a point of the curve, and $\mathsf{nk}_i$ is its multiple by the cofactor $h_{\mathbb{J}}$,
  which is in the subgroup. That takes the check and three doublings, where
  $[\mathsf{nsk}]\, \mathcal{H}^{\mathsf{Sapling}}$ would take a fixed-base multiplication.
- **Why the ZIP 32 step pins $\mathsf{ask}$.** In that derivation the statement does not constrain
  $\mathsf{ask_{par}}$ in any other condition, and what is added to it comes from hashing twice. $I$
  commits to it: $I$ is $\mathsf{PRF^{expand}}$ of the parent's parts and the index, under the chain
  code. Then $I_L$, the first 32 bytes of $I$, is expanded again into the value that is added, with
  $\mathsf{PRF^{expand}}$ as a random oracle. So an adversary that aims at a given $\mathsf{ask}$
  has to fix $\mathsf{ask_{par}}$ before it learns what will be added to it. If $I$ did not take
  $\mathsf{ask_{par}}$, the adversary could choose it last, as whatever makes the sum come out. The
  statement would then not tie $\mathsf{ask}$ to a secret. The parent's other parts are in $I$
  because ZIP 32 puts them there, and the statement does not constrain them in any other way.
- **One hash for both derivations.** In each, $\mathsf{ask}$ comes from one output of
  $\mathsf{PRF^{expand}}$. The derivations differ in the key and the input of that call, and in what
  is added to its result. So a circuit can use the same instance of BLAKE2b-512 for both, with those
  selected by $\mathsf{derivation}$. The inputs differ between the derivations, $[\mathtt{0x00}]$
  against $[\mathtt{0x13}]$, so a call of one derivation is not a call of the other.
- **Internal addresses.** ZIP 32 derives an internal key from an account's key, for a wallet's
  internal transfers, such as change. The internal key has the same $\mathsf{ask}$ and another
  $\mathsf{nk}$. Each input has its own $\mathsf{nk}_i$, so one proof can spend a note at an
  external address and a note at an internal one. The statement does not need the internal key's
  derivation.
- **The ephemeral key's encoding.** $\mathsf{KDF^{Sapling}}$ hashes the 32 bytes of the Output
  description's field, and the statement gives it the canonical encoding of the point
  $\mathsf{epk}_i$. Those are the same bytes for every Output description on the chain. A point of
  Jubjub with a zero $u$-coordinate has a second encoding, which is not canonical. ZIP 216
  [\[ZIP-216\]](#ref-zip216) disallows it from NU5, and records that no publicly visible field of an
  earlier transaction has one. So that rule is enforced for the whole chain. It leaves one case, a
  non-canonical encoding of $\mathsf{pk_d}$ in the plaintext of an outgoing ciphertext, which a
  decryption has to reject. That case does not arise here. The statement does not read an outgoing
  ciphertext, and it computes $\mathsf{pk_d}$ from $\mathsf{ivk}_i$ and $\mathsf{g_d}_i$.
- **Small-order points.** The Spend statement checks that $\mathsf{g_d}$ and $\mathsf{ak}$ are not
  of small order. Here $\mathsf{ak}$ is not, since $\mathsf{ask}$ is not zero, and $\mathsf{g_d}$ is
  not, since $\mathsf{DiversifyHash^{Sapling}}$ gives a point of the subgroup of prime order other
  than the identity. $\mathsf{epk}$ is not either, by a consensus rule: § 4.5 of the specification
  requires that an Output description's $\mathsf{cv}$ and $\mathsf{epk}$ are not of small order, and
  the ephemeral key in a leaf is an Output description's.
- **Decryption.** The shared secret, the key derivation, and one ChaCha20 block give the 52 bytes
  that encode the note, as under [The mechanism](#the-mechanism).
- **The diversified base.** $\mathsf{g_d}$ is computed from the plaintext's diversifier. If it were
  a free witness, then for a fixed $\mathsf{ivk}$ another $\mathsf{g_d}$ would change the
  commitment's opening without changing $\mathsf{rcm}$.
- **The commitment's randomness.** $\mathsf{Derive\_rcm^{Sapling}}$ is ZIP 2005's name for the two
  ways in which a Sapling note has its $\mathsf{rcm}$. The plaintext's field is $\mathsf{rseed}$ for
  every note, as in the protocol specification. For a note from before Canopy, with lead byte
  $\mathtt{0x01}$, it holds $\mathsf{rcm}$ itself (as a byte sequence). The statement requires that
  $\mathsf{rcm}$ to be below $r_{\mathbb{J}}$, as a receiver's wallet does. For a later note, with
  lead byte $\mathtt{0x02}$, $\mathsf{rcm}$ is derived from it, and the derivation gives a value
  below $r_{\mathbb{J}}$. So the condition $\mathsf{rcm}_i < r_{\mathbb{J}}$ can fail only for lead
  byte $\mathtt{0x01}$.
- **The nullifier** is the Sapling pool's own, in the pool's own nullifier set, so that a note spent
  before the pool was closed to note creation cannot be recovered as well. [A note spent in both
  eras](recovery-security.md#a-note-spent-in-both-eras) has the argument. It takes the note's
  position in the Sapling tree, which the rehashed tree keeps.
- **The position.** An input's position is at most $\MerkleRehashLast{Sapling}$. A valid path
  already gives that, so the bound only adds something for an input of value zero. The argument does
  not need it.
- **An input of value zero** does not need a path, as in the Spend statement, so that a statement
  does not show how many notes it spends. A leaf then does not pin it. Its $\mathsf{nk}$, its
  commitment's opening, and its position are the spender's to choose, and for lead byte
  $\mathtt{0x01}$ so is $\mathsf{rcm}$. If such an input revealed a nullifier, it could be a
  roadblock. Take a discrete-logarithm-breaking adversary that has a recipient's $\mathsf{nk}$,
  which a full viewing key holds. It could open the commitment of the recipient's note as a note of
  value zero at an address of its own, by solving for $\mathsf{rcm}$. With the recipient's
  $\mathsf{nk}$ and the note's position, that input would have the note's nullifier. Once it was
  revealed, the note could not be recovered. The Spend statement is safe against the same input only
  while a Pedersen commitment binds. So an input of value zero reveals
  $\mathsf{PRF^{nfSaplingDummy}}$ of the same inputs. BLAKE2s under another personalization is
  another hash, and that value equals a note's nullifier only by a collision between the two. A note
  of value zero that is in the tree is treated in the same way. It does not carry any value, so its
  recipient does not lose anything. A wallet makes a fresh note of value zero for each such input,
  as § 4.8.2 of the protocol specification describes, since a given note always gives the same
  value.
- **Not checked**: the authentication tag, the memo, and the ephemeral key's derivation. The
  statement's checks are meant to be a subset of what recipients' wallets checked. A check stricter
  than theirs would let a sender, before the pool was closed to note creation, pay with a note that
  the statement rejects.
- **The ephemeral key's equation.** Under ZIP 212 a note with lead byte $\mathtt{0x02}$ has
  $\mathsf{esk} = \mathsf{ToScalar^{Sapling}}(\mathsf{PRF^{expand}_{rseed}}([\mathtt{0x05}]))$ and
  $\mathsf{epk} = [\mathsf{esk}]\, \mathsf{g_d}$, and a recipient checks it. The statement does
  not. Here the equation would bind nothing: the ephemeral key is in the leaf, a candidate
  $\mathsf{ivk}$ gives one plaintext, and the plaintext's diversifier gives $\mathsf{g_d}$. So
  every value in the equation is already determined. It is also not available for every note: a
  note from before Canopy has no derived $\mathsf{esk}$, which is why this statement has to pin
  $\mathsf{g_d}$ by $\mathsf{DiversifyHash}$. In
  [OrchardRecovery](statement-orchard-recovery.md#pinning-the-diversified-base) every note has a
  derived $\mathsf{esk}$, and there the same equation is a second way to pin $\mathsf{g_d}$.

## Notes that a receiver would reject

The statement accepts some notes that an honest receiver's wallet would reject on decrypting them,
by § 4.20.2 of the protocol specification. They are notes whose commitment the statement can open
from the leaf's bytes, and which fail a check that the statement does not make:

- a ciphertext whose authentication tag does not verify;
- a note with lead byte $\mathtt{0x02}$ whose ephemeral key was not derived from its
  $\mathsf{rseed}$; and
- a note whose lead byte is not the one allowed at its height, if the statement allows both
  everywhere.

Accepting them is not meant to weaken the statement. The argument below is a sketch, as the
[argument for the statement](recovery-security.md) is.

**Balance.** A note's commitment was made by an Output statement that also committed its value, so
the value that the commitment opens to was taken from the sender. While notes could be added, nobody
could open a Pedersen commitment in two ways, so the opening that the sender knew is the only one
that any ciphertext made then can decrypt to. After that the leaf's bytes are fixed, and another
opening needs a candidate key whose one plaintext happens to open the commitment. None of this uses
a check that a receiver makes and the statement does not. So a note that the statement accepts is
spent for the value that was committed, whether a receiver would have accepted it or not. It is
spent once: the opening fixes $\mathsf{pk_d}$ and $\mathsf{g_d}$ and so $\mathsf{ivk}_i$, which
fixes $\mathsf{ak}{\star}$ and $\mathsf{nk}{\star}_i$ by the collision resistance of
$\mathsf{CRH^{ivk}}$. The nullifier is a function of $\mathsf{nk}{\star}_i$, the commitment, and the
position.

**Spend authority.** The statement requires an $\mathsf{ask}$ for the $\mathsf{ak}$ that is in the
incoming viewing key of the address in the commitment. Above the [pre-quantum spend
limit](#the-pre-quantum-spend-limit), that $\mathsf{ask}$ also has to be derived by hashing, from a
spending key or from a parent's key. All of that is the same for a note that a receiver would
reject. Its sender knows the note and not the recipient's keys, so the sender is no nearer to
spending it than to spending a note that the receiver accepted.

**Spendability.** Faerie Gold needs two notes that a receiver accepted, and a note that the
receiver rejected is not one of them. A roadblock needs the adversary's note to have the nullifier
of a receiver's valid note. A Sapling nullifier is a BLAKE2s hash of $\mathsf{nk}$ and of a point
made from the commitment and the position. Two leaves have two positions, and their points differ
unless their commitments are related by a known multiple of the mixing hash's base, which a note's
maker could not arrange while discrete logarithms were hard. So a rejected note in another leaf
has another nullifier, and the same leaf under another key is a second opening, which is Balance's
case above.

What does change is that a recipient can spend a note that their wallet never counted. The value
is theirs: it was committed to their address. The pool's balance is unaffected, since the value
was in the pool from the time the note was made.

## What the model charges

The model counts the circuit from its operations, as it counts the
[IronwoodJoinSplit](statement-ironwood-joinsplit.md#what-the-model-charges). The table below is in
the same digits: Kishu's as its one proof has it, with multiplications
by <!--fig:ijs_kishu_route-->fingerprint<!--/fig-->. It is the same at every [security
floor](security-floors.md), since the [rehashed trees' hash](commitment-tree-hash.md) is BLAKE2s at
each.

| Part | Operations | Digits |
|---|---|---|
| The keys, once | <!--fig:sapling_recovery_ops_keys-->three BLAKE2b compressions (two for $I$, and one for $\mathsf{ask}$); one reduction of a hash output; one fixed-base multiplication on Jubjub ($[\mathsf{ask}]\, \mathcal{G}$); one field element's bits (the encoding of $\mathsf{ak}$)<!--/fig--> | <!--fig:sapling_recovery_keys_digits-->142,023<!--/fig--> |
| An input, but for its path (each of two) | <!--fig:sapling_recovery_ops_input-->two BLAKE2b compressions ($\mathsf{KDF^{Sapling}}$, and $\mathsf{rcm}$'s); three BLAKE2s compressions ($\mathsf{CRH^{ivk}}$, $\mathsf{DiversifyHash}$'s, and the nullifier's); one ChaCha20 block; one reduction of a hash output; one fixed-base multiplication on Jubjub ($\mathsf{NoteCommit}$'s randomness); two variable-base multiplications on Jubjub ($[\mathsf{ivk}]\, \mathsf{epk}$ and $[\mathsf{ivk}]\, \mathsf{g_d}$); 194 Pedersen chunks ($\mathsf{NoteCommit}$'s); 17 single additions on Jubjub; nine single doublings on Jubjub; 25 other multiplications over Jubjub's base field; eight field elements' bits (seven points' encodings or decodings, and the commitment's coordinate); one hash of the leaf<!--/fig--> | <!--fig:sapling_recovery_input_digits-->852,653<!--/fig--> |
| An input's path (each of two) | <!--fig:sprout_recovery_tree_height-->27<!--/fig--> levels of a tree that takes no more notes, from the leaf's hash | <!--fig:sapling_recovery_path_digits-->225,521<!--/fig--> |
| Balance | a range check of each of the three values | <!--fig:sapling_recovery_balance_digits-->66<!--/fig--> |
| The spend limit | a range check of the limit; a comparison of the value that leaves the pool with it; one field element's bits (the witnessed $\mathsf{ask}$) | <!--fig:sapling_recovery_limit_digits-->129<!--/fig--> |
| **Total** | | <!--fig:sapling_recovery_total_digits-->2,298,565<!--/fig--> |

In digits <!--guard:sapling_recovery_smaller:24761e-->the circuit is smaller than the
IronwoodJoinSplit<!--/guard-->, at <!--fig:sapling_recovery_over_ijs_pct-->90<!--/fig-->% of its
digits.

An input has <!--fig:sapling_recovery_input_mults-->7,502<!--/fig--> multiplications over Jubjub's
base field, and <!--guard:sapling_input_variable_base_most:3d634f-->its two variable-base
multiplications are over half of them<!--/guard-->,
at <!--fig:sapling_recovery_variable_base_pct-->87<!--/fig-->%.

The counts are first ones, and several rest on choices that are not final:

- **Jubjub's arithmetic** is counted from the curve's formulas: six products for a complete
  addition, five for a doubling, and three for an addition on the Montgomery form. A multiplication
  over Jubjub's base field is priced as one over Pallas's, each being the emulation of a prime of
  255 bits.
- **The curve's constant.** An addition's and a doubling's products include one with a factor that
  is a multiple by the curve's constant $d$. Where a relation is tested as an integer, as on the
  route of this table, that costs nothing more. Where a product's factors have to fit limbs, the
  multiple is reduced first, and an input
  has <!--fig:sapling_recovery_input_mults_reduced-->8,569<!--/fig--> multiplications.
- **The ChaCha20 block** is <!--fig:sapling_recovery_chacha20_digits-->16,109<!--/fig--> digits,
  counted from the model's BLAKE2s compression, which
  is <!--fig:sapling_recovery_blake2s_digits-->16,096<!--/fig-->: a quarter-round is BLAKE2's G
  function without its two additions of message words. No circuit for it has been written.
- **The leaf's hash** is charged as a message of the tree's hash: the commitment, the ephemeral key,
  and 52 bytes. That is <!--fig:ciphertext_leaf_calls-->two<!--/fig--> compressions of
  BLAKE2s.
- **The path** is charged as the model's tree for a pool that takes no more notes.
- **Not counted**: the key derivation's addition modulo $r_{\mathbb{J}}$; the selection between the
  two key derivations; the selection by the spend limit's comparison of whether $\mathsf{ask}$ has
  to be derived; the selection of $\mathsf{rcm}$ by the lead byte; the selection of the nullifier's
  personalization by whether the value is zero; the check that $\mathsf{ask}$ is not zero; the
  comparison of a position with the last one; and the check that a note from before Canopy has
  $\mathsf{rcm}$ below $r_{\mathbb{J}}$.

## What is not settled

- **The number of inputs.** Two is the IronwoodJoinSplit's, taken here so that the statements can be
  compared. It has not been decided for recovery.
- **The policy for the limit.** How consensus sets the limit for each statement is open. The
  policy has to bound the value that leaves the pool in this way over time. It should keep one
  spender from crowding out the others, and it could give a larger note its turn.
- **The leaf's hash and the tree's**, and the tree's depth.
- **Closing the pool to note creation.** The Sapling pool is closed to deposits and still allows
  payments within it, which add notes. What consensus must enforce before this statement is used:
  that no note is added to the tree, and that the old protocol's spends are no longer accepted once
  their proofs and signatures can be forged.
- **The argument.** It is to have the shape of ZIP 2005's [\[ZIP-2005\]](#ref-zip2005) informal
  argument for the binding of note commitments, with decryption under a fresh key in the place of
  its hash, and the ChaCha permutation modelled directly, since an adversary knows and can influence
  the key. Before any argument, more attempts to break the mechanism.
- **Should the lead byte be constrained to be consistent with $\pos$?** That is possible because we
  know which positions are before and after Canopy activation. (In the "grace period", as extended
  by wallet implementations at the time, both lead bytes can be allowed.) This constraint does not
  appear to be necessary to the security argument, but it may act as defence-in-depth against
  unmodelled attacks for notes created after Canopy.

## References

- <a id="ref-zcash"></a>[Zcash] Daira-Emma Hopwood, Sean Bowe, Taylor Hornby, Nathan Wilcox. Zcash
  Protocol Specification. <https://zips.z.cash/protocol/protocol.pdf>
- <a id="ref-zip216"></a>[ZIP-216] Jack Grigg, Daira-Emma Hopwood. ZIP 216: Require Canonical Jubjub
  Point Encodings. <https://zips.z.cash/zip-0216>
- <a id="ref-zip32"></a>[ZIP-32] Jack Grigg, Daira-Emma Hopwood. ZIP 32: Shielded Hierarchical
  Deterministic Wallets. <https://zips.z.cash/zip-0032>
- <a id="ref-zip2005"></a>[ZIP-2005] Daira-Emma Hopwood, Jack Grigg. ZIP 2005: Ironwood Quantum
  Recoverability. <https://zips.z.cash/zip-2005>
