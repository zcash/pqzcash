# Bonsai Lite

Bonsai Lite [\[BonsaiLite\]](#ref-bonsailite) is a stateless hash-based signature scheme. In the
interim protocol's shielded part it is one of the two ways to authorize an
[IronwoodJoinSplit](statement-ironwood-joinsplit.md#the-bonsai-lite-option). The signature is made
outside the proof, over the transaction's digest and a range of its inputs, and it is verified
inside the transaction's proof. So a device that cannot make the proof, such as a hardware wallet,
can authorize a spend, and its key does not leave it.

This page gives the scheme's parameters and its verifier's hash calls. Then it gives what the
IronwoodJoinSplit costs with Bonsai Lite auth: first in Hinoki, where that is measured, and then by
a design that prices it in the other families.

## The scheme

Bonsai Lite is a profile of [Bonsai](auth-bonsai.md) with smaller parameters. Bonsai
[\[Bonsai\]](#ref-bonsai) is the signature scheme that Zcash's transparent outputs can be spent with
since NU8 [\[ZIP-280\]](#ref-zip280). It is specified in ZIP 274 [\[ZIP-274\]](#ref-zip274), with
BLAKE2s and BLAKE2b-512 as its hashes, and it has been audited by OtterSec and by Zellic.

Bonsai Lite is the construction of ZIP 274 with other values. It has a FORS, one-time signatures
with a fixed sum of digits, and a pruned hypertree. Each kind of hash call uses the hash function
that Bonsai's specification gives it.

It is experimental. Its authors describe it as opt-in and pending independent review. They have not
yet established its security level, or how many signatures a key may make. They say that Bonsai's
signing budgets and formal results do not carry over to it.

The table has the profile as its own first release has it, which is version 0.1.0-alpha.1 of the
package `zpq-blake2-144`. An earlier form was released in version 0.5.0-alpha.1 of Bonsai's own
package. It had 18 FORS trees, a top layer of height 11, six bits of the message digest that had to
be zero, and signatures of 9,134 bytes. Keys and signatures of that form do not verify under the
profile.

| | Bonsai | Bonsai Lite |
|---|---|---|
| Node | 20 bytes | <!--fig:bonsai_lite_node_bytes-->18<!--/fig--> bytes |
| Public key | 40 bytes | <!--fig:bonsai_lite_key_bytes-->36<!--/fig--> bytes |
| FORS | 18 trees of height 10 | <!--fig:bonsai_lite_fors-->17 trees of height 10<!--/fig--> |
| Hypertree layers, from the top | heights 16, 8, and 8 | <!--fig:bonsai_lite_layers-->heights 12 and 9<!--/fig--> |
| Bits of the message digest that have to be zero | none | <!--fig:bonsai_lite_zero_bits-->5<!--/fig--> |
| One-time signature | 53 chains of seven steps, with digits that sum to 232 | <!--fig:bonsai_lite_chains-->144<!--/fig--> chains of one step, with digits that sum to <!--fig:bonsai_lite_digit_sum-->91<!--/fig--> |
| Signature | <!--fig:bonsai_sig_bytes-->7,812<!--/fig--> bytes | <!--fig:bonsai_lite_sig_bytes-->8,954<!--/fig--> bytes |

The table leaves out the heights to which a signer builds a key's trees. Bonsai has two kinds of
key: a regular key builds a part of each tree, and a custody key builds each whole. Verification
does not need those heights. A signature has paths of full length for either kind of key, and
the verifier is not told which kind it is.

The two profiles are not separated by the personalizations of their hashes, which are Bonsai's in
both. A key or a signature does not carry a mark of its profile either. So an application has to
choose the verifier from the protocol that it implements.

## The signature

A node of Bonsai Lite is <!--fig:bonsai_lite_node_bits-->144<!--/fig--> bits. Its hashes are BLAKE2s
and BLAKE2b-512, each truncated to a node. A public key is a public seed and the root of a tree,
each a node.

A signature has three kinds of part:

- **A randomizer,** which is a node. The message digest hashes it with the public key and the
  message.
- **A FORS** of <!--fig:bonsai_lite_fors-->17 trees of height 10<!--/fig-->. The digest chooses one
  leaf of each tree. The signature has that leaf's secret and its path, from which a verifier
  computes the tree's root. The hash of the roots is the FORS key.
- **A hypertree of two layers,** of <!--fig:bonsai_lite_layers-->heights 12 and 9<!--/fig--> from
  the top. The digest chooses a leaf of one tree in each layer, and each leaf is a one-time key. The
  key in the bottom layer signs the FORS key, and the key in the top layer signs the bottom tree's
  root. For each layer the signature has the one-time signature, and the path from its key to the
  root of its tree. The top tree's root is in the public key.

The message digest is BLAKE2b-512 in two stages, each with a personalization. The first stage is
over the randomizer, the public key, and the message with its signing context. The second is over
the randomizer, the public seed, and the first stage's output. The digest's first bits choose the
FORS leaves, and the next choose the leaves in the hypertree.
The <!--fig:bonsai_lite_zero_bits-->5<!--/fig--> bits after those have to be zero, and the signer
searches for a randomizer under which they are.

The one-time signature is <!--fig:bonsai_lite_chains-->144<!--/fig--> chains of one step with a
fixed sum of digits, the construction WOTS+C [\[KHRY22\]](#ref-khry22). The digits are bits of a
hash of the signed node and a counter. The signer searches for a counter under which they sum
to <!--fig:bonsai_lite_digit_sum-->91<!--/fig-->, and there are no checksum chains. A verifier
hashes a chain's value once where its digit is zero. So every signature takes the same work to
verify: <!--fig:bonsai_lite_layer_steps-->53<!--/fig--> chain steps a layer.

A signature is <!--fig:bonsai_lite_sig_bytes-->8,954<!--/fig--> bytes,
against <!--fig:bonsai_sig_bytes-->7,812<!--/fig--> bytes for Bonsai.

A verifier of Bonsai Lite does less chain work than one of Bonsai, and more of the rest. A layer
takes <!--fig:bonsai_lite_layer_steps-->53<!--/fig--> chain steps where a layer of Bonsai
takes <!--fig:bonsai_layer_steps-->139<!--/fig-->, and there are two layers where Bonsai has three.
Against that, a one-time key has <!--fig:bonsai_lite_chains-->144<!--/fig--> chain ends to hash
together where a key of Bonsai has 53.

## The verifier in the circuit

| Call | Hash | Calls | Compressions each |
|---|---|---:|---:|
| a chain step | BLAKE2s | <!--fig:bonsai_lite_calls_chain_step-->106<!--/fig--> | 1 |
| a FORS leaf | BLAKE2s | <!--fig:bonsai_lite_calls_fors_leaf-->17<!--/fig--> | 1 |
| a layer's digit hash | BLAKE2s | <!--fig:bonsai_lite_calls_digit_hash-->2<!--/fig--> | 1 |
| a tree's parent | BLAKE2s | <!--fig:bonsai_lite_calls_parent-->191<!--/fig--> | 1 |
| the hash of the FORS roots | BLAKE2b | 1 | <!--fig:bonsai_lite_each_fors_roots-->3<!--/fig--> |
| a one-time public key | BLAKE2b | <!--fig:bonsai_lite_calls_one_time_key-->2<!--/fig--> | <!--fig:bonsai_lite_each_one_time_key-->21<!--/fig--> |
| the message digest's two stages | BLAKE2b | 2 | 1 |
| the public seed's first block | each | 1 | 1 |

Every call but a digit hash and the digest's stages begins with the public seed, padded to a whole
block. That block's compression is done once for each hash, and every such call after it starts from
the result. In a circuit the seed is a private witness, so those two compressions are in the
circuit. Every call of BLAKE2s is then one block, since a node
is <!--fig:bonsai_lite_node_bytes-->18<!--/fig--> bytes. In all a verification
is <!--fig:bonsai_lite_blake2s_compressions-->317<!--/fig--> compressions of BLAKE2s
and <!--fig:bonsai_lite_blake2b_compressions-->48<!--/fig--> of BLAKE2b.

The messages are those of the release's specification. The counts on [Bonsai's
page](auth-bonsai.md#the-verifier-in-the-circuit) are of an earlier revision's messages, in which a
tree's parent was hashed with BLAKE2b. So the two pages' tables differ there by more than the
parameters. The signed message is taken to be a transaction's digest under a signing context
of <!--fig:bonsai_lite_context_bytes-->23<!--/fig--> bytes, which is the prototype's. The digest's
first stage is then one compression.

This page gives the verification by reference to the scheme's specification, and it counts the hash
calls. A statement that verifies a signature needs the verification written out as conditions, which
has not been done.

## The IronwoodJoinSplit with Bonsai Lite auth

The IronwoodJoinSplit with Bonsai Lite auth is one statement that either a spending key or a Bonsai
Lite signature authorizes. An auxiliary input, $\mathsf{derivation}$, chooses between them. Its
value is $\textsf{SK}$ or $\textsf{BONSAI\_LITE}$, and the design below takes it as one bit, the
choice's bit. So a spend of either kind is the same statement, which improves privacy.

Hinoki's prototype has such a statement, which it calls its payment statement
[\[Payment\]](#ref-payment). There an address commits to a hash of a Bonsai Lite public key. One
signature over the transaction's digest and a range of its inputs verifies under that key, whatever
the number of inputs. The key and the signature stay private, and a private bit makes the choice.
The prototype verifies the profile of this page.

### In Hinoki

Hinoki's prototype builds both statements, so its costs are measured. It compiles them at 2 and at 5
notes, and the study's patches add other sizes. The table is with BLAKE2s and a tree of 32 levels,
on one worker, and a time is synthesis and proof together. A word is 128 bits of the message that
the proof opens, and a layout is the power of two of words that a statement lands in.

| Statement | Words | Layout | Proof | Verifying | Proof size |
|---|---:|---|---:|---:|---:|
| IronwoodJoinSplit, 2 in and 2 out | <!--fig:zakura_plain_2_words-->30,916<!--/fig--> | <!--fig:zakura_plain_2_layout-->$2^{16}$<!--/fig--> words | <!--fig:zakura_with_2_js_ms-->309<!--/fig--> ms | <!--fig:zakura_with_2_js_verify-->21.0<!--/fig--> ms | <!--fig:zakura_with_2_js_kb-->59.6<!--/fig--> kbytes |
| IronwoodJoinSplit, 5 in and 5 out | <!--fig:zakura_plain_5_words-->69,332<!--/fig--> | <!--fig:zakura_plain_5_layout-->$2^{17}$<!--/fig--> words | <!--fig:zakura_with_5_js_ms-->612<!--/fig--> ms | <!--fig:zakura_with_5_js_verify-->41.5<!--/fig--> ms | <!--fig:zakura_with_5_js_kb-->69.8<!--/fig--> kbytes |
| IronwoodJoinSplit, 7 in and 7 out | <!--fig:zakura_plain_7_words-->94,880<!--/fig--> | <!--fig:zakura_plain_7_layout-->$2^{17}$<!--/fig--> words | <!--fig:zakura_with_7_js_ms-->694<!--/fig--> ms | <!--fig:zakura_with_7_js_verify-->54.4<!--/fig--> ms | <!--fig:zakura_with_7_js_kb-->75.4<!--/fig--> kbytes |
| With Bonsai Lite auth, 2 in and 2 out | <!--fig:zakura_with_2_words-->61,776<!--/fig--> | <!--fig:zakura_with_2_layout-->$2^{16}$<!--/fig--> words | <!--fig:zakura_with_2_ms-->406<!--/fig--> ms | <!--fig:zakura_with_2_verify-->36.0<!--/fig--> ms | <!--fig:zakura_with_2_kb-->68.2<!--/fig--> kbytes |
| With Bonsai Lite auth, 5 in and 5 out | <!--fig:zakura_with_5_words-->100,352<!--/fig--> | <!--fig:zakura_with_5_layout-->$2^{17}$<!--/fig--> words | <!--fig:zakura_with_5_ms-->700<!--/fig--> ms | <!--fig:zakura_with_5_verify-->54.9<!--/fig--> ms | <!--fig:zakura_with_5_kb-->73.3<!--/fig--> kbytes |
| With Bonsai Lite auth, 7 in and 7 out | <!--fig:zakura_with_7_words-->125,697<!--/fig--> | <!--fig:zakura_with_7_layout-->$2^{17}$<!--/fig--> words | <!--fig:zakura_with_7_ms-->791<!--/fig--> ms | <!--fig:zakura_with_7_verify-->72.6<!--/fig--> ms | <!--fig:zakura_with_7_kb-->76.6<!--/fig--> kbytes |

Bonsai Lite auth adds <!--fig:zakura_auth_words-->30,860<!--/fig--> words at 2 notes. It adds
between <!--fig:zakura_with_added_ms_least-->88<!--/fig--> ms
and <!--fig:zakura_with_added_ms_most-->97<!--/fig--> ms to the proof's time at each of the three
sizes. [Hinoki's measurements](hinoki-measurements.md) have how these were
taken, the other hashes and depths, and what a layout costs.

### In the other families

The statement has not been built in any other family. What follows is a design to price it by, which
is not the prototype's circuit. It is a change to the
[IronwoodJoinSplit](statement-ironwood-joinsplit.md):

- $\mathsf{ak}$ and $\mathsf{nk}$ are witnesses, each checked to be canonical.
- With the spending key, they have to equal the keys that are derived from it. That derivation is
  the IronwoodJoinSplit's own, with its multiplication $[\mathsf{ask}]\, \mathcal{G}$.
- With the signature, $\mathsf{qk}$ is a hash of the Bonsai Lite public key, and the external
  $\mathsf{rivk}$ is a hash of $\mathsf{ak}$ and $\mathsf{nk}$ under $\mathsf{qk}$. One signature
  verifies under the public key, whatever the number of inputs.
- The signature is over the transaction's digest and a half-open range
  $i \leq \mathsf{index} < j$ of the transaction's Ironwood input indices, each end $i, j$ a 16-bit
  integer. The digest commits to the nullifiers in their
  positions, so the range stands for those inputs. The statement has its starting index as a
  public input and the range as a witness, and it checks that the range covers all of its inputs.
  So a signature authorizes the inputs in its range and no others, and several proofs can share
  it.

Each of the spending key's three hashes is one BLAKE2b compression. It shares that compression with
a hash that only the signature needs, which is one compression too:

| With the spending key | With the signature | What the choice selects in the message |
|---|---|---|
| $\mathsf{H^{ask}}$ | the hash of the public key to $\mathsf{qk}$ | four bytes: the domain byte, or the end of the public key |
| $\mathsf{H^{nk}}$ | the block of the padded seed, which starts Bonsai Lite's wide hash | 14 bytes: the spending key beyond the seed's length, or zeros |
| $\mathsf{H^{rivk\_legacy}}$ | the hash of $\mathsf{ak}$ and $\mathsf{nk}$ under $\mathsf{qk}$ | the key, and then $\mathsf{ak}$ and $\mathsf{nk}$ or zeros |

The first two pairs' messages start with the same bytes of the witness, which are the spending key
or the start of the public key. The third pair's output is reduced to the external $\mathsf{rivk}$
under either authorization, so its reduction is shared as well. A shared compression's initial
state, counter, and last-block flag are constants of each use, and a selection between two constants
costs nothing.

With the spending key, three of the verifier's compressions hash other messages, and the signature
cannot verify. So the verifier's checks are gated by the choice: its root against the public key's,
the digest's bits that have to be zero, and each layer's digit sum.

The statement then has <!--fig:ijs_auth_blake2b_compressions-->51<!--/fig--> compressions of BLAKE2b
in its keys and its verifier, which is <!--fig:ijs_auth_shared_compressions-->three<!--/fig--> fewer
than with nothing shared. The sharing saves those and a
reduction: <!--fig:ijs_auth_shared_kishu-->116,251<!--/fig--> digits in Kishu,
and <!--fig:ijs_auth_shared_ands-->109,531<!--/fig--> AND gates in BitZ or Flock. The selection is
priced in each arithmetization by its own rules:

- In BitZ and Flock, bit logic is AND gates, and a selected or gated bit is one gate. That
  is <!--fig:ijs_auth_selection_ands-->1,585<!--/fig--> gates.
- In Kishu, a message word is an addend of one addition in each round. So a selected word is a
  product term in each, and it does not take a digit. A gated value is a term for each field element
  that it takes. That is <!--fig:ijs_auth_selection_kishu_terms-->400<!--/fig--> terms,
  and <!--fig:ijs_auth_selection_kishu_digits-->13<!--/fig--> digits for the choice's bit and the
  end of the public key.

The signed range is four 16-bit words of witness: its two ends, and the two differences that the
comparisons range-check. That is <!--fig:ijs_auth_range_kishu_digits-->24<!--/fig--> digits in
Kishu. Where bit logic is AND gates, the two additions that compare
are <!--fig:ijs_auth_range_ands-->32<!--/fig--> gates. The range follows the transaction's digest in
the signature's message. The first stage of the signature's digest then
hashes <!--fig:ijs_auth_first_stage_bytes-->123<!--/fig--> bytes, which is still one compression.

One signature authorizes every input in its
range. <!--guard:ijs_bonsai_lite_auth_adds_the_same_at_every_size:48d64d-->So Bonsai Lite auth adds
the same to the statement at every
size<!--/guard-->: <!--fig:ijs_auth_added_kishu-->6.91 million<!--/fig--> digits in Kishu.

The tables have the IronwoodJoinSplit at three sizes, and with Bonsai Lite auth at the same
three. <!--guard:ijs_largest_variant_is_largest_either_auth_in_17:5bd5d3-->Seven notes in and seven
out is the largest size at which a statement with either authorization fits the prototype's layout
of $2^{17}$ words<!--/guard-->. The [count of its
sizes](hinoki-measurements.md) shows that. Each family is at its best
configuration, at the 147-bit floor with zero knowledge, on one core.

In Kishu, in one proof:

| Statement | Digits | Time | Proof |
|---|---|---|---|
| IronwoodJoinSplit, 2 in and 2 out | <!--fig:app_ironwood_joinsplit_kishu-->2.56 million<!--/fig--> | <!--fig:tx_ironwood_joinsplit_one_step_s-->0.336<!--/fig--> s | <!--fig:tx_ironwood_joinsplit_one_step_kb-->74 kbytes<!--/fig--> |
| IronwoodJoinSplit, 5 in and 5 out | <!--fig:app_ironwood_joinsplit_5x5_kishu-->6.03 million<!--/fig--> | <!--fig:tx_ironwood_joinsplit_5x5_one_step_s-->0.524<!--/fig--> s | <!--fig:tx_ironwood_joinsplit_5x5_one_step_kb-->75 kbytes<!--/fig--> |
| IronwoodJoinSplit, 7 in and 7 out | <!--fig:app_ironwood_joinsplit_7x7_kishu-->8.35 million<!--/fig--> | <!--fig:tx_ironwood_joinsplit_7x7_one_step_s-->0.629<!--/fig--> s | <!--fig:tx_ironwood_joinsplit_7x7_one_step_kb-->75 kbytes<!--/fig--> |
| With Bonsai Lite auth, 2 in and 2 out | <!--fig:app_ijs_with_bonsai_lite_kishu-->9.47 million<!--/fig--> | <!--fig:tx_ijs_with_bonsai_lite_one_step_s-->0.688<!--/fig--> s | <!--fig:tx_ijs_with_bonsai_lite_one_step_kb-->76 kbytes<!--/fig--> |
| With Bonsai Lite auth, 5 in and 5 out | <!--fig:app_ijs_with_bonsai_lite_5x5_kishu-->12.9 million<!--/fig--> | <!--fig:tx_ijs_with_bonsai_lite_5x5_one_step_s-->0.836<!--/fig--> s | <!--fig:tx_ijs_with_bonsai_lite_5x5_one_step_kb-->76 kbytes<!--/fig--> |
| With Bonsai Lite auth, 7 in and 7 out | <!--fig:app_ijs_with_bonsai_lite_7x7_kishu-->15.3 million<!--/fig--> | <!--fig:tx_ijs_with_bonsai_lite_7x7_one_step_s-->0.934<!--/fig--> s | <!--fig:tx_ijs_with_bonsai_lite_7x7_one_step_kb-->76 kbytes<!--/fig--> |

In BitZ:

| Statement | Bits | Steps | Time | Proof |
|---|---|---|---|---|
| IronwoodJoinSplit, 2 in and 2 out | <!--fig:app_ironwood_joinsplit_bitz-->6.31 million<!--/fig--> | <!--fig:tx_ironwood_joinsplit_bitz_zk_steps-->1<!--/fig--> | <!--fig:tx_ironwood_joinsplit_bitz_zk_s-->0.0732<!--/fig--> s | <!--fig:tx_ironwood_joinsplit_bitz_zk_kb-->315 kbytes<!--/fig--> |
| IronwoodJoinSplit, 5 in and 5 out | <!--fig:app_ironwood_joinsplit_5x5_bitz-->14.9 million<!--/fig--> | <!--fig:tx_ironwood_joinsplit_5x5_bitz_zk_steps-->1<!--/fig--> | <!--fig:tx_ironwood_joinsplit_5x5_bitz_zk_s-->0.108<!--/fig--> s | <!--fig:tx_ironwood_joinsplit_5x5_bitz_zk_kb-->342 kbytes<!--/fig--> |
| IronwoodJoinSplit, 7 in and 7 out | <!--fig:app_ironwood_joinsplit_7x7_bitz-->20.7 million<!--/fig--> | <!--fig:tx_ironwood_joinsplit_7x7_bitz_zk_steps-->2<!--/fig--> | <!--fig:tx_ironwood_joinsplit_7x7_bitz_zk_s-->1.25<!--/fig--> s | <!--fig:tx_ironwood_joinsplit_7x7_bitz_zk_kb-->572 kbytes<!--/fig--> |
| With Bonsai Lite auth, 2 in and 2 out | <!--fig:app_ijs_with_bonsai_lite_bitz-->12.8 million<!--/fig--> | <!--fig:tx_ijs_with_bonsai_lite_bitz_zk_steps-->1<!--/fig--> | <!--fig:tx_ijs_with_bonsai_lite_bitz_zk_s-->0.108<!--/fig--> s | <!--fig:tx_ijs_with_bonsai_lite_bitz_zk_kb-->342 kbytes<!--/fig--> |
| With Bonsai Lite auth, 5 in and 5 out | <!--fig:app_ijs_with_bonsai_lite_5x5_bitz-->21.4 million<!--/fig--> | <!--fig:tx_ijs_with_bonsai_lite_5x5_bitz_zk_steps-->2<!--/fig--> | <!--fig:tx_ijs_with_bonsai_lite_5x5_bitz_zk_s-->1.25<!--/fig--> s | <!--fig:tx_ijs_with_bonsai_lite_5x5_bitz_zk_kb-->572 kbytes<!--/fig--> |
| With Bonsai Lite auth, 7 in and 7 out | <!--fig:app_ijs_with_bonsai_lite_7x7_bitz-->27.2 million<!--/fig--> | <!--fig:tx_ijs_with_bonsai_lite_7x7_bitz_zk_steps-->2<!--/fig--> | <!--fig:tx_ijs_with_bonsai_lite_7x7_bitz_zk_s-->1.25<!--/fig--> s | <!--fig:tx_ijs_with_bonsai_lite_7x7_bitz_zk_kb-->572 kbytes<!--/fig--> |

In Flock:

| Statement | AND gates | Steps | Time | Proof |
|---|---|---|---|---|
| IronwoodJoinSplit, 2 in and 2 out | <!--fig:app_ironwood_joinsplit_flock-->941 million<!--/fig--> | <!--fig:tx_ironwood_joinsplit_flock_zk_steps-->225<!--/fig--> | <!--fig:tx_ironwood_joinsplit_flock_zk_s-->72.4<!--/fig--> s | <!--fig:tx_ironwood_joinsplit_flock_zk_kb-->378 kbytes<!--/fig--> |
| IronwoodJoinSplit, 5 in and 5 out | <!--fig:app_ironwood_joinsplit_5x5_flock-->2,250 million<!--/fig--> | <!--fig:tx_ironwood_joinsplit_5x5_flock_zk_steps-->537<!--/fig--> | <!--fig:tx_ironwood_joinsplit_5x5_flock_zk_s-->173<!--/fig--> s | <!--fig:tx_ironwood_joinsplit_5x5_flock_zk_kb-->378 kbytes<!--/fig--> |
| IronwoodJoinSplit, 7 in and 7 out | <!--fig:app_ironwood_joinsplit_7x7_flock-->3,120 million<!--/fig--> | <!--fig:tx_ironwood_joinsplit_7x7_flock_zk_steps-->745<!--/fig--> | <!--fig:tx_ironwood_joinsplit_7x7_flock_zk_s-->240<!--/fig--> s | <!--fig:tx_ironwood_joinsplit_7x7_flock_zk_kb-->378 kbytes<!--/fig--> |
| With Bonsai Lite auth, 2 in and 2 out | <!--fig:app_ijs_with_bonsai_lite_flock-->947 million<!--/fig--> | <!--fig:tx_ijs_with_bonsai_lite_flock_zk_steps-->226<!--/fig--> | <!--fig:tx_ijs_with_bonsai_lite_flock_zk_s-->72.7<!--/fig--> s | <!--fig:tx_ijs_with_bonsai_lite_flock_zk_kb-->378 kbytes<!--/fig--> |
| With Bonsai Lite auth, 5 in and 5 out | <!--fig:app_ijs_with_bonsai_lite_5x5_flock-->2,260 million<!--/fig--> | <!--fig:tx_ijs_with_bonsai_lite_5x5_flock_zk_steps-->538<!--/fig--> | <!--fig:tx_ijs_with_bonsai_lite_5x5_flock_zk_s-->173<!--/fig--> s | <!--fig:tx_ijs_with_bonsai_lite_5x5_flock_zk_kb-->378 kbytes<!--/fig--> |
| With Bonsai Lite auth, 7 in and 7 out | <!--fig:app_ijs_with_bonsai_lite_7x7_flock-->3,130 million<!--/fig--> | <!--fig:tx_ijs_with_bonsai_lite_7x7_flock_zk_steps-->746<!--/fig--> | <!--fig:tx_ijs_with_bonsai_lite_7x7_flock_zk_s-->240<!--/fig--> s | <!--fig:tx_ijs_with_bonsai_lite_7x7_flock_zk_kb-->378 kbytes<!--/fig--> |

## The verifier alone

A signature may be verified in a proof of its own, beside the proof of the statement that it
authorizes. The verifier is then a circuit by itself, and the frontier page's transaction list has
it. Hinoki's prototype does not build it by itself. What Bonsai Lite auth adds to the prototype's
IronwoodJoinSplit is measured, and is [above](#in-hinoki).

In the other families the verifier alone
is <!--fig:app_bonsai_lite_kishu-->6.94 million<!--/fig--> digits in
Kishu, <!--fig:app_bonsai_lite_bitz-->6.53 million<!--/fig--> bits in BitZ,
and <!--fig:app_bonsai_lite_flock-->6.46 million<!--/fig--> AND gates in Flock. Each family is at
its best configuration, at the 147-bit floor with zero knowledge, on one core:

| Proof system | Steps | Time | Proof |
|---|---|---|---|
| Kishu, in one proof | 1 | <!--fig:tx_bonsai_lite_one_step_s-->0.554<!--/fig--> s | <!--fig:tx_bonsai_lite_one_step_kb-->75 kbytes<!--/fig--> |
| BitZ | <!--fig:tx_bonsai_lite_bitz_zk_steps-->1<!--/fig--> | <!--fig:tx_bonsai_lite_bitz_zk_s-->0.0732<!--/fig--> s | <!--fig:tx_bonsai_lite_bitz_zk_kb-->315 kbytes<!--/fig--> |
| Flock | <!--fig:tx_bonsai_lite_flock_zk_steps-->2<!--/fig--> | <!--fig:tx_bonsai_lite_flock_zk_s-->0.646<!--/fig--> s | <!--fig:tx_bonsai_lite_flock_zk_kb-->378 kbytes<!--/fig--> |

Three things set the cost in Kishu beyond the counts of compressions:

- A call's digest is truncated to a node, so its last compression
  outputs <!--fig:bonsai_lite_narrow_words-->5<!--/fig--> of BLAKE2s's eight words,
  or <!--fig:bonsai_lite_wide_words-->3<!--/fig--> of BLAKE2b's, and the others are not computed.
- The signature's bytes are committed as
  tribits, <!--fig:bonsai_lite_signature_tribits-->23,878<!--/fig--> of them, since BLAKE2 only adds
  its message words.
- Which chains a layer's steps belong to depends on the digits. The cost of giving the steps to
  their chains is not counted.

[Conventional hashes](kishu-circuits.md#conventional-hashes) gives how a compression of each hash is
costed. Neither count is taken from a circuit.

## References

- <a id="ref-zip274"></a>[ZIP-274] Dev Ojha, Roman Akhtariev. ZIP 274: Bonsai: A Post-Quantum
  Transparent Signature Scheme. <https://zips.z.cash/zip-0274>
- <a id="ref-zip280"></a>[ZIP-280] Jack Grigg. ZIP 280: Deployment of the NU8 Network Upgrade.
  <https://zips.z.cash/zip-0280>
- <a id="ref-bonsai"></a>[Bonsai] Valar Group. Bonsai (ZPQ-SHA2-160): experimental hash-based
  signatures for Zcash transparent outputs. 2026. <https://github.com/valargroup/bonsai>. Its
  specification, `docs/spec.md`, for the hash calls.
- <a id="ref-khry22"></a>[KHRY22] Mikhail Kudinov, Andreas Hülsing, Eyal Ronen, Eylon Yogev.
  SPHINCS+C: Compressing SPHINCS+ With (Almost) No Cost. IEEE Symposium on Security and Privacy
  2023. <https://eprint.iacr.org/2022/778>
- <a id="ref-bonsailite"></a>[BonsaiLite] Valar Group. Bonsai Lite. 2026. The document
  `docs/lite.md` of the Bonsai repository, at the [first release of
  `zpq-blake2-144`](https://github.com/valargroup/bonsai/blob/zpq-blake2-144-v0.1.0-alpha.1/docs/lite.md).
  The earlier form is the same document at [release 0.5.0-alpha.1 of
  `zpq-blake2-160`](https://github.com/valargroup/bonsai/blob/zpq-blake2-160-v0.5.0-alpha.1/docs/lite.md).
- <a id="ref-payment"></a>[Payment] The payment statement of the Hinoki prototype, in the repository
  zakura-core/common:
  [`bonsai_payment.rs`](https://github.com/zakura-core/common/blob/46bd38c7a3b3514ad378da983b10225801c3d321/crates/orchard/src/circuit/halo2/pq_shielded/ironwood_joinsplit/bonsai_payment.rs).
