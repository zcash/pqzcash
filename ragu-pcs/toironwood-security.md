# A sketch of the security argument for the ToIronwood statements

This page sketches why the [SproutToIronwood](statement-sprout-recovery.md),
[SaplingToIronwood](statement-sapling-recovery.md), and
[OrchardToIronwood](statement-orchard-recovery.md) statements are meant to be sound against a
discrete-logarithm-breaking adversary. It is a sketch and not a proof. Where ZIP 2005
[\[ZIP-2005\]](#ref-zip2005) already has a part of the argument, that part is recapped and not
repeated. [What is not argued](#what-is-not-argued) lists the gaps.

## The setting

- **The adversary** can find discrete logarithms in Pallas and Jubjub. So it can open a Pedersen or
  Sinsemilla commitment to any message, and find collisions in the hashes built on them.
- **The one assumption about time**: nobody could find discrete logarithms while notes could still
  be added to a pool, or while that pool's earlier circuit accepted spends. So every commitment in
  a closed tree was made by a party to whom the earlier protocol's arguments applied.
- **The hashes** $\mathsf{PRF^{expand}}$, the key derivations of ZIP 32, the key derivation of note
  encryption, BLAKE2s, $\mathsf{SHA256Compress}$, and the hash to the field of the
  [hash to the twist](output-rho.md) are modelled as random oracles, independent of each other
  where their inputs are separated.

### What closing a pool has to mean

The assumption about time is about when a note was made. So the tree that a ToIronwood statement
spends from has to hold only notes that were made while the assumption held. It is not enough for
a later note to have zero value.

To see why, suppose that a note could still be added to a pool after the adversary can find discrete
logarithms, provided that the earlier circuit shows its value to be zero. What the earlier circuit
constrains is its witness. For that to say anything about the note commitment on the chain, the
commitment has to bind the witness. That needs the commitment scheme to be binding, and the proof
system to be knowledge sound. Neither holds against a discrete-logarithm-breaking adversary in the
earlier protocol. It does not matter which of them fails, since the argument is the same either way:
the commitment does not bind the witness in which the value was zero.

A ToIronwood statement is designed so that both hold against such an adversary. It takes the note
by decrypting the ciphertext, requires $\mathsf{rcm}$ to be derived from the note's seed, and is
proved in a proof system that does not rely on discrete logarithms. But it applies that to the
commitment as it finds it. So the note that it accepts need not be the note that the earlier
circuit's witness held.

For example, the adversary can make two notes, $n$ and $n'$, with one commitment:

1. It chooses $n'$ with a value of its choice, and with $\mathsf{rcm}$ derived from the note's
   seed. It computes the commitment of $n'$, and puts an encryption of $n'$ in the ciphertext.
2. It shows the earlier circuit a note $n$ of value zero for that commitment. It can solve for an
   $\mathsf{rcm}$ that opens the commitment as $n$, since the earlier circuit did not enforce how
   $\mathsf{rcm}$ is derived. Or it can forge the proof, without any such $n$.

Later, a ToIronwood statement decrypts the ciphertext to $n'$, finds that $n'$ opens the
commitment and that its $\mathsf{rcm}$ is derived correctly, and accepts $n'$ at its value.

So what the earlier circuit established about a later note says nothing about the note that a
ToIronwood statement takes it to be. Closing a pool to note creation therefore has to mean that a
note made afterward cannot be spent at all, and not only that it has zero value. For the Sapling
pool, no outputs are allowed after closure. For the Orchard pool, an Action still appends a
commitment, and so anchors are restricted to trees from before closure.

### Witnessed keys and lone keys

Each statement ties a spend's authority to a secret that a key is derived from by hashing. That
secret is a spending key, or for the SaplingToIronwood statement it can be a parent's key. A key is
a *witnessed key* where its holder has such a secret for it, and so has a witness for the statement.
It is a *lone key* where the holder does not. Two examples of a lone key are an extended spending
key that was exported without its wallet's seed, and a key that a distributed key generation made.
As the statements stand, each serves witnessed keys. The SaplingToIronwood statement also serves a
lone key where its holder has $\mathsf{ask}$, in a statement that takes at most a
[limit](statement-sapling-recovery.md#the-pre-quantum-spend-limit) out of the pool. The other
statements serve witnessed keys only. The two terms apply to the keys of every pool.

## What has to hold

Three properties, each stated here informally.

- **Balance.** A spend takes out the value that was committed when the note was made, once. That
  needs a note's commitment to bind its value for the spender (*note binding*), the spender's keys
  to fix the nullifier (*key binding*), and a nullifier to be a function of the note.
- **Spend authority.** Only a holder of the spending key for a note's address can spend the note.
  The SaplingToIronwood statement has an exception by design: at or under its [pre-quantum spend
  limit](statement-sapling-recovery.md#the-pre-quantum-spend-limit), this is meant only against an
  adversary that cannot find discrete logarithms.
- **Spendability.** A valid note that a recipient holds can be spent by that recipient.

A note is called *valid* for a pool here if it passes the checks that a recipient makes on
decrypting it, in § 4.20.2 of the protocol specification [\[Zcash\]](#ref-zcash). An attack on
Spendability has to end with a valid note that cannot be spent. The notes it uses on the way need
not be valid.

### What this page does not establish about them

**None of the three is defined rigorously.** Each is a sentence, not a game with an adversary whose
powers are stated and a condition for its winning. The arguments below are sketches against
properties that are only sketched.

**Spendability is argued against two attacks only.** In *Faerie Gold*, a recipient is paid two
valid notes that have one nullifier. In a *roadblock*, the adversary spends a note of its own,
valid or not, that has the nullifier of a recipient's valid note in the same pool. Those are the
attacks that this page rules out. They are the known attacks on a nullifier, and they are not all
the ways in which a valid note could fail to be spendable. Among the others:

- someone else spends the note first, which is theft;
- the statement rejects a note that the recipient's wallet accepted, by a check that the wallet did
  not make, or by an exceptional case of a hash or of a curve operation;
- the note's leaf cannot be opened in the rehashed tree, or the bytes that the leaf holds are not
  the ones that the statement needs;
- the recipient's keys were not derived as the statement requires, which for a SaplingToIronwood
  statement above its limit is the derivation of $\mathsf{ask}$ by § 4.2.2 of the protocol
  specification or by ZIP 32;
- the pool's value has been taken by notes that were never paid for, so that a turnstile refuses
  the spend, which is a failure of Balance first.

**Spend authority does not follow from the other two as they are argued here.** Balance, as
argued, says that a note is spent for its committed value and once, and not by whom. Theft does
leave the owner's note unspendable, so a full Spendability property would cover it, but the
Spendability argument here is about nullifiers and does not. The pieces that an argument for spend
authority would use are under [each statement](#each-statement) as key binding: that the spending
keys are derived by hashing, so that neither a discrete logarithm nor a viewing key gives them. They
are not assembled into an argument for the property.

### What more is needed

1. A definition of each property as a game against a discrete-logarithm-breaking adversary: what it
   may do before a pool is closed and after, which keys of an honest party it holds, and what counts
   as its winning.
2. For Spendability, a definition that covers every way in which a valid note of an honest recipient
   could be refused, and not only a shared nullifier. That includes the completeness of each
   statement on the notes that a wallet accepts, which the [SaplingToIronwood statement's
   page](statement-sapling-recovery.md#notes-that-a-receiver-would-reject) discusses from the other
   side.
3. An argument for spend authority by itself, including against an adversary that holds an honest
   party's incoming or full viewing key. For a SaplingToIronwood statement at or under its limit,
   it is a bound on what the limit's policy lets such an adversary take.
4. A statement of which of the three implies which, so that the arguments do not lean on an
   implication that has not been shown.
5. Then the proofs, with bounds, and their lift to a quantum adversary.

## What ZIP 2005 has already

ZIP 2005 argues for its Recovery Statement, which the
[IronwoodJoinSplit](statement-ironwood-joinsplit.md) follows for an input.

- **Note binding.** $\mathsf{rcm}$ is a hash of $\mathsf{rseed}$ and of the whole note. An opening
  of a commitment to another note needs that hash's output to cancel a difference that the adversary
  does not control. See its [informal
  argument](https://zips.z.cash/zip-2005#informalsecurityargumentforbindingofnotecommitments).
- **Key binding.** The keys are derived from a secret by hashing, so an incoming viewing key has
  one opening that the adversary can produce. See the
  [key-binding theorem](https://zips.z.cash/zip-2005#thm-key-binding-rom).
- **Nullifiers.** A nullifier is $\mathsf{Extract}_{\mathbb{P}}([F]\,\mathcal{R})$ for a scalar $F$
  that is the output of $\mathsf{H^{rcm}}$ on the note tuple, plus terms that do not query it. So
  two distinct note tuples give independent, uniform scalars, and they collide with probability
  $2 / r_{\mathbb{P}}$. See the
  [Spendability theorem](https://zips.z.cash/zip-2005#thm-spendability-collide).
- **The quantum setting.** Both reductions inspect the adversary's classical output, without
  rewinding it or reprogramming an oracle, so they lift to the quantum random-oracle model. A
  collision bound of $q^2 / N$ becomes $O(q^3 / N)$ in the worst case.
  $\mathsf{Extract}_{\mathbb{P}}$ does not interfere, since it sends exactly two points to each
  x-coordinate. See the [lift](https://zips.z.cash/zip-2005#qromliftofthesecurityarguments).

That theorem is for notes whose spend enforces the derivations of $\mathsf{rcm}$ and $\text{ψ}$
from $\mathsf{rseed}$. The Action circuit does not enforce them. Two of the points below come from
that.

## Each statement

### SproutToIronwood

A Sprout note commitment is a SHA-256 hash of the whole note, a paying key is a hash of the
spending key, and a nullifier is a hash of the spending key and the note's $\text{ρ}$. None is in
a group. So note binding, key binding, and the nullifier's being a function of the note are the
JoinSplit statement's own properties, on the collision resistance of SHA-256 and of
$\mathsf{SHA256Compress}$, and nothing changes for this adversary.

Within the Sprout pool, the JoinSplit statement made each note's $\text{ρ}$ unique while the pool
took notes, which is what rules out Faerie Gold there.

### SaplingToIronwood

A Pedersen commitment does not bind a note for this adversary, so the statement takes the note from
the first 52 bytes of its ciphertext, which are in the leaf with the commitment and the ephemeral
key.

- **Note binding.** An incoming viewing key is $\mathsf{CRH^{ivk}}$ of $\mathsf{ak}$ and
  $\mathsf{nk}$, a BLAKE2s hash, so each incoming viewing key that the adversary can use is an
  oracle output. It gives one decryption key and so one plaintext, which
  fixes the diversifier, the value, and $\mathsf{rcm}$ or its seed. The diversified base is
  computed from the diversifier. So a candidate key leaves nothing free, and its one opening
  matches the commitment with probability about $1 / r_{\mathbb{J}}$. No binding property of the
  encryption is used: the commitment commits, and the ciphertext selects the opening.
- **What a sender could have planted.** A ciphertext that decrypts under a second key to a note of
  another value needed that note to open the same commitment, which needed a discrete logarithm
  when the note was made.
- **Key binding.** An input's address fixes its incoming viewing key, which fixes $\mathsf{ak}$ and
  $\mathsf{nk}$ by the collision resistance of $\mathsf{CRH^{ivk}}$. The statement derives only
  $\mathsf{ask}$, which spend authority needs: by the specification's derivation from a spending
  key, or by one ZIP 32 step from the parent's key. Both are by hashing.
- **The pre-quantum spend limit.** A statement that takes at most
  $\mathsf{saplingPreQuantumSpendLimit}$ out of the pool does not have to derive $\mathsf{ask}$, as
  its [page](statement-sapling-recovery.md#the-pre-quantum-spend-limit) describes. Balance is as
  before, since the two points above do not use the derivation: the address still fixes
  $\mathsf{ak}$ and $\mathsf{nk}$, and so the nullifier. Spend authority for such a statement is
  what the Sapling protocol gives. A discrete-logarithm-breaking adversary that holds a note's full
  viewing key can spend the note in such a statement. An incoming viewing key
  is not enough for that: it is a hash of $\mathsf{ak}$ and $\mathsf{nk}$, and does not give them.
  So what can be lost is bounded by what consensus lets through at or under the limit, and it is
  lost by theft. The pool's balance is not affected. The OrchardToIronwood statement does not have
  such a limit, because its key derivation checks are not only required for spend authentication.
  They are also required for Balance, since they fix the nullifier as well.
- **Notes that a receiver would reject.** The statement accepts some, and its
  [page](statement-sapling-recovery.md#notes-that-a-receiver-would-reject) argues that this
  breaks none of Balance, spend authority, and Spendability.
- **Nullifiers.** A Sapling nullifier is a BLAKE2s hash of the nullifier key and of a point made
  from the commitment and the note's position. The position is fixed by the leaf, and the
  commitment by the tree, so distinct leaves give distinct inputs.

### OrchardToIronwood

Orchard derives $\mathsf{rcm}$ from $\mathsf{rseed}$ and $\text{ρ}$ alone, so the hash's input is
not the whole note, and ZIP 2005's argument does not apply as it stands. The form with the
ciphertext restores it.

- **Note binding.** Decryption under a candidate key fixes $\mathsf{rseed}$, the value, and the
  diversifier. The diversified base is computed from the diversifier, and the transmission key
  from the base and the key. That leaves $\text{ρ}$, which an Orchard plaintext does not hold. So
  the note is a function of the key, the ciphertext, and $\text{ρ}$: each query to the hash that
  gives $\mathsf{rcm}$ has one opening, which matches the commitment with probability
  $1 / r_{\mathbb{P}}$.
- **Why the base is pinned.** With the base free, the adversary can vary Sinsemilla's part of the
  commitment inside one query. An opening is then a claw between the hash and that part, at about
  the square root of the group's order, and the argument would need an assumption about
  Sinsemilla's part.
- **Key binding.** As in ZIP 2005, with the keys derived from the spending key.
- **Nullifiers.** As in ZIP 2005's theorem, with $\text{ψ}$ derived from $\mathsf{rseed}$. The
  hash's input is $(\mathsf{rseed}, \text{ρ})$. Two notes that were made in the pool have distinct
  $\text{ρ}$, since each took it from a different Action's nullifier, so their queries differ. An
  opening that was never made as a note is a question of note binding, above.

By the derivations alone, without the ciphertext, the claw is what remains, which is why that form
is not the one taken.

## Across the statements: an output's ρ

Faerie Gold needs two valid Ironwood notes with the same $\text{ρ}$. An output's $\text{ρ}$ comes
from the nullifier of an input, and that input is the spender's own and need not be valid. So the
question is whether two spends, by any of the ways that make an Ironwood note, can give one
$\text{ρ}$.

| The two spends | Why their outputs' $\text{ρ}$ differ |
|---|---|
| two in the Ironwood pool, by an Action or the IronwoodJoinSplit | one nullifier set |
| two by ToIronwood statements | a collision in the [hash to the twist](output-rho.md), whose input has the pool; within a pool, one nullifier set |
| one in the Ironwood pool, one by a ToIronwood statement | a Pallas x-coordinate against one of its twist's |

The last row needs no assumption. A note in the Ironwood pool with an Orchard note's contents has
that note's nullifier, and the Ironwood Action circuit accepts it. If OrchardToIronwood took
$\text{ρ}$ to be the nullifier, the two spends would give one $\text{ρ}$. The
[page on ρ](output-rho.md#why-the-nullifier-itself-will-not-do) gives the steps.

## Roadblocks

A roadblock needs the adversary's note to have the nullifier of a recipient's valid note in the
same pool.

- **In the Ironwood pool**, both notes are spent by the IronwoodJoinSplit, which enforces the
  derivations, and ZIP 2005's theorem applies.
- **In the Orchard pool**, the adversary's note either was made as a note, and then has its own
  $\text{ρ}$ and a different query, or is another opening of a commitment in the tree, which is
  note binding. A note added while only transfers to the spender's own address are allowed comes
  from a holder of the spending key.
- **In the Sapling and Sprout pools**, a nullifier is a hash that takes the spender's key, so the
  adversary's note has a different input.

## What is not argued

- **The properties themselves**, and spend authority and most of Spendability, as
  [What more is needed](#what-more-is-needed) lists.
- **A proof.** Each step above is to be written as a reduction with a bound, in the form of ZIP
  2005's theorems, and lifted to a quantum adversary as ZIP 2005
  [lifts its own](https://zips.z.cash/zip-2005#qromliftofthesecurityarguments).
- **The lift for the hash to the twist.** ZIP 2005's lift uses that $\mathsf{Extract}_{\mathbb{P}}$
  is exactly two-to-one. The map after the hash to the field is not uniform: up to 24 values give
  one $\text{ρ}$, and some give fewer. So the lift is to be redone for it, not taken over.
- **Nullifiers that Action circuits revealed.** They were made with $\mathsf{rcm}$ and $\text{ψ}$
  free, while discrete logarithms were hard. A later spend that hits one of them is to be bounded
  by a term in their number.
- **The two checks on receipt.** § 4.20.2 and § 4.20.3 of the specification might not accept the
  same notes. Validity is taken by § 4.20.2 here.
- **SaplingToIronwood's key binding** for wallets whose keys were derived in neither of the
  statement's two ways, and its small-order points.
- **The independence of the oracles**, where two of them are one function with different first
  bytes or personalizations.
- **The exceptional cases** of Sinsemilla's incomplete additions, for notes that the Orchard
  circuit made.
- **Balance as a whole**, including the turnstiles between the pools.

## References

- <a id="ref-zip2005"></a>[ZIP-2005] Daira-Emma Hopwood, Jack Grigg. ZIP 2005: Ironwood Quantum
  Recoverability. <https://zips.z.cash/zip-2005>
- <a id="ref-zcash"></a>[Zcash] Daira-Emma Hopwood, Sean Bowe, Taylor Hornby, Nathan Wilcox. Zcash
  Protocol Specification. <https://zips.z.cash/protocol/protocol.pdf>
