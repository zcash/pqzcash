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

## What has to hold

- **Balance.** A spend takes out the value that was committed when the note was made, once. That
  needs a note's commitment to bind its value for the spender (*note binding*), the spender's keys
  to fix the nullifier (*key binding*), and a nullifier to be a function of the note.
- **Spendability.** A valid note that a recipient holds can be spent. Two attacks are to be ruled
  out. In *Faerie Gold*, a recipient is paid two valid notes that have one nullifier. In a
  *roadblock*, the adversary spends a note of its own, valid or not, that has the nullifier of a
  recipient's valid note in the same pool.

A note is called *valid* for a pool here if it passes the checks that a recipient makes on
decrypting it, in § 4.20.2 of the protocol specification [\[Zcash\]](#ref-zcash). An attack on
Spendability has to end with a valid note that cannot be spent. The notes it uses on the way need
not be valid.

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

A Pedersen commitment does not bind a note for this adversary, so the statement takes the note
from its ciphertext, which is in the leaf with the commitment.

- **Note binding.** The keys are derived by hashing, so each incoming viewing key that the
  adversary can use is an oracle output. It gives one decryption key and so one plaintext, which
  fixes the diversifier, the value, and $\mathsf{rcm}$ or its seed. The diversified base is
  computed from the diversifier. So a candidate key leaves nothing free, and its one opening
  matches the commitment with probability about $1 / r_{\mathbb{J}}$. No binding property of the
  encryption is used: the commitment commits, and the ciphertext selects the opening.
- **What a sender could have planted.** A ciphertext that decrypts under a second key to a note of
  another value needed that note to open the same commitment, which needed a discrete logarithm
  when the note was made.
- **Key binding.** One ZIP 32 step from the parent's key, by hashing.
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

By the derivations alone, without the ciphertext, the claw is what remains, which is why that
form is not preferred.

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
- **SaplingToIronwood's key binding** for wallets whose keys were not derived by ZIP 32, and its
  small-order points.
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
