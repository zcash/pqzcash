# ρ for outputs of the ToIronwood statements

The [IronwoodJoinSplit](statement-ironwood-joinsplit.md) takes an output's $\text{ρ}$ to be an
input's nullifier. That makes each output's $\text{ρ}$ unique, since a nullifier is revealed once,
and unique $\text{ρ}$ values are what prevents two valid notes from sharing a nullifier.

The [SproutToIronwood](statement-sprout-recovery.md),
[SaplingToIronwood](statement-sapling-recovery.md), and
[OrchardToIronwood](statement-orchard-recovery.md) statements spend notes of other pools, whose
nullifiers are in other nullifier sets. Their outputs take $\text{ρ}$ from the input's nullifier by
a hash to the x-coordinates of the quadratic twist of Pallas:

$$
\text{ρ}^{\mathsf{new}}_j = \mathsf{HashToTwist}_x(\mathsf{pool^{old}}, \mathsf{nf}^{\mathsf{old}}_j)
$$

This page is a first draft. It is not a specification, the model does not price it yet, and
nothing about it has been proved.

## The hash

The notation is the protocol specification's for the group hash into Pallas [\[Zcash\]](#ref-zcash).
$g_{\mathsf{iso}}(x) = x^3 + a_{\mathsf{iso}} \cdot x + b_{\mathsf{iso}}$ is the right-hand side of
iso-Pallas's equation, and $Z_{\mathsf{iso}} = -13$ is the nonsquare of the simplified SWU map.

1. Let $u = \mathsf{H^{twist}}(\mathsf{pool^{old}}, \mathsf{nf}^{\mathsf{old}})$, a hash to
   $\mathbb{F}_{q_{\mathbb{P}}}$. It is the hash to the field of the specification's group hash into
   Pallas, which $\mathsf{DiversifyHash^{Orchard}}$ uses:
   $\mathsf{hash\_to\_field}_{\mathsf{XMD:BLAKE2b}}$, of which $u$ is the first of the two elements.
   Its message is $\mathsf{poolid} \,||\, \mathsf{nf}^{\mathsf{old}}$, where $\mathsf{poolid}$ is
   the US-ASCII string $\texttt{“Sprout”}$, $\texttt{“Sapling”}$, or $\texttt{“Orchard”}$ padded to
   8 bytes with zero bytes, and the nullifier is 32 bytes, so a Sapling or Sprout nullifier is
   hashed whole. The three statements share one domain separator for this use of the hash,
   $\texttt{“z.cash:ZIP-XXXX-rho”}$, where $\texttt{XXXX}$ is to be filled in with the relevant ZIP
   number (four digits with leading zeros as necessary).
2. Compute the simplified SWU map's two candidates on iso-Pallas, as the specification's
   $\mathsf{map\_to\_curve\_simple\_swu}$ does: $x_1$, and
   $x_2 = Z_{\mathsf{iso}} \cdot u^2 \cdot x_1$.
3. Let $x$ be the candidate for which $g_{\mathsf{iso}}(x)$ is a nonsquare.
4. Let $\text{ρ}'$ be the x-coordinate that the isogeny $\mathsf{iso\_map}$ gives for $x$.
5. $\text{ρ}$ is $\text{ρ}'$, unless $u = 0$. Then $\text{ρ}$ is a constant,
   $\text{ρ}^{\mathsf{exc}}$, for the pool.

### Why the result is off the curve

The group hash takes the other candidate in step 3. Write $t = Z_{\mathsf{iso}} \cdot u^2$. The
map has a special branch for $t^2 + t = 0$, and outside it the two candidates satisfy

$$
g_{\mathsf{iso}}(x_2) = t^3 \cdot g_{\mathsf{iso}}(x_1)
$$

where $t^3 = Z_{\mathsf{iso}} \cdot (Z_{\mathsf{iso}} \cdot u^3)^2$ is a nonsquare. So if
$g_{\mathsf{iso}}(x_1)$ is not zero, exactly one candidate is on iso-Pallas, and the other is an
x-coordinate of its quadratic twist. The result is then a function of $u$, with no choice left to
the prover.

The isogeny has the form $(x, y) \mapsto (X(x),\, y \cdot Y(x))$, and its two maps are defined
except at one value of $x$, the x-coordinate $x_0$ of its kernel's points. Where they are defined,

$$
\text{ρ}'^3 + 5 = g_{\mathsf{iso}}(x) \cdot Y(x)^2
$$

which is a nonsquare if $Y(x)$ is not zero. That is: $\text{ρ}'$ is not the x-coordinate of any
Pallas point.

### The cases to exclude

That argument has five conditions. One of them fails, at one value of $u$, and it is the reason
for step 5. The other four hold for every $u$, by facts about Pallas's field and curves.

- **The special branch.** $t^2 + t = 0$ when $t = 0$ or $t = -1$. The first is $u = 0$. There
  $x_2 = 0$, and both candidates are on iso-Pallas, so the twist has no candidate: this is the
  exceptional case. The second would need $u^2 = 1/13$, and $13$ is a nonsquare in Pallas's base
  field.
- **$g_{\mathsf{iso}}(x_1) = 0$** would be a point of order 2 on iso-Pallas. Its order is Pallas's,
  which is odd.
- **$x = x_0$.** On the curve this cannot arise, since $g_{\mathsf{iso}}(x_0) = 5$ is a
  nonsquare. That is the very condition for an x-coordinate of the twist, where the kernel's
  points are rational. So the twist's candidate could be $x_0$, and the isogeny's maps are not
  defined there. For Pallas's constants no $u$ gives it.
- **$Y(x) = 0$** would give $\text{ρ}'^3 + 5 = 0$, a point of order 2 on Pallas, whose order is odd.
- **$\text{ρ}' = 0$.** A nullifier is $0$ when its point is the identity, and $0$ is not a Pallas
  x-coordinate, so $\text{ρ}$ must not be $0$ either. $X(x)$ is a cubic over a square, and for
  Pallas's constants the cubic has no root in the field.

Every one of these is proved in Lean, for every $u$ other than $0$. The theorem is in
[`PQZcash/ToIronwood/HashToTwist.lean`](https://github.com/zcash/pqzcash/blob/main/PQZcash/ToIronwood/HashToTwist.lean),
and the book's chapter [The Hash to the Twist](../book/src/formal-verification/hash-to-twist.md)
says what it rests on. The second and the fourth are that neither curve has a point with
y-coordinate $0$. The other three are facts about particular constants: that $13$ is a nonsquare,
that no $u$ gives $x_0$, and that the cubic has no root.

A script also checks the three numerically
([`scripts/hash-to-twist-check.py`](scripts/hash-to-twist-check.py)), with controls that its two
searches find what is known to be there. It is a second implementation's agreement with the
proofs, and the book's build runs it.

### The constant

$\text{ρ}^{\mathsf{exc}}$ is the result of steps 1 to 4 on the message $\mathsf{poolid}$ alone, the
8 bytes with no nullifier after them. No spend gives that message, since a spend's is 40 bytes, so
no nullifier has the constant as its ordinary result unless it collides with it. The three
constants are fixed in advance, and each has to be checked not to come from $u = 0$ itself.

Substituting a constant follows $\mathsf{DiversifyHash^{Orchard}}$, which avoids the identity in the
same way, in § 5.4.1.6 of the specification, with an empty message for its fallback. A message that
hashes to $u = 0$ can be found only as a preimage of the hash to the field, so the constant does not
help to find a collision. At most 25 values of $u$ lead to a pool's constant: $0$, and those that
give it as an ordinary result.

### Its kind, and its check in a circuit

In RFC 9380's terms [\[RFC-9380\]](#ref-rfc9380) this is a nonuniform *encoding*, of one field
element by one application of the map, and not what it calls a *random-oracle encoding*, which maps
two field elements and adds the points. The second is needed where the result must be
indistinguishable from a random point. Here the result only has to be hard to collide, which needs
the map to be few-to-one.

In a circuit, step 3 is checked by a witnessed $z$ with
$z^2 = Z_{\mathsf{iso}} \cdot g_{\mathsf{iso}}(x)$.

### How much of the twist it reaches

The map does not reach every x-coordinate of Pallas's twist. It reaches about a quarter of them, in
two steps.

**Step 3's candidate reaches about $3/8$ of the x-coordinates of iso-Pallas's twist.** That is the
proportion of iso-Pallas's own x-coordinates that the group hash's candidate reaches, and for the
same reason ([Group-Hash
Indifferentiability](https://zcash.github.io/ironwood/formal-verification/group-hash-indifferentiability.html)
derives it for the curve). Whether some $u$ gives an $x$ is decided by a quadratic equation in $t$,
whose coefficients depend on $x$ and not on whether $g_{\mathsf{iso}}(x)$ is a square. An $x$ that
is reached is the candidate for 4 values of $u$, or for 8.

**The isogeny then takes three x-coordinates to one.** On the curves it is a bijection on points,
because its kernel's points are not on iso-Pallas. They are on iso-Pallas's twist, as
[The cases to exclude](#the-cases-to-exclude) says of $x_0$. So on the twists the isogeny is
three-to-one on points, and its image is a subgroup of index 3 in the group of Pallas's twist.
Whatever $u$ is, $\text{ρ}'$ is the x-coordinate of a point of that subgroup.

Write $N$ for the number of x-coordinates of iso-Pallas's twist, which is also the number for
Pallas's twist. The isogeny sorts them into $N/3$ *fibres* of three, one fibre for each
x-coordinate in its image. Step 3 reaches about $3N/8$ of them, and the number of values of
$\text{ρ}'$ is the number of fibres that hold at least one of those.

- If they filled whole fibres, that would be $N/8$ fibres, the least it can be.
- If they were spread as thinly as possible, it would be every fibre, $N/3$, the most it can be.
- If each x-coordinate is reached independently, a fibre is hit with probability
  $1 - (5/8)^3 = 387/512$, which is about $0.756$. That gives about $0.252 \cdot N$ values, or
  $129/512$ of the x-coordinates of Pallas's twist.

The count on small curves agrees with the third: a little over a quarter.

**The values are not equally likely.** One $\text{ρ}$ has between 4 and 24 values of $u$. With the
proportions above, two random values of $u$ give the same $\text{ρ}$ with probability about
$10/q_{\mathbb{P}}$. So the map is as hard to collide as a uniform hash onto a tenth of the field,
which is about $2^{125.3}$ work. A hash to the field alone would need about $2^{127}$, and a
collision between two nullifiers of the Ironwood pool about $2^{126.5}$. For comparison, Sapling's
$\mathsf{CRH^{ivk}}$ has an output of 251 bits, which is about $2^{125.5}$.

These proportions come from a heuristic argument, that the conditions above are independent. A
script counts them exactly on small curves that have such an isogeny
([`scripts/hash-to-twist-coverage.py`](scripts/hash-to-twist-coverage.py)), and the book's build
runs it. They are not proved.

## What it gives

- **Against the Ironwood pool's nullifiers.** A nullifier of the Ironwood pool is the x-coordinate
  of a Pallas point, and $\text{ρ}$ here is not one. So no output of these statements has the
  $\text{ρ}$ of an output of the IronwoodJoinSplit or of an Ironwood Action. That needs no
  assumption.
- **Among these statements' outputs.** Two outputs with the same $\text{ρ}$ give a collision in the
  hash, whose input has the pool. The map after $\mathsf{H^{twist}}$ is not injective. It depends on
  $u$ only through $u^2$, so $u$ and $-u$ always give the same $\text{ρ}$: the sign that the group
  hash uses to choose a point or its negation is not used here. In all, at most 24 values of $u$
  give one $\text{ρ}$: the isogeny's x-coordinate has degree 3, each $x$ is a candidate for at most
  4 values of $Z_{\mathsf{iso}} \cdot u^2$, and each of those is at most 2 values of $u$. So the
  bound for a collision is at most 24 times the hash's own, and about 10 times it by the proportions
  under [How much of the twist it reaches](#how-much-of-the-twist-it-reaches). Finding discrete
  logarithms does not help to meet one of these values, since the twist is used only as a set of
  x-coordinates, and every input passes through $\mathsf{H^{twist}}$.
- **A field element.** $\text{ρ}$ is a canonical element of $\mathbb{F}_{q_{\mathbb{P}}}$, as the
  IronwoodJoinSplit requires of an input's $\text{ρ}$ when the note is spent later.
- **The whole nullifier.** A Sapling or Sprout nullifier is 256 bits, which is more than a field
  element holds. The hash takes all of it, so two different nullifiers are two different inputs.
  Cutting a nullifier down to fit a field element would instead need BLAKE2s, or
  $\mathsf{SHA256Compress}$, to stay collision-resistant when its output is truncated, which would
  be a further assumption.

## Why the nullifier itself will not do

ZIP 2005 argues that two notes with distinct note tuples do not share a nullifier, for notes
spent by a statement that enforces the derivations of $\mathsf{rcm}$ and $\text{ψ}$
[\[ZIP-2005\]](#ref-zip2005). The Action circuit does not enforce them, and that allows the
following, with no discrete logarithm found:

1. Before the Action circuit is turned off, make an Orchard note and a note in the Ironwood pool
   with the same contents. The second has Orchard's derivations, which the Ironwood Action circuit
   accepts. The two have the same nullifier.
2. Spend the second in an Ironwood Action. Its output has that nullifier as its $\text{ρ}$.
3. Later, spend the first by OrchardToIronwood. If that statement took $\text{ρ}$ to be the
   nullifier, its output would have the same $\text{ρ}$.
4. Make the two outputs the same otherwise, and pay both to one recipient. They are two valid
   notes with one nullifier, so only one can be spent.

Between an input of the IronwoodJoinSplit and one of OrchardToIronwood there is no such case: the
two statements derive $\mathsf{rcm}$ with different first bytes, so the same contents do not give
the same nullifier.

## Alternatives considered

- **A range for each pool** in the encoding of a field element. The pools' nullifiers do not fit:
  the Ironwood and Orchard pools' are each about half the field, and Sapling's and Sprout's
  truncated ones are a quarter and a half of it more. Ranges above the field's modulus are not
  canonical encodings.
- **A map from the curve's x-coordinates to the twist's.** Pallas has more points than its twist,
  so no such map is injective, and no rational map takes the curve to its twist at all, since the
  two have different orders.
- **An offset, or a negation**, of an Orchard nullifier. Either rules out the case above, where
  the two inputs are the same. For two different inputs it needs a new assumption: that nobody can
  open two points whose x-coordinates are so related.
- **A hash to the field**, with the pool in its input. An output's $\text{ρ}$ equal to an Ironwood
  Action's nullifier then needs an opening of a point that the hash chose, which reduces to finding
  a discrete logarithm before the Action circuit was turned off.
- **The same with a beacon** in the hash's input, the hash of the last block before activation.
  It needs only the hash, but it holds only if no Ironwood Action is accepted once the beacon is
  known, and it puts a value from the chain in the statement.
- **The random-oracle encoding** to the twist, in place of the encoding. Its x-coordinate is exactly
  two-to-one, as $\mathsf{Extract}_{\mathbb{P}}$ is, so ZIP 2005's lift to the quantum setting could
  be taken over. But that would treat the whole construction as a random oracle against a quantum
  adversary, and we know of no result that it is one. It also needs a second map, y-coordinates, and
  an addition on the twist. The encoding's lift is for a relation in which each value has at most 24
  partners.

- **The rest of the twist**, by a value of three from the hash that chooses which coset of the
  isogeny's image to land in. The cosets are the image translated by the twist's points of order 3,
  which have x-coordinate $0$. That would triple the values of $\text{ρ}$, and add about $0.8$ bits
  to the work for a collision. But a translation needs the point's y-coordinate, and the two signs
  give different cosets. So a circuit would have to pin the sign of a square root, by a canonical
  decomposition into bits, where the map as defined never takes a y-coordinate at all.

The hash to the twist rests on less than each of these, for the cost of the simplified SWU map's
candidates and the isogeny's x-coordinate.

## What is not settled

- **The three constants**, which are fixed only when the ZIP's number is. The proof takes as a
  hypothesis that the hash to the field of each pool's identifier is not $0$.
- **The proportions of the twist that the map reaches**, and the collision bound that follows
  from them, which are heuristic and counted on small curves only.
- **The gadget.** The simplified SWU map's candidates and the isogeny are also what
  $\mathsf{DiversifyHash^{Orchard}}$ needs in a circuit, with the other candidate taken. One gadget
  is to serve both.
- **The argument**, which is [sketched](toironwood-security.md) and not proved.

## References

- <a id="ref-zcash"></a>[Zcash] Daira-Emma Hopwood, Sean Bowe, Taylor Hornby, Nathan Wilcox. Zcash
  Protocol Specification. <https://zips.z.cash/protocol/protocol.pdf>
- <a id="ref-rfc9380"></a>[RFC-9380] Armando Faz-Hernández, Sam Scott, Nick Sullivan, Riad S. Wahby,
  Christopher A. Wood. RFC 9380: Hashing to Elliptic
  Curves. <https://www.rfc-editor.org/rfc/rfc9380>
- <a id="ref-zip2005"></a>[ZIP-2005] Daira-Emma Hopwood, Jack Grigg. ZIP 2005: Ironwood Quantum
  Recoverability. <https://zips.z.cash/zip-2005>
