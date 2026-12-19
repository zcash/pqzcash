# The Hash to the Twist

The ToIronwood statements take an output's $\text{ρ}$ from the nullifier of the note that is spent,
by a hash to the x-coordinates of Pallas's quadratic twist, which [its
page](../interim-pq-protocol/shielded/output-rho.md) defines. The theorem
`extractP_ne_hashToTwistX`, in
[`PQZcash/ToIronwood/HashToTwist.lean`](https://github.com/zcash/pqzcash/blob/main/PQZcash/ToIronwood/HashToTwist.lean),
proves the page's first claim: $\text{ρ}$ is not a nullifier of the Ironwood pool.

**The claim has two parts.** A nullifier of the Ironwood pool is the x-coordinate of a Pallas
point, or $0$ for the identity. So $\text{ρ}$ must not be the x-coordinate of any Pallas point, and
must not be $0$. The second part is not implied by the first: $0$ is an x-coordinate of Pallas's
twist.

**It holds for every hash to the field.** The hash is a parameter of the definition, and the
theorem assumes nothing of it. The claim is a fact about the map on field elements that follows
the hash, which is `Pallas.mapToTwistX` in [CompElliptic](https://github.com/daira/CompElliptic).

**It has one hypothesis.** The definition substitutes a constant when the hash to the field gives
$0$, and the constant is the map's value at the hash of the pool's identifier alone. The theorem
assumes that this hash is not $0$. That can be checked only when the ZIP's number fixes the hash's
domain separator.

**Two values had to be excluded for Pallas's constants,** and both are x-coordinates of a twist,
so neither follows from a curve's order.

- The isogeny from iso-Pallas is not defined at the x-coordinate of its kernel's points, which are
  rational on iso-Pallas's twist. Whether a candidate of the simplified SWU map can equal a given
  $x$ is a quadratic equation in $Z \cdot u^2$ for each of its two branches. The two quadratics
  have each other's coefficients in reverse order, so they share a discriminant, and at the
  kernel's x-coordinate it is a nonsquare.
- The result is $0$ where the cubic in the isogeny's x-coordinate has a root. It has none, by
  Cardano's method run backwards: a root would make the resolvent's root a cube, and it is not one.

**One fact is checked by compiled code** and not by Lean's kernel: the order of the root of unity
that square roots in Pallas's base field use. It enters through the definition of the simplified SWU
map's parameters. One step of the proof rests on it too, in CompElliptic: that the map's test for a
square accepts every square. The proof that the map's other candidate is off the curve uses that
step.
[`PQZcash/TrustBoundary.lean`](https://github.com/zcash/pqzcash/blob/main/PQZcash/TrustBoundary.lean)
states it, and the build fails if the theorem comes to rest on more.

The theorem is for the definition and the pools' identifiers as the page gives them, and for the
curves and the isogeny of § 5.4.9.8 of the protocol specification. It says nothing of the page's
second claim, about collisions.
