# Tanuki

Tanuki is a paper variant of [Hinoki](../book/src/proof-systems/hinoki.md), taking some ideas from
[Kishu](../book/src/proof-systems/kishu.md), that we have priced. Hinoki's author has since built
his own version of it, from an earlier description, which is [reported below](#an-implementation).
"Tanuki" (named after the Japanese raccoon dog associated with legends of shape-changing) is a
codename, pending a decision of whether to merge these changes into Hinoki. It keeps Hinoki's
commitment and opening and changes the checking field.

Tanuki is priced here from parts that are measured or counted elsewhere, to see whether it is worth
building. Like Hinoki it is one proof with no accumulation. The masked estimates use Hinoki's
zero-knowledge masking. The end-to-end zero-knowledge analysis for that masking remains open.

Its comparison is mainly with Hinoki. Both are hash-based and rest on no lattice assumption, and
they make different trades. Hinoki proves Pallas arithmetic natively and keeps a relation over the
binary field for its hashes. Tanuki has one small checking field for everything, and pays to emulate
Pallas and to have its hashes as constraints. Kishu is a
different kind of candidate. Its opening is Akita's, which rests on lattice assumptions, and for one
who accepts those it reaches a higher security floor efficiently.

## What it is

- **Variables.** A variable is an integer of a declared width, as in the arithmetization that
  Kishu offers the writer of a circuit. Tanuki commits it as its bits, an interval of one committed
  string, as Hinoki's slots are. So no range check is proved, and nothing is split into tribits.
- **Constraints.** Kishu's: of degree two, over the quadratic extension of the 64-bit field. A
  Pallas value enters by limbs or by its residue, which are Kishu's
  [two routes](kishu-circuits.md#pasta-multiplication-by-two-routes) for a multiplication.
- **Hashes.** In the same arithmetization, as bits under constraints of degree two, where Hinoki
  has a relation over the binary field for them.
- **Circuits.** A Halo 2 circuit can be compiled to this arithmetization, as Hinoki compiles one to
  its own. A gate of higher degree is split into products of two, each with a slot for its
  result, and a product over Pallas is an integer relation with a quotient, checked by the
  fingerprint route, on which a circuit's products
  [share one quotient](kishu-circuits.md#the-fingerprint-route). A circuit written for the
  arithmetization needs fewer multiplications than one compiled so, and the estimates here are of
  circuits written for it.
- **Commitment and opening.** Hinoki's: the bits packed into the binary field under a hash-based
  code, and opened by BEEP. The exponent lift carries a claim over the extension, which is two
  coordinates of 64 bits, so it needs <!--fig:tanuki_digits-->2<!--/fig--> product trees for each
  column, as Hinoki's hybrid prover does. The earlier prover's Pallas element
  needed <!--fig:hinoki_shape_digits-->3<!--/fig-->.

## Its price

Every part of the price is taken from somewhere else.

- The witness's bits are Kishu's digits for the circuit, read as bits. Kishu holds a value of
  $k$ bits as $\lfloor k/3 \rfloor$ tribits and a bit for each bit left over, so the two designs
  count the same bits.
- Building the witness is at the rate that [the experiment below](#an-implementation) measures for
  it, <!--fig:tanuki_witness_ns-->3.2<!--/fig--> ns a bit. Synthesis, which is running the circuit,
  is not included in any family's time here.
- The product trees are at the time that Hinoki's
  [hybrid prover](hinoki-measurements.md#the-hybrid-prover) measures for its own, which are of two
  digits, for each column of the grid that the witness fills. That measurement is of a masked
  proof.
- The bit sum-check is at the rate that the hybrid prover measures for its own, which is over the
  same 64-bit field: <!--fig:tanuki_bit_sumcheck_ns-->7.0<!--/fig--> ns for each bit of the padded
  witness.
- The rest of the opening, BEEP, the commitment, and the grinding are at Hinoki's measured rates.
- A circuit with Pallas multiplications also commits the fingerprint route's [column
  sums](kishu-circuits.md#the-fingerprint-route) for its witness. Tanuki is one proof and its digits
  are bits, so a sum has up to <!--fig:column_terms_bits-->$2^{19}$<!--/fig--> terms and the sums
  are few: <!--fig:tanuki_route_bits-->5,500<!--/fig--> bits for the IronwoodJoinSplit, with the
  shared quotient. Its verifier computes a weight for each term of a sum,
  which <!--guard:column_sum_verifier_share:923ca3-->is <!--fig:tanuki_verify_sums_ms-->1.4<!--/fig--> ms
  for that circuit, a small part of its time.<!--/guard-->
- The constraints are Kishu's own count for the circuit, less its range checks' products, with
  each product term at the bit sum-check's rate for a bit, as [Kishu charges
  one](kishu-made-of.md#digits-and-constraints). A
  Tanuki variable is one variable where Kishu recomposes a value from its digits, so this is an
  upper estimate.

The circuits and the profile are taken as they are. The circuits are Kishu's, which were chosen
for Akita's costs, where a digit's size matters and not only the count of bits. The opening's
profile is the measured Hinoki circuit's. Neither has been chosen again for Tanuki, so its
estimates can probably be improved on.

The table gives the estimates for a proof on one thread, by part.

<table class="compact">
<thead><tr><th>Circuit</th><th>Pallas by</th><th>Witness bits</th><th>Building the witness</th><th>Trees</th><th>Bit sum-check</th><th>Rest of opening</th><th>Commit-<br>ment</th><th>Grinding</th><th>Constraints</th><th>Proof</th><th>Proof size</th></tr></thead>
<tbody><!--fig:tanuki_rows-->
<tr><td>The IronwoodJoinSplit</td><td>limbs</td><td style="text-align: right">10.7 million</td><td style="text-align: right">34 ms</td><td style="text-align: right">177 ms</td><td style="text-align: right">118 ms</td><td style="text-align: right">91 ms</td><td style="text-align: right">131 ms</td><td style="text-align: right">16 ms</td><td style="text-align: right">27 ms</td><td style="text-align: right">592 ms</td><td style="text-align: right">76 kbytes</td></tr>
<tr><td>The IronwoodJoinSplit</td><td>fingerprint</td><td style="text-align: right">3.95 million</td><td style="text-align: right">13 ms</td><td style="text-align: right">66 ms</td><td style="text-align: right">30 ms</td><td style="text-align: right">33 ms</td><td style="text-align: right">33 ms</td><td style="text-align: right">16 ms</td><td style="text-align: right">19 ms</td><td style="text-align: right">208 ms</td><td style="text-align: right">65 kbytes</td></tr>
<tr><td>A recovery transaction of one input</td><td>limbs</td><td style="text-align: right">4.51 million</td><td style="text-align: right">14 ms</td><td style="text-align: right">74 ms</td><td style="text-align: right">59 ms</td><td style="text-align: right">38 ms</td><td style="text-align: right">65 ms</td><td style="text-align: right">16 ms</td><td style="text-align: right">10 ms</td><td style="text-align: right">277 ms</td><td style="text-align: right">71 kbytes</td></tr>
<tr><td>A recovery transaction of one input</td><td>fingerprint</td><td style="text-align: right">1.58 million</td><td style="text-align: right">5 ms</td><td style="text-align: right">27 ms</td><td style="text-align: right">15 ms</td><td style="text-align: right">13 ms</td><td style="text-align: right">16 ms</td><td style="text-align: right">16 ms</td><td style="text-align: right">7 ms</td><td style="text-align: right">99 ms</td><td style="text-align: right">59 kbytes</td></tr>
<tr><td>A SproutToIronwood</td><td>limbs</td><td style="text-align: right">2.99 million</td><td style="text-align: right">9 ms</td><td style="text-align: right">50 ms</td><td style="text-align: right">30 ms</td><td style="text-align: right">25 ms</td><td style="text-align: right">33 ms</td><td style="text-align: right">16 ms</td><td style="text-align: right">12 ms</td><td style="text-align: right">174 ms</td><td style="text-align: right">65 kbytes</td></tr>
<tr><td>A SproutToIronwood</td><td>fingerprint</td><td style="text-align: right">1.47 million</td><td style="text-align: right">5 ms</td><td style="text-align: right">25 ms</td><td style="text-align: right">15 ms</td><td style="text-align: right">12 ms</td><td style="text-align: right">16 ms</td><td style="text-align: right">16 ms</td><td style="text-align: right">11 ms</td><td style="text-align: right">99 ms</td><td style="text-align: right">59 kbytes</td></tr>
<tr><td>A SaplingToIronwood</td><td>fingerprint</td><td style="text-align: right">6.03 million</td><td style="text-align: right">19 ms</td><td style="text-align: right">100 ms</td><td style="text-align: right">59 ms</td><td style="text-align: right">51 ms</td><td style="text-align: right">65 ms</td><td style="text-align: right">16 ms</td><td style="text-align: right">14 ms</td><td style="text-align: right">324 ms</td><td style="text-align: right">71 kbytes</td></tr>
<tr><td>An OrchardToIronwood</td><td>limbs</td><td style="text-align: right">14.6 million</td><td style="text-align: right">46 ms</td><td style="text-align: right">240 ms</td><td style="text-align: right">118 ms</td><td style="text-align: right">123 ms</td><td style="text-align: right">131 ms</td><td style="text-align: right">16 ms</td><td style="text-align: right">31 ms</td><td style="text-align: right">705 ms</td><td style="text-align: right">76 kbytes</td></tr>
<tr><td>An OrchardToIronwood</td><td>fingerprint</td><td style="text-align: right">4.88 million</td><td style="text-align: right">16 ms</td><td style="text-align: right">81 ms</td><td style="text-align: right">59 ms</td><td style="text-align: right">41 ms</td><td style="text-align: right">65 ms</td><td style="text-align: right">16 ms</td><td style="text-align: right">20 ms</td><td style="text-align: right">297 ms</td><td style="text-align: right">71 kbytes</td></tr>
<tr><td>A Bonsai verifier</td><td>none in it</td><td style="text-align: right">16.5 million</td><td style="text-align: right">52 ms</td><td style="text-align: right">271 ms</td><td style="text-align: right">118 ms</td><td style="text-align: right">140 ms</td><td style="text-align: right">131 ms</td><td style="text-align: right">16 ms</td><td style="text-align: right">113 ms</td><td style="text-align: right">841 ms</td><td style="text-align: right">76 kbytes</td></tr>
<tr><td>A Bonsai verifier with BLAKE3 for BLAKE2s</td><td>none in it</td><td style="text-align: right">14.4 million</td><td style="text-align: right">46 ms</td><td style="text-align: right">237 ms</td><td style="text-align: right">118 ms</td><td style="text-align: right">122 ms</td><td style="text-align: right">131 ms</td><td style="text-align: right">16 ms</td><td style="text-align: right">98 ms</td><td style="text-align: right">767 ms</td><td style="text-align: right">76 kbytes</td></tr>
<tr><td>A leanSPHINCS verifier with BLAKE3</td><td>none in it</td><td style="text-align: right">3.41 million</td><td style="text-align: right">11 ms</td><td style="text-align: right">57 ms</td><td style="text-align: right">30 ms</td><td style="text-align: right">29 ms</td><td style="text-align: right">33 ms</td><td style="text-align: right">16 ms</td><td style="text-align: right">23 ms</td><td style="text-align: right">198 ms</td><td style="text-align: right">65 kbytes</td></tr>
<tr><td>A leanSPHINCS verifier with BLAKE2s</td><td>none in it</td><td style="text-align: right">4.83 million</td><td style="text-align: right">15 ms</td><td style="text-align: right">80 ms</td><td style="text-align: right">59 ms</td><td style="text-align: right">41 ms</td><td style="text-align: right">65 ms</td><td style="text-align: right">16 ms</td><td style="text-align: right">33 ms</td><td style="text-align: right">309 ms</td><td style="text-align: right">71 kbytes</td></tr>
<tr><td>Zoodles with Merkle paths, by leanSPHINCS (BLAKE3)</td><td>none in it</td><td style="text-align: right">4.36 million</td><td style="text-align: right">14 ms</td><td style="text-align: right">72 ms</td><td style="text-align: right">59 ms</td><td style="text-align: right">37 ms</td><td style="text-align: right">65 ms</td><td style="text-align: right">16 ms</td><td style="text-align: right">30 ms</td><td style="text-align: right">293 ms</td><td style="text-align: right">71 kbytes</td></tr>
<tr><td>Zoodles with Merkle paths, by leanSPHINCS (BLAKE2s)</td><td>none in it</td><td style="text-align: right">5.77 million</td><td style="text-align: right">18 ms</td><td style="text-align: right">96 ms</td><td style="text-align: right">59 ms</td><td style="text-align: right">49 ms</td><td style="text-align: right">65 ms</td><td style="text-align: right">16 ms</td><td style="text-align: right">40 ms</td><td style="text-align: right">343 ms</td><td style="text-align: right">71 kbytes</td></tr><!--/fig--></tbody>
</table>

The <!--guard:tanuki_route:faa497-->limb route takes <!--fig:tanuki_limbs_bits_x-->2.7<!--/fig-->
times the bits of the fingerprint route for the IronwoodJoinSplit, and every cost but the grinding
follows the bits. So Tanuki's configurations take the fingerprint route.<!--/guard--> In Kishu the
two routes are closer, because Akita's cost follows a digit's size and not only the count.

For <!--guard:tanuki_parts:287583-->the IronwoodJoinSplit by the fingerprint route the product trees
are the largest part, at <!--fig:tanuki_trees_pct-->32<!--/fig-->%, even at two
digits.<!--/guard--> <!--guard:tanuki_sumchecks:647684-->The bit sum-check and the constraints
together are <!--fig:tanuki_sumchecks_pct-->23<!--/fig-->%.<!--/guard--> Both are at one rate, and
that rate is transplanted. The hybrid's bit sum-check is a weighted sum-check over the same field,
but its words have weights in geometric progression. A hash's single bits and a constraint's
products do not, so this part of the estimate may be generous.

That <!--guard:tanuki_against_others:d1c8a5-->estimate, <!--fig:tanuki_ijs_ms-->208<!--/fig--> ms,
is <!--fig:tanuki_under_hinoki_pct-->41<!--/fig-->% under
the <!--fig:hinoki_prove_s-->0.353<!--/fig--> s that Hinoki's earlier prover is measured at for the
same statement with no masking.<!--/guard--> That is the only measurement of Hinoki with none. Its
proof is <!--fig:tanuki_ijs_kb-->65 kbytes<!--/fig-->, and its assumptions are a hash function's, as
Hinoki's are.

Against <!--guard:tanuki_against_kishu:41866c-->Kishu, the estimate
is <!--fig:tanuki_over_kishu_pct-->22<!--/fig-->% above
the <!--fig:tanuki_kishu_ijs_ms-->170<!--/fig--> ms that the model gives one proof with no zero
knowledge.<!--/guard--> <!--guard:tanuki_against_kishu_recovery:bae790-->For a recovery transaction
of one input it is <!--fig:tanuki_recovery_ms-->99<!--/fig--> ms against
Kishu's <!--fig:tanuki_kishu_recovery_ms-->132<!--/fig--> ms.<!--/guard--> Kishu's opening has a
part that does not shrink with the circuit, and Tanuki's cost is nearly proportional to the witness,
so Tanuki does relatively better on a smaller circuit. Kishu has no bit sum-check: Akita opens its
digits directly.

## Against Hinoki, part by part

The table sets Tanuki's estimate for the IronwoodJoinSplit, with Hinoki's masking, against the
measured proof of Hinoki's [hybrid prover](hinoki-measurements.md#the-hybrid-prover), which is
masked.

<table class="compact">
<thead><tr><th>Part</th><th>Hinoki's hybrid, measured</th><th>Tanuki, estimated</th><th>Saving</th></tr></thead>
<tbody><!--fig:tanuki_against_hinoki_rows-->
<tr><td>Building the witness</td><td style="text-align: right">30 ms</td><td style="text-align: right">13 ms</td><td style="text-align: right">17 ms</td></tr>
<tr><td>The commitment</td><td style="text-align: right">41 ms</td><td style="text-align: right">42 ms</td><td style="text-align: right">0 ms</td></tr>
<tr><td>The reductions over Pallas, or the constraints</td><td style="text-align: right">20 ms</td><td style="text-align: right">19 ms</td><td style="text-align: right">1 ms</td></tr>
<tr><td>The bit sum-check</td><td style="text-align: right">30 ms</td><td style="text-align: right">30 ms</td><td style="text-align: right">0 ms</td></tr>
<tr><td>The product trees</td><td style="text-align: right">47 ms</td><td style="text-align: right">66 ms</td><td style="text-align: right">-18 ms</td></tr>
<tr><td>The binary relation's claim, and the ring switch</td><td style="text-align: right">61 ms</td><td style="text-align: right">0 ms</td><td style="text-align: right">61 ms</td></tr>
<tr><td>The rest of the opening, with its grinding</td><td style="text-align: right">44 ms</td><td style="text-align: right">59 ms</td><td style="text-align: right">-15 ms</td></tr>
<tr><td>A proof</td><td style="text-align: right">272 ms</td><td style="text-align: right">227 ms</td><td style="text-align: right">45 ms</td></tr><!--/fig--></tbody>
</table>

Each <!--guard:tanuki_against_hinoki_sums:b77eea-->column sums to its proof's time.<!--/guard-->
Tanuki's estimate is <!--fig:tanuki_saving_ms-->44<!--/fig--> ms under the
hybrid's, <!--fig:tanuki_saving_pct-->16<!--/fig-->% of it.
The <!--guard:tanuki_against_hinoki:2852e5-->largest saving is that there is no binary relation to
open.<!--/guard--> Building <!--guard:tanuki_against_hinoki_witness:4c8f5b-->the witness saves the
next most, since the hybrid's stage also evaluates and packs the binary relation's.<!--/guard-->
The <!--guard:tanuki_against_hinoki_bits:eafc88-->bit sum-check is level: Tanuki's is charged at the
hybrid's own rate.<!--/guard--> The <!--guard:tanuki_against_hinoki_trees:7ee2b4-->product trees go
the other way.<!--/guard--> The hybrid's cover its arithmetic columns alone, and Tanuki's cover the
whole witness, the hashes' bits among them.
The <!--guard:tanuki_against_hinoki_constraints:281caa-->constraints are level with the hybrid's
reductions over Pallas.<!--/guard-->

The hybrid has adopted most of what this page argued for: the small field for the bit sum-check,
and the hashes out of the lift. What is left of Tanuki's estimated lead is the one thing that the
hybrid kept, its binary relation, against what Tanuki pays to be rid of it, which is trees over the
hashes' bits. That lead rests on the rate of Tanuki's sum-checks, which [the experiment
below](#an-implementation) does not bear out.

The <!--guard:tanuki_more_bits:dc1e8c-->two witnesses are nearly the same size: Tanuki's
has <!--fig:tanuki_bits_over_hinoki_x-->1.1<!--/fig--> times the bits of the hybrid's, and pads to
the same length.<!--/guard--> Hinoki's curve arithmetic is native, a slot for each field element.
Tanuki's commits a result of 255 bits for each product, and one quotient for all of them.

Hinoki's [hybrid prover](hinoki-measurements.md#the-hybrid-prover) keeps the binary relation's bits
out of the lift, in columns of their own, and
measures <!--fig:hinoki_hybrid_separate_ms-->34<!--/fig--> ms for
that. <!--guard:tanuki_binary_lift:711037-->The earlier prover's stages had predicted a saving
between <!--fig:hinoki_binary_lift_min_ms-->32<!--/fig-->
and <!--fig:hinoki_binary_lift_max_ms-->65<!--/fig--> ms, the less if the bit sum-check and the rest
of the opening follow the padded length.<!--/guard--> Tanuki does not use the change: its hashes are
bits of the one witness and go through the lift.

## With zero knowledge

Tanuki's commitment and opening are Hinoki's, so its zero knowledge is taken to be Hinoki's compact
masking. Hinoki's circuit is measured at one profile with that masking and without, and the two
traces time the same parts. <!--guard:tanuki_zk_masking:25fa30-->The masking
adds <!--fig:hinoki_masking_commitment_pct-->28<!--/fig-->% to the
commitment, <!--fig:hinoki_masking_sumcheck_pct-->18<!--/fig-->% to the bit sum-check,
and <!--fig:hinoki_masking_beep_pct-->62<!--/fig-->% to BEEP's work less its grinding. The rest of a
proof, which a masked trace times as one stage, changes
by <!--fig:hinoki_masking_rest_pct-->2.0<!--/fig-->%.<!--/guard--> Tanuki's commitment and the rest
of its opening are scaled so. Its two sum-checks and its trees are not. Their rates are measured on
the hybrid's proof, which is masked, so the estimate with no zero knowledge already pays for
masking them. The proof and the verifier have what the masking adds to Hinoki's.

That <!--guard:tanuki_zk:812d86-->gives <!--fig:tanuki_zk_ijs_ms-->227<!--/fig--> ms for the
IronwoodJoinSplit, <!--fig:tanuki_zk_over_pct-->9<!--/fig-->% more than with
none.<!--/guard--> <!--guard:tanuki_zk_against_hinoki:92a2e0-->Hinoki's hybrid prover, which is
masked, is measured at <!--fig:tanuki_zk_hinoki_ms-->272<!--/fig--> ms for
it.<!--/guard--> <!--guard:tanuki_zk_against_kishu:d299ce-->The model gives one proof by Kishu with
zero knowledge <!--fig:tanuki_zk_kishu_ijs_ms-->320<!--/fig--> ms.<!--/guard--> Its proof
is <!--fig:tanuki_zk_ijs_kb-->71 kbytes<!--/fig--> and its
verifier <!--fig:tanuki_zk_ijs_verify_ms-->27<!--/fig--> ms. A recovery transaction of one input
is <!--fig:tanuki_zk_recovery_ms-->109<!--/fig--> ms. <!--guard:tanuki_zk_points:ef6da0-->Each of
Tanuki's configurations has one with zero knowledge beside it.<!--/guard-->

Three cautions go with these figures. The masking has no security analysis that this study has seen.
It is one implementation, measured before any tuning, so its cost is probably an upper estimate. And
a part of what is measured is over Pallas: Hinoki hides the products of its sum-check over Pallas
with committed multiplication triples. Tanuki would need the same kind of mask for its constraints,
with triples in the 64-bit field's extension, and that is not what was measured. It is a small
part. <!--guard:tanuki_zk_pallas_layers:5dbc26-->Hinoki's masking was also measured [layer by
layer](hinoki-measurements.md#the-masking-by-layer), and the two layers over Pallas
add <!--fig:hinoki_layers_pallas_ms-->6.5<!--/fig--> ms of
the <!--fig:hinoki_layers_total_ms-->102<!--/fig--> ms that full masking adds.<!--/guard--> Tanuki's
estimate has no separate figure for masking its own two sum-checks, since their rate is the masked
hybrid's. The rest of the masking is in the commitment and the opening, which Tanuki has as Hinoki
has them.

## Circuits of hashes alone

The table has the applications that are hashes alone, each from Kishu's count of its digits, which
for a hash are bits. <!--guard:tanuki_hash_apps:696ee7-->A Bonsai verifier is estimated
at <!--fig:tanuki_bonsai_ms-->841<!--/fig--> ms and a leanSPHINCS verifier with BLAKE3
at <!--fig:tanuki_leansphincs_blake3_ms-->198<!--/fig--> ms, where Hinoki's estimates
are <!--fig:tanuki_hinoki_bonsai_s-->2.21<!--/fig--> s
and <!--fig:tanuki_hinoki_leansphincs_blake3_s-->0.463<!--/fig--> s. For each of
the <!--fig:tanuki_hash_apps-->6<!--/fig--> such applications that both price, Tanuki's estimate is
between <!--fig:tanuki_hash_min_pct-->38<!--/fig-->%
and <!--fig:tanuki_hash_max_pct-->51<!--/fig-->% of Hinoki's.<!--/guard--> The two commit about the
same number of bits for these hashes. The difference is that each of Hinoki's bits pays for the
binary sum-check and its packing, and for the Pallas side as well, where Tanuki's pays for a
sum-check over a small field. <!--guard:tanuki_hash_sha3:590e49-->SHA-3 is the exception. It is all
bit logic and so suits a binary relation best: Tanuki's witness for a circuit hashed with it
is <!--fig:tanuki_sha3_bits_x-->2.7<!--/fig--> times Hinoki's, and pads beyond the lengths that are
priced, so Tanuki has no estimate there.<!--/guard--> As for Hinoki, a circuit is priced only where
its witness pads to a length from half the measured circuit's to four times it, and the longer ones
extrapolate the rates.

## Its verifier

Hinoki's verifier was timed by stage for the IronwoodJoinSplit, and
[most of it](hinoki-measurements.md#the-verifiers-stages) is work that Tanuki does not have: the
binary relation and the products over Pallas. What Tanuki keeps is the opening's verification,
which is taken from that measurement with the part that the lift's digits set at two digits of
three: <!--fig:tanuki_verify_opening_ms-->8.57<!--/fig--> ms. To that is added the evaluation of
the constraints at a point, as one pass over Kishu's coefficients for the circuit and a
multiplication for each product term, <!--fig:tanuki_verify_constraints_ms-->12<!--/fig--> ms
for the IronwoodJoinSplit. That is a verifier that evaluates the constraints itself, as Hinoki's
does, with no commitment to them.

So <!--guard:tanuki_verify:67cd72-->the estimate is <!--fig:tanuki_verify_ms-->21<!--/fig--> ms for
the IronwoodJoinSplit, under a third of Hinoki's
measured <!--fig:hinoki_verify_ms-->85.3<!--/fig--> ms, and the evaluation of the constraints is the
larger part of it.<!--/guard--> For a recovery transaction of one input it
is <!--fig:tanuki_verify_recovery_ms-->14<!--/fig--> ms.

With no proof-carrying data the frontier page takes a decider to be [the whole verification of the
one proof](pareto-template.html#no-pcd), so Kishu's then has the same evaluation of its constraints
added to its check of the opening. The model has no such count for BitZ, the 𝔽₂ family, or Akita's
own fields, whose deciders stay the check of an opening and are low by that much.

## An implementation

Tal Derei, Hinoki's author, built a version of this arithmetization and [reported
it](https://github.com/zcash/halo2/pull/1021#issuecomment-7598960535) on Hinoki's pull request. It
is his reading of a description that was sent to him before this page had its present primes and
column sums. A compiler of his own lowers the same Halo 2 circuit of the IronwoodJoinSplit, with
masking, to constraints over the small field. The products over Pallas share one quotient, and are
checked modulo three sampled primes. Its code is the branch `tanuki-experiment-recovery` of
zcash/halo2 at <!--fig:tanuki_experiment_halo2_rev-->a65706e<!--/fig-->, with its benchmark on the
branch `tanuki-experiment` of zcash/orchard
at <!--fig:tanuki_experiment_orchard_rev-->54bd775<!--/fig-->.

On one worker of an Apple M3 Pro he reported about 1.02 s as first compiled, 751 ms with the XORs
inlined and more advice eliminated, and 515 ms for his hybrid, which he kept.

### Measured here

The experiment was measured for this page as Hinoki is, on one thread of the study's machine, the
median of ten proofs, with synthesis left out ([how](../book/src/proof-systems/regenerating.md)).
The experiment has four variants, and the same build runs the hybrid.

<table class="compact">
<thead><tr><th>Prover</th><th>Proof</th><th>Verifier</th><th>Proof size</th><th>Prover's peak</th></tr></thead>
<tbody><!--fig:tanuki_experiment_rows-->
<tr><td>Hinoki's hybrid, from the same build</td><td style="text-align: right">320 ms</td><td style="text-align: right">85 ms</td><td style="text-align: right">69.6 kbytes</td><td style="text-align: right">57 Mbytes</td></tr>
<tr><td>the experiment, the hashes kept in Hinoki's binary relation</td><td style="text-align: right">442 ms</td><td style="text-align: right">94 ms</td><td style="text-align: right">76.6 kbytes</td><td style="text-align: right">66 Mbytes</td></tr>
<tr><td>the experiment, the hashes as words over the small field, each XOR committed</td><td style="text-align: right">678 ms</td><td style="text-align: right">128 ms</td><td style="text-align: right">78.8 kbytes</td><td style="text-align: right">223 Mbytes</td></tr>
<tr><td>the same, with the XORs inlined into the word additions</td><td style="text-align: right">592 ms</td><td style="text-align: right">121 ms</td><td style="text-align: right">76.7 kbytes</td><td style="text-align: right">199 Mbytes</td></tr>
<tr><td>the same, with the gates' advice substituted, up to degree five</td><td style="text-align: right">505 ms</td><td style="text-align: right">117 ms</td><td style="text-align: right">70.5 kbytes</td><td style="text-align: right">189 Mbytes</td></tr><!--/fig--></tbody>
</table>

The <!--guard:tanuki_experiment_control:93ad49-->hybrid in this build is of an earlier revision than
[its own table](hinoki-measurements.md#the-hybrid-prover), and
takes <!--fig:tanuki_experiment_control_over_pct-->18<!--/fig-->%
longer.<!--/guard--> <!--guard:tanuki_experiment_slower:34d2a0-->Every variant of the experiment is
slower than it.<!--/guard--> <!--guard:tanuki_experiment_binary_fastest:cbda56-->The fastest keeps
the hashes in Hinoki's binary relation,
at <!--fig:tanuki_experiment_binary_over_pct-->38<!--/fig-->%
more.<!--/guard--> <!--guard:tanuki_experiment_best:5c72cf-->Of the three with the hashes in the
small field, which are the ones like Tanuki, the last is the fastest,
at <!--fig:tanuki_experiment_best_over_pct-->58<!--/fig-->% more.<!--/guard-->

### Where its time goes

The table has the stages of the hybrid and of two variants, from traced proofs, beside this page's
estimate with Hinoki's masking. The experiment's proofs are masked, as the hybrid's are.

<table class="compact">
<thead><tr><th>Stage</th><th>Hinoki's hybrid</th><th>The experiment, hashes in the binary relation</th><th>The experiment, hashes in the small field, its fastest such variant</th><th>The estimate</th></tr></thead>
<tbody><!--fig:tanuki_experiment_stage_rows-->
<tr><td>Building the witness</td><td style="text-align: right">42 ms</td><td style="text-align: right">44 ms</td><td style="text-align: right">12 ms</td><td style="text-align: right">13 ms</td></tr>
<tr><td>The commitment</td><td style="text-align: right">41 ms</td><td style="text-align: right">83 ms</td><td style="text-align: right">43 ms</td><td style="text-align: right">42 ms</td></tr>
<tr><td>The reductions over Pallas, or the constraints</td><td style="text-align: right">18 ms</td><td style="text-align: right">45 ms</td><td style="text-align: right">146 ms</td><td style="text-align: right">19 ms</td></tr>
<tr><td>The bit sum-check</td><td style="text-align: right">43 ms</td><td style="text-align: right">54 ms</td><td style="text-align: right">174 ms</td><td style="text-align: right">30 ms</td></tr>
<tr><td>The opening</td><td style="text-align: right">184 ms</td><td style="text-align: right">220 ms</td><td style="text-align: right">135 ms</td><td style="text-align: right">125 ms</td></tr>
<tr><td>A proof</td><td style="text-align: right">331 ms</td><td style="text-align: right">445 ms</td><td style="text-align: right">509 ms</td><td style="text-align: right">227 ms</td></tr><!--/fig--></tbody>
</table>

A <!--guard:tanuki_experiment_stages_sum:3b5a48-->variant's stages sum to its proof.<!--/guard-->
The estimate's opening is its product trees, the rest of its opening, and its grinding.

The <!--guard:tanuki_experiment_opening_side:dbf879-->experiment's commitment and its opening agree
with the estimate's.<!--/guard--> <!--guard:tanuki_experiment_opening_faster:eca075-->Its opening is
faster than the hybrid's, since it has no binary relation to open.<!--/guard--> The estimate took
those parts from Hinoki's two provers, and the experiment is a third program, so that agreement is
evidence for them.

The two sum-checks are where the experiment and the estimate
part. <!--guard:tanuki_experiment_sumchecks:760d44-->Together they
take <!--fig:tanuki_experiment_sumchecks_ms-->320<!--/fig--> ms in the experiment, where the
estimate charges <!--fig:tanuki_estimate_sumchecks_ms-->48<!--/fig--> ms.<!--/guard--> Each has one
cause that the measurements isolate.

- **The bit sum-check.** <!--guard:tanuki_experiment_bits:74ecfe-->It
  takes <!--fig:tanuki_experiment_bits_ms-->174<!--/fig--> ms where the hashes are words over the
  small field, and <!--fig:tanuki_experiment_bits_binary_ms-->54<!--/fig--> ms where they are kept
  in the binary relation.<!--/guard--> The difference is the hashes' bits. Each is a variable of its
  own with a weight of its own, and the prover's routine is fast only for a word whose bits have
  weights in geometric progression.
- **The constraints.** <!--guard:tanuki_experiment_native:8d0f69-->Of
  their <!--fig:tanuki_experiment_constraints_ms-->146<!--/fig--> ms, <!--fig:tanuki_experiment_native_ms-->105<!--/fig--> ms
  is one sum-check for the hashes.<!--/guard--> It
  has <!--fig:tanuki_experiment_native_products-->902,144<!--/fig--> products of two bits,
  at <!--fig:tanuki_experiment_product_ns-->116<!--/fig--> ns each. The quotient over the integers
  is <!--fig:tanuki_experiment_quotient_ms-->14<!--/fig--> ms and the sum-checks modulo the
  primes <!--fig:tanuki_experiment_projections_ms-->25<!--/fig--> ms.

So the experiment bears out the estimate's commitment and opening, and does not bear out its
sum-checks. The estimate charges a bit of the bit sum-check, and a product term, at the hybrid's
rate for a word's bit. The experiment
measures <!--fig:experiment_product_over_term_x-->16<!--/fig--> times that for a product of two
bits. Its prover has no path made for such a product, or for a hash's single bit. Whether one can be
made, as Akita makes one for its range check, is the open question, and it is [Kishu's
too](kishu-made-of.md#digits-and-constraints).

The two also differ in the circuit:

- His is compiled from a Halo 2 circuit and keeps that circuit's products, of up to five factors
  after substitution. So his quotient
  is <!--fig:tanuki_experiment_quotient_bits-->2,428<!--/fig--> bits wide. The estimates assume a
  circuit written directly as constraints of degree two. Their counts are Kishu's, and a circuit
  written so may need fewer multiplications than a compiled one.
- Both share one quotient among the relations. He draws a weight of 128 bits for each relation and
  three primes of 64 bits, and his claims modulo them reach the bit sum-check through columns of
  limb products. The estimates have weights that are a tensor of challenges, four primes of 45 bits,
  and column sums that a native verifier lets be few. These parts are a small share of his time.
- His hashes are in the small field, as the estimates' are. His first variant commits each XOR's
  result with a check of its own. The others put an XOR's expression into the word addition that
  takes it, with no bit committed for it, which is how Kishu's count, and so the estimates, have an
  XOR.

A way to test the estimates further is to lower the circuit's gates to degree two by hand and
reoptimize them, after which a simpler compiler suffices.

## What is not priced

- **A lookup argument.** Kishu's constraints select a table's entry with a coefficient for every
  entry, so each selection pays for the whole table, in the prover and again in this verifier.
  Hinoki has a lookup argument, and Tanuki could have one.
- **Hashes in a binary relation.** Hinoki's hybrid carries the hashes in its relation over the
  binary field, with their bits in columns of their own, out of the lift. Of [the experiment's
  variants](#measured-here), <!--guard:tanuki_experiment_binary_fastest:cbda56-->the one that keeps
  the hashes there is the fastest.<!--/guard--> So as measured, the binary relation is the cheaper
  home for the hashes. Whether a sum-check made for single bits would change that is open.
- **Padding.** As for Hinoki, the measurements do not say whether a cost follows the bits in use
  or the length that they are padded to.
