// Compile with typst compile simulator.typ simulator.pdf
#set document(title: "A simulator for Hinoki", description: "A proof plan for honest-verifier zero knowledge in Lean")
#let ink = rgb("#152e44")
#let deep = rgb("#00695f")
#let muted = rgb("#445e73")
#let fine = rgb("#c9d8df")
#let paper = rgb("#edf4f7")
#let green = rgb("#e6f5ef")
#let ochre = rgb("#8b4514")
#let sand = rgb("#fff1dd")
#let sans = ("Inter", "New Computer Modern Sans")
#let mono = ("JetBrains Mono", "DejaVu Sans Mono")
#let label(body, color: deep) = text(font: sans, size: 8.2pt, weight: "bold", tracking: 0.7pt, fill: color, upper(body))
#set page(paper: "a4", margin: (left: 22mm, right: 22mm, top: 23mm, bottom: 21mm),
  header: [#label[Hinoki  /  formal verification] #h(1fr) #label(color: muted)[PQZcash   +   Lean 4]
    #v(3pt)#line(length: 100%, stroke: 0.6pt + fine)],
  footer: context [#line(length: 100%, stroke: 0.6pt + fine)
    #v(2pt)#text(font: sans, size: 8.5pt, fill: muted)[A simulator for Hinoki   /   Research proposal]#h(1fr)#label[#counter(page).display("1")  /  #counter(page).final().first()]]
)
#set text(font: "Libertinus Serif", size: 11.6pt, fill: ink, lang: "en")
#set par(leading: 0.62em, spacing: 0.83em)
#show heading: set text(font: sans, fill: ink, weight: "bold")
#show heading.where(level: 1): set text(size: 22pt, tracking: -0.45pt)
#show heading.where(level: 2): set text(size: 13pt)
#show heading.where(level: 2): set block(above: 1.3em, below: 0.65em)
#show raw: set text(font: mono, size: 8.8pt)
#show raw.where(block: true): it => block(width: 100%, fill: paper, inset: 11pt, radius: 3pt, it)
#show link: set text(fill: deep)
#set math.equation(numbering: none)
#set list(spacing: 0.6em)
#set enum(spacing: 0.65em)
#let title(section, name) = {
  pagebreak()
  label(section)
  v(-3pt)
  heading(level: 1, name)
}
#let note(tag, body, caution: false) = block(width: 100%, breakable: false,
  fill: if caution { sand } else { green }, inset: (x: 12pt, y: 10pt), radius: 3pt,
  stroke: (left: 2pt + if caution { ochre } else { deep }), [
  #label(tag, color: if caution { ochre } else { deep })#v(4pt)
  #body])
#let tab(cols, ..cells) = {
  set text(size: 10.7pt)
  set par(leading: 0.48em)
  table(columns: cols, inset: (x: 7pt, y: 7pt), stroke: none,
    fill: (_, y) => if y == 0 { ink } else if calc.odd(y) { paper },
    ..cells.pos().enumerate().map(((i, c)) => if i < cols.len() {
      text(font: sans, size: 9pt, weight: "bold", fill: white, c)
    } else {c}))
}
#let source(body) = block(width: 100%, above: 12pt, [
  #set text(font: sans, size: 8.6pt, fill: muted)
  #set par(leading: 0.52em)
  #label[Read alongside] #h(3pt) #body])
#let refurl(id, name) = link("https://opencryptology.org/" + id, name)
#let vc = "https://github.com/Verified-zkEVM/VCVio/blob/cbd4144b51d92da00dd50f05e068b2348fa6e529/"
#let step(n, name, body) = block(fill: paper, radius: 3pt, inset: 9pt, width: 100%, [
  #label(n) #h(3pt) #text(font: sans, size: 10pt, weight: "bold", name)
  #v(3pt)#text(size: 10.6pt, body)])
#label[Earlier proof design   /   Recovery, compact fp64]
#v(5pt)
#text(font: sans, size: 32pt, weight: "bold", tracking: -0.9pt)[A simulator for Hinoki]
#v(6pt)
#text(size: 15.5pt, fill: muted)[How could a verifier see the same proof without anyone giving the simulator the witness?]

Imagine that you have the public inputs and a recording of a proof. You can replay every check. Could you have made an equally convincing recording yourself, down to the correlations between the very first evaluations and the last opened rows? That is the experiment we will build in Lean.

#note[Reading this example][This tutorial starts with an earlier Recovery layout. For the current five profiles, see the #link("https://github.com/zcash/pqzcash/blob/fv-hinoki-zk/PQZcash/Hinoki/ZK/PLAN.md")[Lean proof guide]. It separates the model theorems from the assumptions needed to apply them to Rust.]

== The whole argument in three moves
#grid(columns: (1fr, 1fr, 1fr), gutter: 7pt,
  step[01][Mask][Draw the visible messages. Keep a proof that the hidden values fit one packed claim.],
  step[02][Match][Choose a dummy vector that fits that claim. Correct its pads to match the earlier evaluations.],
  step[03][Compare][Show that the remaining random pads give the same distribution of all later disclosures.])
#v(4pt)
The surprise comes in the second move. The last coefficient in Hinoki’s packed query is one. That gives us a public solution to one equation even though we cannot synthesize a valid private circuit assignment. The third move must justify using this solution.

Hinoki uses BitZ to commit to a table of bits. The verifier turns circuit checks into one question about a weighted sum of packed words. BEEP authenticates the answer by folding the table and revealing selected columns. A *pin* is an evaluation sent early and checked as part of that opening.

== A route through the tutorial
#tab((23%, 1fr), [Pages], [Question],
  [2–3], [What is the verifier allowed to see? Try a complete simulator in a field of five elements.],
  [4–6], [Why do masked rounds, multiplication triples and trace packing admit local simulators?],
  [7–9], [How can a late choice agree with an early commitment? What theorem about the compact mask is missing?],
  [10–13], [When can we retry? How do we put back hashing and state the Lean theorems?])
#source[Start with `common/crates/hinoki/docs/protocol.md` sections 3–7, 10 and `piop.md`. All Rust paths below are relative to that crate’s `src/`. The book’s overview is at `book/src/proof-systems/hinoki.md`.]

#title[01   /   The experiment][What does the verifier learn?]
Let $x$ contain the public key for the compiled relation, its layout and opening policy, and the public instance. A witness $w$ contains the private values and binary trace required by that relation. Write $R(x,w)$ for satisfaction, including the bit bindings and bounds. We will first study one proof of one fixed statement.

== Give the two worlds the same interface
#tab((24%, 1fr, 1fr), [Experiment], [Real], [Simulated],
  [Inputs], [$x,w$ with $R(x,w)$], [$x$ alone],
  [Randomness], [Honest verifier coins and private prover coins], [Honest verifier coins and private simulator coins],
  [What we retain], [Public messages, challenges, requested positions and answers, termination and verdict], [The very same type of view, in the same order])
A probability mass function (PMF) assigns each possible view its probability. Perfect honest-verifier zero knowledge (HVZK) means finding one efficient algorithm $S$ such that
$ forall x,w, quad R(x,w) ==> "Law"("Real"(x,w)) = "Law"(S(x)). $
The simulator is fixed *before* quantifying over witnesses. It cannot pick a witness by search or receive a secret-dependent endpoint. Equality implies that any observer’s chance of saying “real” is identical. In the statistical version, the difference for every event is at most $epsilon$. Equivalently on a finite view space,
$ "TV"(P,Q) = 1/2 sum_v abs(P(v)-Q(v)) <= epsilon. $

== Start with a deliberately smaller experiment
Replace commitment by an ideal opaque handle with no readable content. Feed in two independent uniform binding values, called *pins*. The verifier runs the reductions, derives a packed query $ell$ and target $t$, and receives the truth value of $ell(D)=t$ for the committed logical vector $D$. The simulated service reports success on the valid branch. A real-side correctness lemma must justify that reply. Public aborts stop both executions.

#note[What this buys us][In this ideal game no raw table query exists. The first theorem covers the reduction transcript and the final public claim. The next game adds actual BEEP fields and column answers. Neither theorem gives a malicious verifier permission to choose arbitrary polynomial queries. An oracle proof needs an explicit query policy.]
// The verifier's public coins include even samples that it discards.
#source[For the simulator quantifiers see #link(vc + "VCVio/CryptoFoundations/SigmaProtocol.lean")[VCVio’s HVZK and PerfectHVZK]. Hinoki has many rounds, so we borrow the definition’s shape.]

#title[02   /   A complete miniature][A pin you have to remember]
Work modulo five. The secret is a pair $(u,v)$ and the public claim is $2u+v=t$. Draw independent uniform pads $p,z$. The prover sends an early pin $h=u+p$, then $y=v-2p+z$ and finally $z$. Every coordinate looks random. Can a simulator just draw three independent field elements?

== Eliminate the secret, keeping the dependence
Substitute $p=h-u$ into the second message.
$ y = v-2(h-u)+z = t - 2h + z. $
There are only 25 possible triples for a fixed $t$. Independent sampling would produce 125 and pass the displayed equation only one time in five. Instead draw $h,z$ uniformly and *compute* $y$. For each fixed secret, $(p,z) mapsto (u+p,z)$ is a bijection, with inverse $(h,z) mapsto (h-u,z)$. Thus every allowed triple occurs with probability $1/25$ in both worlds.

#note[Try it with numbers][Take $(u,v)=(1,2)$, hence $t=4$. Suppose the pin was $3$ and the final pad is $1$. The real pad is $2$, so $y=2-4+1=4$ modulo five. The simulator gets $4-6+1=4$ as well. Both recordings read $(3,4,1)$.]

== The same simulator, phrased as an opening
Pretend the data are $(0,t)$. They satisfy the public equation. To keep the announced pin $h$, use $p'=h$ and draw $z$ freshly. Running the honest formulas on this dummy pair gives exactly $t-2h+z$. This second description scales better. It lets us reuse an honest opening algorithm without deriving a new sampling formula for every row.

#tab((31%, 1fr), [Miniature], [Hinoki counterpart],
  [The pin $h$], [Two interleaved evaluations before the circuit challenges],
  [The equation $2u+v=t$], [One packed inner product, derived much later],
  [The unused pad $z$], [All pad variations that leave the pins fixed],
  [The identity for $y$], [Linear relations among all disclosed BEEP fields])
== A useful check on the proof
Fix the announced pin $h=3$. One of the original random choices, $p$, is now determined for each secret. Only $z$ remains uniform. There are exactly five allowed continuations. For $t=4$ they are
#tab((25%,15%,15%,15%,15%,15%), [Last pad $z$], [0],[1],[2],[3],[4],
  [Earlier reply $y$], [3],[4],[0],[1],[2])
The example gives $t$ to the simulator. In Hinoki we must earn it. The next three pages construct $t$ by running the verifier on simulated messages.


#title[03   /   Masked reductions][What changes in a masked round?]
A sumcheck replaces a sum over many Boolean inputs by a sequence of claims at random field points. Take one quadratic round over a field $K$. A running claim $c$ equals $g(0)+g(1)$, where $g(X)=a+b X+d X^2$. Therefore $b=c-2a-d$. The prover need only send the constant and quadratic coefficients. At the verifier’s challenge $r$, the new claim is
$ T_r(c,a,d)= r c + (1-2r)a + r(r-1)d. $

== Separate the public computation from the private one
The real prover sends $A=a+u$ and $D'=d+v$ with independent uniform masks. The verifier has a public claim $C$, possibly already masked. Write $Delta=C-c$. Subtraction shows exactly what the opening will need to account for.
$ T_r(C,A,D')-T_r(c,a,d) = r Delta + (1-2r)u + r(r-1)v. $
The simulator draws $A,D'$ uniformly, obtains the honest challenge and updates the public claim. It never needs $Delta$. The *proof* carries the equation above, which relates the public replay to the actual private state.

#note[Exercise   /   read the code backwards][For two rounds, how much does the first constant mask contribute at the end? It enters with $1-2r_1$ and is then multiplied by $r_2$. This explains the suffix product in `fp64_bit_sumcheck.rs`. In characteristic two the factor $1-2r$ becomes one. The quadratic weight becomes $r^2+r$.]

== Why precommitting can still work
In the ideal game, fix all previously exposed information and every hidden value already used to compute $a,d$. If the next pair of masks remains independent and uniform, translation is a permutation. One can sample the announced pair first and, in the proof only, recover $u=A-a$ and $v=D'-d$. This is a change of variables in a joint distribution.

Use a cursor into a typed random tape. Prove that clear coefficients read only the consumed part, and that each fresh pair occupies disjoint slots. Later checks may read used masks again. The invariant is a relation between two states with the *same visible prefix*, plus the law of the still unused tape. Page 7 will justify treating the first two pins as independent while doing this.

== The exact first lemma
Let $F(A,D')$ be the distribution of a public continuation, including its coins. At every output $o$, reindex the finite sum by $(u,v) mapsto (a+u,d+v)$.
$ frac(1,abs(K)^2) sum_(u,v) F(a+u,d+v)(o) = frac(1,abs(K)^2) sum_(A,D') F(A,D')(o). $
This proves equality after any public replay. If the next step reads a secret pad as well, the lemma alone no longer applies. Use the state invariant above.

#source[`proof/reductions/sumcheck.rs`, `eval_round` and `bit_sumcheck.rs`, `prove`. See also `pcs/ring_switch/mod.rs`, `sumcheck_mask_weights`. Higher-degree Pallas gates require their own replay, with the same translation lemma.]

#title[04   /   Correlated masks][When a message uses a pad twice]
A multiplication check illustrates how to keep a correlation without giving the simulator a secret. Let $l,r$ be the clear operands after evaluating the earlier affine expressions. The prover has committed to $(a,b,a b)$ and an independent $(a',b',a'b')$. Only the four factors are uniform.

== Recover the original tape from the recording
The prover sends $X=l+a$ and $Y=r+b$. After the verifier supplies $tau != 0$, it sends $d=a-tau a'$ and $e=b-b'$. For fixed operands the inverse is
$ a=X-l, quad b=Y-r, quad a'=(a-d)/tau, quad b'=b-e. $
Draw $X,Y$ uniformly, run the actual challenge step, then draw $d,e$ uniformly. This works even when the challenge law depends on $X,Y$ because the two alternate factors remain fresh until then. For zero, copy the failure and the prefix at that point. The inverse is never run by the simulator.

A sacrifice uses a second triple to check the first. The verifier can represent the product as $X Y - Y a - X b + a b$. The sacrifice check reduces to $d e - a b + tau a' b' + tau e a' + d b'=0$. These identities explain why the remaining checks are affine in the *stored words*. In the binary field subtraction equals addition.

#note[Two branches in the implementation][Below four Pallas products, apply the inverse once per product. With four or more, first mask all operands, run the product sumcheck with fresh coefficient pairs, then apply the inverse to its terminal product. The terminal operands depend on the earlier triples. Freeze them before consuming the terminal pads.]

== Crossing fields without conflating their additions
A bridge sum $s$ below $2^b$ is sent as $m=s xor p$ using a uniform $b$-bit pad. XOR by $s$ is its own inverse. To check that same sum later in an odd field, use the integer identity for each bit $s_j=m_j+(1-2m_j)p_j$. For $m_j=1$ it reads $s_j=1-p_j$. Thus both the Pallas and fp64 checks can refer to the *same* $p_j$. Neither gets another random draw.

The simulator draws 25 width-limited strings, then runs the fp64 sumcheck. Next come two column folds per active column, a bridge quotient, three distinct primes, three fingerprint quotients and two coordinate quotients. Draw each masked integer at its own width. The real-side proof must establish every clear bound before invoking XOR.

#source[`proof/reductions/masked_pallas.rs`, `pcs/gkr/transcript_masks.rs` and `pcs/bitz/mod.rs`. For the distinction between masked polynomials and deferred constraints see #link("https://datatracker.ietf.org/doc/html/draft-irtf-cfrg-longfellow-00")[Longfellow, sections 5–6].]

#title[05   /   Ring switching][Sample a trace-zero word]
GKR checks a product tree from its root down to its leaves, reducing product checks to a binary linear claim. Mask its round pairs and children as on pages 4–5. Do the same for the binary gate reduction, including its initial linear term. Batch the claims and run the masked binary opening sumcheck. Its endpoint concerns individual bits, while BEEP works with whole words in $B=bb(F)_(2^128)$. Trace packing connects them.

== A two-to-one map gives a sampler
For $s in B$ define $H(s)=s^2+s$ and $"Tr"(s)=sum_(j=0)^127 s^(2^j)$. Squaring permutes the summands of the trace, so $"Tr"(H(s))=0$. The map $H$ is binary-linear and has kernel ${0,1}$. Its image has size $2^127$. The trace is a nonzero binary functional, so its kernel has that same size. To see nonzero, its polynomial has degree $2^127$ and cannot vanish at all $2^128$ points. Thus a uniform seed maps uniformly onto the trace-zero space.

#note[A field small enough to list][In $bb(F)_4$ write $omega^2=omega+1$. The four inputs $0,1,omega,omega+1$ give $H$-outputs $0,0,1,1$. Adding either trace-zero value merely permutes this distribution. Sampling a completely unrestricted word would miss the trace test half the time.]

== Simulate the traces, then the blinded sum
+ Prove the clear contribution $Z_i$ for each of the 128 indices has trace zero when the incoming claim is correct. Expand the basis and its trace dual, including the inherited sumcheck-mask term. Tensor slices stay private.
+ The real message is $U_i=Z_i+H(s_i)$. Simulate it as $H(s_i^*)$ with fresh uniform seeds. The joint law follows by independent fibres after fixing the earlier state. The real seeds are now correlated with $U$.
+ Obtain the batch weights $delta$. The reply $A=r+sum_i delta_i s_i$ is still uniform because the blind $r$ is fresh. Simulate $A$ uniformly, draw $eta$ and run the verifier to derive $(ell,t)$. Store $r^2$ as a determined word in the real game.

*The useful detail.* In characteristic two, $A^2=r^2+sum_i delta_i^2 s_i^2$. In $sum_i delta_i^2 U_i + A^2 + eta A$ the seed squares cancel. The blind contributes $eta r+r^2$, so the last two logical weights are $(eta,1)$. Let $e$ be the last unit vector. Then $ell(e)=1$ and $D_*=t e$ always satisfies the packed equation. It need not encode valid trace seeds. Only the lower-level opening will ever use it.

#source[`pcs/ring_switch/trace_packing.rs`, `reduce` and `pcs/mod.rs`, `BinaryMasks::sample`. #refurl("2026/2770")[Frigo and shelat, Sumcheck bit packing] gives the hiding-commitment setting for this step.]


#title[06   /   The two early evaluations][How to respect an earlier promise]
We now replace the ideal pins and opening by the algebraic part of BEEP. Keep the tree handles opaque and draw the binding points from honest independent coins. Use $D in B^n$ for the active logical words, including the witness, arithmetic pads, triple products, seeds and blind square. These words can be highly correlated.

== There is a second source of randomness
Once the public masking seed is fixed, the physical vector has the form
$ M=E D+P p, quad p tilde "Uniform"(B^2048). $
Here $E$ places the data at the end of $N$ words. $P$ stores the compact pads at the first 2,048 anchors and adds scaled copies to selected positions, including the start of a partially occupied block. The compact pads are independent of $D$ in our ideal coin model. The extended query $ell'$ satisfies $ell' E=ell$ and $ell' P=0$. Each data weight is copied with its scale to its anchor. The two equal pad terms cancel in characteristic two.

Let $J$ contain the two evaluation rows. Write $K=J P$. If $K$ has a right inverse $C$, meaning $K C=I_2$, the pins $h=J E D+K p$ are jointly uniform for *every* fixed $D$. Every possible pin pair has exactly $abs(B)^2046$ preimages. This is what allows the simulated prefix to start before the query is known.

#note[The delayed sampling algorithm][Draw $h$ uniformly. Run the simulated reductions to learn $(ell,t)$. Put $D_*=t e$, draw a fresh uniform vector $z$ of 2,048 words and compute
$ p_* = z + C(h - J E D_* - K z). $
Return $M_* = E D_* + P p_*$ to the algebraic BEEP prover. Applying $J$ gives $h$. Applying $ell'$ gives $t$.]

== Why is the corrected pad uniform?
The map $I-C K$ sends every vector into $ker K$ and fixes each vector already there. Its fibres have equal size. Thus $(I-C K)z$ is uniform on $ker K$. Translating by $C(h-J E D_*)$ gives the exact law conditional on the dummy pins. The real vector has the same formula with $D$ in place of $D_*$. The remaining question is whether these two different affine spaces look alike through the opening.

#source[`pcs/beep/compact_mask.rs`, `visit`, `mask` and `extend_weights`. Compute $C$ by selecting two independent columns and inverting the resulting two-by-two matrix. The baseline charges a missing pivot pair as a simulation failure. Page 10 considers a prover that checks before releasing pins.]

#title[07   /   The joint distribution][What must the opening hide?]
Fix a public prefix through $(ell,t)$, the masking seed and an independent honest BEEP challenge tape. Let $L$ list all later field disclosures as linear functions of $M$. We will justify this choice of tape on page 9. The stack $A$ consists of $J$ on top of $L$.

#tab((28%, 1fr), [Rows to include], [Where the linear function comes from],
  [Two initial pins], [Interleaved evaluation before any circuit challenge],
  [Every fold], [Both DEEP evaluations at each point and both polynomial coefficients. The weights are public once the coins and query are fixed.],
  [Code switch], [Pins on the folded vector and all lanes of first-level queried columns. Feed those folds into the next batch.],
  [Final disclosure], [All terminal words and the transmitted lanes of each second-level column. Reconstruct the missing lane from the public folding equation.])
For example, for a pair $(m_0,m_1)$ and public weights $(w_0,w_1)$, contributions to the two polynomial coefficients are $m_0 w_0$ and $(m_1-m_0)(w_1-w_0)$. Folding, evaluation and summation preserve linearity. DEEP samples evaluate the folded tables at extra points. The verifier’s running claim may use previous answers. Fix the mixer as well as the coins. In `extend_weights`, a scale multiplies a logical weight at its anchor. Varying the scale therefore changes both $P$ and some rows of $A$. A degree bound for a minor of $A P$ must account for both dependencies.

#note[The central sufficient condition][For each good configuration, prove the inclusion
$ A E (ker ell) subset.eq "range"(A P). $
Read it aloud. Every change in data preserving the public answer can be offset, in every observed coordinate at once, by a change of compact pads.]

== Proof by translation on one fibre
Set $Delta=D-D_*$. Since both have answer $t$, $Delta in ker ell$. Take $b$ with $A P b=A E Delta$. If $p$ is a real pad compatible with $h$, set $p'=p+b$. The first two rows give the same pins and the other rows give the same opening. Subtracting $b$ reverses this map. It is therefore a bijection of the two pin fibres. Page 7 already samples the destination uniformly. The proof alone uses $Delta$ and $b$.

This argument works for every fixed hidden state compatible with the prefix. Average over those states afterwards. We do not have to sample the conditional distribution of secret triples or witnesses.

#source[`pcs/beep/mod.rs`, `prove_or_verify` and `final_rows`. Salts, roots, paths, challenges and nonces are handled separately. Hash outputs are outside the linear map.]

#title[08   /   The research problem][From one matrix to a probability bound]
For the smaller compact policy, 37 columns of 16 words, 28 columns of seven transmitted words and 256 final words account for 1,044 disclosures. Another 92 fields, including the two initial pins, bring the count to 1,136. There are 2,048 pads. A count says how big the matrix is. It cannot tell us its image.

== Make the hypothesis independently checkable
Because $ell(e)=1$, the map $Q=I-e ell$ projects onto $ker ell$. The inclusion on page 8 is equivalent to
$ "rank"([A P quad A E Q])="rank"(A P). $
A positive certificate is a matrix $T$ with $A P T=A E Q$. One can check the equality column by column, without a gigantic dense Lean literal. Dependent observations are fine. In the page 3 example, one linear combination is already determined by the public target.

== Two probability arguments of very different size
*The pins.* Pick two different anchor columns of $P$. The two interleaved evaluation polynomials $f,g$ are linearly independent if the encoder-to-polynomial map is injective. Prove that from the distinct degrees of the novel basis and the lane residues. The polynomial $f(X)g(Y)-g(X)f(Y)$ is then nonzero by comparing coefficients. Its total degree is at most $2(N-1)$. For two fresh independent points the chance this pivot fails is at most $frac(2(N-1),abs(B))$ by Schwartz–Zippel. This proposed bound needs its encoder lemmas and a fresh-point hypothesis.

*The stack.* First describe the linear identities forced by the verifier. Bound the rank of the augmented matrix above using those identities. Seek a matching minor of $A P$ after fixing the discrete choices of lanes and row positions. For each covered class, prove the minor is a nonzero polynomial and count its degree. Charge any uncovered classes under their real sampling law. This is the main unresolved proof. Scales exclude zero and lane selection uses integer remainders, so uniform sampling on a full field cannot be assumed for every parameter.

#note[Why fixing coins needs justification][In the interactive model, pre-draw independent blocks for folds, batches, points and distinct column queries. Prove by induction that the schedule and weight rows depend on that tape and the prefix alone. If a choice depends on a reply, prove a prefix-by-prefix conditional law or a bijection on complete paths. Conditioning on an observed transcript does not give fresh uniform pads.]
#source[`pcs/beep/mod.rs`, `smaller_compact_profile_counts_distinct_queries_and_mask_views`. The size test uses 30,100 active words. A failed inclusion refutes that sufficient condition for the sampled configuration. Check reachability and probability before drawing a privacy conclusion.]


#title[09   /   Design decisions][When is it safe to try again?]
Our target for one compact interactive proof is statistical distance at most $2^(-128)$. The ideal reductions should have distance zero. The random-oracle theorem on page 11 has additional terms that depend on the observer’s query budget. These are goals. The compact bound is still open.

== Read a bound against the target
For $N=32768$, the proposed pin estimate on page 9 is about $2^(-112)$. It bounds the failure of one chosen pivot pair. Another pair may still work. Even a hypothetical degree-1,136 estimate of $1136/(2^128-1)$ would be about $2^(-117.85)$. Both upper bounds leave too much uncertainty to certify our target. Neither gives a lower bound on what an observer can learn.

#note[Try a public retry rule in the five-element example][Return to page 3. Keep the attempt only if the pin $h$ is nonzero. For every secret, four of the five pins pass. The original 25 triples were equally likely, so each of the 20 retained triples has probability 1 in 20 given success. With two independent attempts, only one pin pair out of 25 exhausts both attempts, namely $(0,0)$. If the verifier saw the first rejected pin, include it in both views.]

== What changes in Hinoki?
#tab((28%, 1fr), [Time of check], [What the proof must preserve],
  [Before commitment], [Prefer a cheap placement test here. Analyze the distribution of the witness masking after selection.],
  [Before sending pins], [Check whether $J P$ has rank two. Account for any visible root, failure and earlier oracle calls before restarting.],
  [After opening], [A public decision cannot erase earlier disclosures. Account for the rejected attempt, including its oracle effects. A full coverage test is a fallback.])
Fresh private coins are needed on restart. Prove that both games agree on the history and decision at each step, or bound the discrepancy. Only then can a retry eliminate a privacy term.

== Choosing the layout
Keep the seeded witness masking if it meets the target. Otherwise prefer a structured placement with a proof. The recorded Recovery fixture would fit 384 extra anchors after block alignment. Confirm the key before using that figure. Compare extra pads within the existing domain before enlarging it.

#source[See the project's working plan for the space calculation and retry benchmarks to run. Aim for under 5% overhead, accept up to 10%, and reconsider above 20%. Include discarded attempts.]

#title[10   /   The classical random-oracle model][What happens when the verifier hashes?]
A real proof contains bytes, salts and Merkle siblings. Fiat–Shamir replaces the verifier’s coin tosses with challenges computed by hashing the transcript. An observer can query the same random oracles before and after receiving the proof. A simulator producing a plausible list of fields still owes a consistent oracle experience.

== A candidate sequence of games
+ *Expose the randomness model.* Start from an honest proof under the specified oracle model. Replace secret keyed streams by independent tapes only after accounting for guessed or repeated keys, shared blocks and offsets. Keep the public mixer expansion consistent with the seed. Compare Pallas reduction of 64 bytes with a uniform mask. Treat fp64 rejection sampling separately.
+ *Delay leaf inputs.* For each of the two commitments sample independent uniform leaf digests. Compute internal nodes normally with the shared node cache. This produces a root before any data column is needed. Couple to the real game by assigning each digest to its fresh salted input. In the simulator, install that assignment only for opened rows before revealing their salts. Return the siblings from the same tree.
+ *Expose honest coins.* For each fresh transcript input, pre-draw its full random block. Use the required prefix and store the entire answer. Repeated queries must agree. Run the real nonce search, prime selection, position deduplication and challenge conversion. Prove that the fresh blocks used as independent tapes in the algebraic game have that law, up to explicitly priced exceptions.
+ *Switch to the simulator.* Use pages 4–8 in this delayed game. Couple equal visible prefixes, including the inputs that determine every next challenge. Execute the observer’s continuation against the same cache. It can recompute all paths and challenges. Never give it the private log.

#note(caution: true)[When the coupling can stop][A pre-existing incompatible assignment cannot be overwritten. Bound guesses of still-hidden salts, coincidences of secret keys or salts, and any failure of transcript freshness. A revealed salt can be queried freely. Its reply must now agree. Count a search timeout if the Lean model uses a finite fuel limit. Mirror public rejections on both sides. A discarded proof attempt uses the same oracle cache as the next attempt.]

== Keep the budget honest
If coupled views agree away from a bad event, any Boolean test differs by at most that event’s probability. For multiple game changes, add their individual bounds by the triangle inequality. A proof of work changes the challenge process and cost. Its advertised soundness bits are no credit toward privacy. If each proof contributes at most $2^(-128)$ even after every allowed history, the interactive contribution across $2^32$ proofs is at most $2^32 dot 2^(-128)=2^(-96)$. The single-proof theorem alone cannot establish this composition premise.

#source[`Hinoki/Blake3.lean` lists unmodelled prover calls. `Transcript.lean` and `Merkle.lean` give binding results. See #refurl("2025/1015")[Diamond on salted trees and oracle state] and #link(vc + "Examples/CommitmentScheme/Hiding/Main.lean")[VCVio’s salt averaging].]

#title[11   /   Lean architecture][Where to put the quantifiers]
Use two layers. A plain Lean function takes a public statement and a tape of coins and computes a view. A separate definition interprets the tapes as distributions. This makes it possible to audit what the simulator reads even though the repository’s `uniform` is noncomputable.

```lean
-- Proposed interfaces, with profile and typeclass parameters suppressed
def simulatePrefix (x : Public) (coins : SimTape) : Prefix
def simulate (x : Public) (coins : SimTape) : View

noncomputable def simLaw (x : Public) : PMF View :=
  simCoins.map (simulate x)

theorem ideal_hvzk_capstone (x : Public) (w : Witness)
    (hw : Satisfies x w) :
    idealReal x w = idealSim x
```
Here `idealReal` still generates the private pads, computes each clear message and checks the final relation. `idealSim` is the law of the simulated prefix with the ideal reply. Replacing both games by the same public algorithm would make the theorem vacuous.

== Three proofs to implement in order
#tab((28%, 1fr), [Module group], [Proof obligation],
  [`Uniform` and `Round`], [Reindex the finite uniform PMF by a permutation. For the round, use translation by the clear coefficient pair and then apply the common challenge continuation.],
  [`Prefix` and `Trace`], [Induct on the schedule, coupling the public prefix while preserving the unused tape. At termination show $ell(D)=t$. This gives the ideal theorem above.],
  [`Pins` and `JointView`], [Prove the affine-fibre sampler and translation lemma once for arbitrary finite vector spaces. Instantiate the linear map and pay the probability of uncovered configurations.])

#note[Conditional endpoint][For one baseline interactive attempt with ideal tapes and opaque handles, aim to prove
$ "TV"("Real"(x,w),"Sim"(x)) <= Pr["pin failure"] + Pr["good pins and failed inclusion"]. $
Use the coupled public process up to each event. A concrete numerical result requires separate proofs of those probabilities. A retrying variant needs the separate argument on page 10. The oracle theorem adds the page 11 changes.]

#source[Proposed names are sketches. The project's working plan defines the proof order, file boundaries and tests. Efficiency also requires a cost argument. A plain `def` alone gives no time bound.]

#title[12   /   Research guide][What to borrow, and where to stop]
== VCVio teaches the proof moves
The #link("https://opencryptology.org/2026/899/text")[VCVio paper] develops oracle handlers and relational reasoning. The links below point at the local ArkLib dependency revision inspected for this plan. Read them in order.
+ #link(vc + "Examples/OneTimePad/Basic.lean")[`cipherGivenMsg_equiv`] couples XOR keys by an involution. Redo it with `PQZcash.Oracle.uniform` and transport an arbitrary continuation that sees the ciphertext.
+ #link(vc + "Examples/Schnorr/SigmaProtocol.lean")[`sigma_hvzk`] swaps independent draws and changes variables to prove equality of *complete transcripts*. Locate the witness in the bijection and check that the simulator itself never receives it.
+ #link(vc + "Examples/CommitmentScheme/Hiding/Main.lean")[`hiding_bound_finite`] averages the chance of hitting a secret salt. #link(vc + "VCVio/StateSeparating/IdenticalUntilBad.lean")[Stateful handlers] lift local comparisons to a budgeted observer. Hinoki additionally reveals selected salts and opens several paths together.

== Ironwood teaches the verification discipline
In the local Ironwood checkout, read `Zcash/Snark/Soundness/UniformMeasure.lean` for uniform transport. Then read `FiatShamir/Adversary/OracleComp.lean` under that directory. Its query log makes freshness testable. The local PQZcash oracle already supports multiple typed domains and lazy sampling, so keep it as the execution model.

Ironwood’s `KnowledgeSoundness.lean` links a circuit and an opening to one witness. In this project the analogous consistency obligation links every reduction to one logical vector. Adapt the checks in `Zcash/Snark/Fixtures/SingleAction/FiatShamir.lean` to compare prefixes and sample order. Passing a fixture validates an example, while the simulator theorem quantifies over every satisfying witness.

== Protocol reading, in order
#refurl("2026/2141")[BitZ, section 7.3] sets out the scope of its implementation. #refurl("2026/2930")[BEEP] explains the DEEP and folding machinery. Use #refurl("2026/391")[Zook] to study composition of honest-verifier zero-knowledge reductions, and #link("https://arxiv.org/abs/1704.02086")[A Zero Knowledge Sumcheck and its Applications] to compare the stronger oracle-access model. Each has its own query policy and randomization. The compact layout in this checkout needs its own proof.

#note[The first useful deliverable][Prove the masked round and the five-element example, then the ideal transcript. In parallel with that mathematics, test whether a certificate for the joint image inclusion is feasible. Report the compact case as conditional until its probability bound and the oracle games are closed.]
