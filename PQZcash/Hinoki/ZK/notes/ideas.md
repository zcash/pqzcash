# Ideas to try after the current work

Recorded 2026-12-25. Two prover optimizations proposed by Dev on Slack that day. The owner's
instruction: document them now, try them after the current work is finished (the switch to the
pruned check, the hash layer, the geometry decision).

Status of everything below: **analysis, not proof.** Nothing here was measured or formalized.
Each claim is tagged **READ** (seen in the code), **PAPER** (an argument given here) or **OPEN**.

Rust paths are under `zakura-core/common/crates/hinoki/src/` at `8fd5d966`.

## A. Drop the Merkle leaf salts

> **Phase 1 done, 2026-12-26 (its note is not in this PR).** Level 0: yes, with a paper proof (`t_0 ≥ 8` for
> all coins, measured 15–16). Level 1: typical `t_1 = 7`, but a positions-only family reaches
> `t_1 = 0` on draws that pass the public check (probability `2^-36` at the key switch, `2^-71`
> at `2^16`); one positional rule in the check removes it, and the level-1 proof is open. The
> analysis below was written before the measurement; where they differ, the measurement stands
> (in particular "up to 16 words" at level 0 held, and the level-1 dependence is on positions,
> not on the fold challenge).

### The proposal

Keep zero knowledge without salting the leaves, because the committed table is already masked by
random pads: an unopened leaf has enough entropy that its hash hides it. Dev's points:

- the same style of argument was used in Aurora and Fractal, and the proof was easy;
- for regular Hinoki it saves about 5% of prover time and 2.1 kB of proof; more for the key switch;
- "we are massively over-budgeted on entropy per leaf".

### What the code does today (READ)

- One salted commitment call site: `pcs/beep/mod.rs:434`, `params.commit_salted(message, seed)`.
- A leaf is `BLAKE2s(personal "HinokiA1"; salt ‖ row)`, `pcs/commitment.rs:386-400`. The salt is
  32 bytes, from a keyed stream of a per-commitment seed (`suite::salts`). The column is `2^lanes`
  field elements of 16 bytes: 16 words (256 bytes) at level 0 and 8 words (128 bytes) at level 1
  for the Recovery profile.
- **The leaf preimage does not contain the position or the tree.** One oracle query therefore
  tests a guess against every leaf of both trees at once.
- The 2.1 kB figure matches: `(38 + 28) × 32 = 2,112` bytes of salts in an opening at `2^16`.
- With a salt the level-0 preimage is 288 bytes, five BLAKE2s blocks; without it, 256 bytes, four.

### What the Lean proof uses the salts for (READ)

`LeavesOpen.lean`, `LeavesTrees.lean`, `LeavesRetry.lean`, `SaltSeed*.lean`, `HiddenRun.lean`.
The simulator gives every unopened leaf a fresh random hash. The real game differs only if the
observer queries the leaf oracle at an unopened leaf's actual preimage, and the 256-bit uniform
salt that no stage and no observer receives bounds that. This is the salt term of ε, and it is the
only place where the ROM layer needs nothing from the algebra about unopened columns.

### What replaces it (PAPER)

Without salts the same step needs, for every unopened leaf, **conditional min-entropy of its column
given the whole published view and the witness** (the distinguisher knows the witness). The
entropy can only come from the pads. In the project's terms, with `A` the functionals of the view
on the pad space (the matrix of the coverage theorem):

> for every unopened leaf `ℓ`, the lane functionals of `ℓ` restricted to the pad space have rank
> at least `t` modulo the span of `A`.

Then the column has `128·t` bits of min-entropy given the view, and the salt term becomes about
`Q · L / 2^(128·t)` with `L` the number of leaves over both trees (the factor `L` because the
preimage has no position).

Two differences from the Aurora setting that matter here:

1. **One field element is not enough.** Hinoki's field has `2^128` elements. With `t = 1`,
   `Q = 2^64` and `L ≈ 2^19` the term is about `2^-45`. Reaching `2^-128` needs
   `128·t ≥ 64 + 19 + 128`, so `t ≥ 2`. Aurora's fields were large enough for one element.
2. **This is a statement about unopened columns.** The coverage theorem is about the opened columns
   and the other disclosed values only. The new statement is a second rank condition, of the same
   kind, over all leaves.

Why it is plausible for placement S (read off the table in `notes/coverage.md` §4.3, not
checked further):

- **Level 0.** The eight cube blocks give each of the 16 level-0 lanes 64 fresh pads of its own
  (`m_0 = 64`). On those coordinates the column of a position is a point of a rational normal curve,
  and any at most 64 distinct points are independent (`Novel.exists_interpolant`, the fact the
  coverage proof already uses). With 38 opened positions, an unopened one should keep an
  independent word in every lane: up to 16 words, far more than `t = 2`.
- **Level 1.** Each of the 8 level-1 lanes has pad content on 80 coordinates (`m_1 = 80`), but
  outside the cube blocks one pad is shared by all 16 level-0 lanes, so it survives the fold only
  if the fold weights do not cancel it. With 28 opened positions there is room on paper; the
  dependence on the fold challenge and on what the level-0 openings already disclosed of the same
  pads is **OPEN**.

That would agree with "massively over-budgeted". **OPEN** at both levels: the DEEP values, the
sumcheck messages, the pins and the final words also lie in the span of `A`; whether they can pin
an unopened leaf's lanes was not worked out.

For the **seeded witness masking** of the current Rust the same statement has no known proof, for
the same reason coverage has none (the working plan, "Package 4: what Gate 0 and the analysis
found"). So this idea is cleanest on a structured placement, which is the order the owner chose.

### Things that could break it (OPEN)

- **Low-slack geometries.** At `2^17` the opening already discloses 1,926 values against a pad
  budget of 2,048. The key switch profile (`packed_log 13`, 58/33 queries, 1,311 disclosed values)
  has no structured placement at all yet. Per-leaf entropy has to be proved per geometry, so this
  ties into the geometry decision (`notes/rust-drift.md` §7).
- **Whether the condition needs the public check.** If the rank condition for unopened leaves
  needs a condition on the opened positions or the coins, that condition joins the public check
  and costs completeness. If it follows from distinctness alone it costs nothing.
- **Discarded attempts.** Their leaf hashes stay in the oracle's cache. They publish nothing, so
  their columns keep the full pad entropy; this should be easier than the published attempt, but the
  retry theorem's term for discarded entries has to be restated on pad entropy.
- **Pads must be exactly as random as the proof assumes.** Today a weakness in the pad stream is
  backstopped by the salt for unopened leaves. Without salts the pads are the only secret.

### Plan when the time comes

1. **Measure first, to refute (Gate harness).** For sampled honest draws at each production
   geometry, compute for unopened leaves the rank of their lane functionals over the view on the
   pad space, and report the minimum `t`. Include the adversarial candidates: neighbours and
   partners of opened positions, the same octet, the same coset, positions 0 and 1, and level-1
   leaves that are folds of opened level-0 leaves.
2. **Paper lemma:** every unopened leaf keeps at least `t` independent lane words, with the
   hypotheses on the geometry stated.
3. **Lean:** a ROM lemma "the hash of a value with conditional min-entropy `k` is hidden up to
   `Q·2^-k`" replacing the salt step of `LeavesOpen.lean`; the rank lemma from the Vandermonde
   facts; the new ε in closed form. The simulator does not change.
4. **Rust:** remove the salt from `commit_salted` and from the opening encoding, with a version
   bump so that a salted and an unsalted proof never verify against each other.
5. **Optional, mine:** bind the leaf position without a fifth hash block by putting the leaf index
   in BLAKE2s's 8-byte salt parameter. It removes the factor `L` from the term. Not needed if
   `t ≥ 2` holds with room.

Estimated size: the measurement is small. The Lean change replaces one foundation lemma and adds
one rank lemma; the chain above it changes only in the ε term.

## B. A split proving API: witness generation ahead of the signature

### The proposal

Split the prover so that witness generation happens earlier, apart from the signature, and the
rest runs when the signature is available.

**OPEN, to ask Dev:** which of two things is meant.

- **B1. Only witness generation moves.** The signature-independent part of the witness (traces,
  tables) is computed early; no randomness is drawn and nothing is committed until the witness is
  complete.
- **B2. Commitment moves too.** The prover draws pads and commits (Merkle trees) before the
  signature or the final statement is known, and only the transcript-dependent part runs late.

### Effect on the zero-knowledge statements (PAPER)

**B1 changes nothing.** The model's prover is a function of statement, witness and randomness.
When the witness is computed is not visible to any theorem. The prepared state holds the witness
and has to be kept secret, which is an implementation matter.

**B2 is sound to state but adds two conditions that the API has to enforce.**

1. **A prepared commitment is used for exactly one attempt.** After a public abort the caller
   retries. If the retry reuses the committed table under a new transcript, it opens a second set
   of positions against the same pads. The coverage theorem counts the disclosed values of one
   attempt against the pads, and the retry theorem assumes independent attempts with fresh
   randomness. Reuse breaks hiding itself, not only the proof. The type of the prepared state
   should make reuse impossible (consumed by value, not `Clone`).
2. **The late inputs are absorbed before any challenge, and the statement does not depend on the
   prepared commitment.** The ROM statement is non-adaptive: the statement is fixed independently
   of the prover's randomness. If the root stays local until the proof is published, a signature
   computed elsewhere cannot depend on it. If the root is ever exported early (for example to a
   co-signer), the statement becomes adaptive and the theorem does not cover it.

With B2 a retry repeats the commitment, so the saving is lost on the retried attempt. At a retry
rate below `7·10^-4` per attempt this does not matter.

### Plan when the time comes

1. Ask which variant is meant, and what exactly depends on the signature in the Recovery and key
   switch relations.
2. B1: no proof work. Review the API for secrecy of the prepared state.
3. B2: state the two conditions in the API's documentation and types; add a test that a prepared
   state cannot be used twice; check in the Rust which transcript chain first absorbs the late
   input; add one sentence to the final corollary's docstring on the order of events.

## Order

Both wait for: the switch to the pruned check (running), the Lean hash layer to BLAKE2s, and the
owner's decision on the geometry. A fits naturally after a geometry-generic placement exists,
because its rank lemma is per geometry. B1 can be done at any time.
