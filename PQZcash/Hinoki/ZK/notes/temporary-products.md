# The layers of temporary products

The two Bonsai payment keys prove a binary circuit with *temporary products*: bits that are
products of affine forms and are never committed. After the sumcheck of the ordinary binary gates
the prover runs one more masked product sumcheck for each dependency level of them. The upstream
pull requests that added the layer say that its zero knowledge is not established
([#988](https://github.com/zakura-core/common/pull/988),
[#1361](https://github.com/zakura-core/common/pull/1361)), and the Recovery step list of the
model has no such steps. This note asks whether everything before the BEEP opening stays
simulable with the layer, and whether the layer and the opening together disclose anything new.

Lean paths are relative to `PQZcash/Hinoki/ZK/`. The Rust is `zakura-core/common` at `a71b2fe4`.
Source paths are relative to `crates/hinoki/src`, and the one `docs/` path to `crates/hinoki`.

* **LIBRARY**: a declaration of this repository, pinned in `PQZcash/TrustBoundary.lean`.
* **SCRATCH**: elaborated in a scratch file that is not in the repository. Nothing in this note.
* **READ**: read in a source. **MEASURED**: printed by the key probe of
  [`sixteen-lanes.md`](sixteen-lanes.md#2-the-three-keys-measured).
* **PAPER**: an argument in this note, not machine-checked. **open**: not known.

## 1. Answers

| Question | Answer | Evidence |
| --- | --- | --- |
| Is each message of a layer a function of earlier public values, or masked by a pad that no other message uses? | Yes. A layer sends a masked claim, masked round coefficients and one sacrificed product. Each has its own committed mask words. These are the message kinds of the ordinary gate sumcheck | READ |
| Where are the pads of a layer? | Among the committed data words, after the witness words, with the other masks of the binary field. None is in the region of 3,072 pad words of the opening | READ |
| What does a layer change in the BEEP opening? | The number of committed words, 51 more for a layer of 22 rounds, and the public weights of the final claim on them. The policy, and with it `view_count`, is a function of the number of committed words. The measured geometries of the two payments already include the layer | READ, MEASURED |
| Is the joint statement "more steps before the opening and more data words"? | In the model, yes, under two hypotheses. Hiding given the check is a theorem for any step list under `Schedule.Honest` and the unit word of the query, and the list with `k` layers is an instance. For that list the two hypotheses are `Temporary.Obligations` and `hunit`, which no model of a prover discharges. The opening layer is not changed | LIBRARY |
| Does the layer create a new kind of disclosure? | None was found. No word masks two messages, and the mask words reach the opening only as data words with public weights, as every mask word of the prefix does | READ, PAPER |
| Is zero knowledge of a payment proof proved? | **No** | see below |

**Strongest caveat.** The library theorem for the list with layers is conditional. It assumes the
obligations of the honest prover on that list, which include the final claim, and that the query
is `1` on one unit word. For the Recovery list the second is a theorem about the replay, and the
first follows from facts on single steps (`StepFacts`) that a table model of the prover satisfies
under its own hypotheses (`TableFacts`). For the list with layers there is **no replay and no
prover model**, so both are proved for nothing but a degenerate model that sends zeros
(`Temporary.Degenerate`), which shows only that the hypotheses do not contradict each other.
That the list is the order of the Rust, and that
each mask word of a layer is read by one message, are readings of the source, not theorems. The
payment keys still have no game, no bound in the random-oracle model and no profile, and exact
coverage is open at their placements ([`sixteen-lanes.md`](sixteen-lanes.md)). The theorem is
hiding given a check that the Rust does not run.

**The case of no layer.** `Recovery.Label` has no steps of a layer, so the list with layers has
its own labels. With no layer it is the Recovery list under the injection `base`, with the same
kinds (`schedule_nil`, `kind_base_nil`) [LIBRARY]. No theorem transports a prover model or a
replay along `base`. The two lists are linked in another way: the join with the opening is one
theorem for every step list, and the Recovery capstones
`recovery_compact_successOnly_pruned_hvzk_capstone` (`PruneCompact.lean`) and
`opening_successOnly_checked_hvzk_capstone` (`KeyOpeningHiding.lean`) are proved from it, as the
theorem for the list with layers is (section 4).

## 2. The layer in the Rust [READ]

### 2.1 Temporary bits

A temporary bit is `linear XOR (left AND right)`, where the three parts are affine forms in the
committed bits and in temporary bits of lower levels (`TemporaryProduct`,
`circuit/binary_circuit/mod.rs:456-459`; `transient`, `:1980`). The gates read the committed bits
followed by the temporary bits. `temporary_levels` gives the number of temporary products at each
dependency depth (`:659-667`). A circuit with an aligned projection, which both payments need,
has one level: key generation refuses nested temporary products there (`check_alignment`,
`:896-903`). A device key cannot use temporary products (`lowmem/mod.rs:451-455`).

### 2.2 What is committed

Nothing about the temporary bits is committed. A layer adds committed **mask words** only. At key
generation each level with `count` products extends the mask layout of the binary circuit by
`1 + 2·r` round words and one more pair of triples, with `r = ⌈log₂ count⌉`
(`proof/keygen.rs:279-284`; `extend_circuit`, `pcs/gkr/transcript_masks.rs:42-45`). The layout
has `round_words + 6·layers` words and `4·layers` checks, where the ordinary gates count as one
layer (`:38-40`, `:48-50`).

The prover draws all mask words of the binary field in one call of the sampler, and then
overwrites the third and the sixth word of each group of six with the products of the two before
it
(`BinaryMasks::sample`, `pcs/mod.rs:230-239`; `prepare`, `transcript_masks.rs:75-81`). The
committed message is the witness words, then these mask words, passed to the placement of the
opening (`CommittedWitness::new`, `pcs/mod.rs:249-272`). So the words of a layer are data words
of the opening. The 3,072 pad words of the opening are placed by `prepare_message` and are a
different set.

The mask words of the binary circuit, in order: one for the claim of the gates, two for each of
its rounds, then for each layer one for its claim and two for each of its rounds, and then six
words for each layer's triples, the ordinary gates first (`product`, `:83-85`).

### 2.3 The messages of one layer

`reduce_layer` (`proof/reductions/binary_sumcheck.rs:298-337`) with the mask state of
`transcript_masks.rs:143-215`. `m` is a mask word. The layer is at depth `d ≥ 1`. The ordinary
gates are depth 0. The Lean numbers a layer by its place in the transcript, from 0 for the layer
sent first, which is the deepest: with `k` layers, place `j` is depth `k - j`. `rounds` is in
transcript order, and `projectAll` of `TemporaryTable.lean` takes the levels in the reverse
order, the shallowest first.

| Step | What is sent | Pad | Rust |
| --- | --- | --- | --- |
| Claim | the weighted sum of the temporary products of the level, `+ m` | the next round word | `:309`, `round_field` |
| Round, `r` times | the constant and the quadratic coefficient of the round polynomial, each `+ m`; then the verifier's scalar `x` | the next two round words | `:315-317` |
| Terminals | the two folded tables at the point, `left + a` and `right + b` | words 0 and 1 of the triples of depth `d` | `:330`, `children` |
| Sacrifice | the verifier's challenge `τ`, and the proof stops if `τ = 0`; then `a + τ·a'` and `b + b'` | `a'`, `b'` are words 3 and 4 of the same triples | `:331`, `product`, `:175-215` |
| Join | the verifier's scalar `ρ` | none | `:332` |

The round words are read through a counter that only advances (`round_field`, `:153-161`), and
`finish` refuses unless the counter has reached the number of round words (`:223-225`). The triples
of depth `d` start at `round_words + 6·d` (`:83-85`), and each depth is reduced once. So a round
word masks one message, and `a`, `b`, `a'`, `b'` of a depth are used in the sacrifice of that
depth only. Words 2 and 5 of the triples, the products `a·b` and `a'·b'`, mask nothing.

The verifier keeps two affine forms in the mask words. The claim of the layer is updated in each
round as in the ordinary gate sumcheck (`:318-320`). The running linear form gains the claim of
the layer, `ρ` times the left terminal and `ρ²` times the right terminal (`:310`, `:333-334`).
`product` records four checks: the product of the two terminals against the claim after the
rounds, the two differences, and the comparison of the two triples (`:185-213`).

### 2.4 After the layers

One challenge with `4·(k + 1)` coordinates batches the checks of the ordinary gates and of the
`k` layers into the linear form (`finish`, `:217-235`). It returns a public target and the weight
of each mask word. Then the seed of the cell bindings is sampled and the weights of the bits are
computed from public values (`binary_sumcheck.rs:203-216`, `:277-289`). The claim handed on is
`⟨bit weights, bits⟩ + ⟨mask weights, mask words⟩ = target`. The scalar `β` joins it to the
arithmetic claim (`batch`, `pcs/mod.rs:450-483`), and the opening sumcheck and trace packing
follow as without layers.

The order of the binary part is: the gate batch challenge, the gate claim, the gate rounds, the
gate terminals with their sacrifice, `η`, **the layers, the deepest first**, the batch
challenge, the binding seed, `β` (`masked_circuit`, `:29-136`; `project_layers`, `:149-291`).

### 2.5 What changes in the opening

* **Data words.** `committed_words` counts the mask words of the layers
  (`pcs/mod.rs:194-196`, `:226-228`).
* **The policy.** Key generation derives the BEEP policy from the profile, the shape and
  `committed_words` (`proof/keygen.rs:290`). No file under `pcs/beep` or `pcs/ring_switch`
  mentions temporary products.
* **Weights.** The final claim has public weights on the new mask words
  (`masked_binary_claim`, `pcs/mod.rs:303-326`).
* **Work.** The batch challenge has more coordinates, so its work nonce has more bits. Key
  generation refuses a depth at which a compact nonce would often overflow
  (`fits_compact_work`, `pcs/mod.rs:180-183`; `proof/keygen.rs:285-289`).

The opening does not read how a data word was made. Its pads, lanes, queries and DEEP counts are
those of the policy.

### 2.6 The two payments [MEASURED]

| | payment 2×2 | payment 5×5 |
| --- | ---: | ---: |
| Ordinary products | 4,468,175 | 6,287,102 |
| Temporary products, by level | 3,477,824 | 3,809,600 |
| Rounds: ordinary gates / layer | 23 / 22 | 23 / 22 |
| Mask words of the layer | 51 | 51 |
| Coordinates of the batch challenge | 8 | 8 |
| Committed words, with the layer | 60,579 | 97,561 |

The upstream writeup gives the same rounds for the payment 2×2 (`docs/writeup.typ:2247-2249`)
[READ]. The other keys probed have no temporary products. Without the 51 words the payment 5×5
would have 97,510 committed words and one occupied block of 256 less (`KeyOpening.payment5_occupied`
[LIBRARY], computed from the measured number). The geometries in the library are the measured
ones, with the layer.

## 3. The question of zero knowledge

### 3.1 Each message [READ]

* The claim and the round coefficients are each a clear value plus a uniform word that is read
  by no other message. This is the model's `mask` kind.
* The terminals and the two differences are a sacrificed product with its own two triples. For
  `τ ≠ 0` the four values `left + a`, `right + b`, `a + τ·a'`, `b + b'` are uniform for any
  `left` and `right`, since `a`, `b`, `a'`, `b'` are independent and uniform. This is the model's
  `triple` kind (`Triple.lean`), the one of `gateChildren`.
* The scalars `x`, `τ`, `ρ` and the batch challenge are the verifier's. This is `coins`.
* A stop at `τ = 0` depends on the verifier's coin alone.

So a layer is a list of steps of the three kinds that the ordinary gate sumcheck has. `Schedule`
proves the simulation of any such list [LIBRARY].

### 3.2 What was checked for reuse [READ]

| Candidate | Finding |
| --- | --- |
| A round word read twice | No. The counter only advances, and `finish` checks its end value |
| Triples shared between the gates and a layer, or between two layers | No. Depth `d` has the six words at `round_words + 6·d`, and each depth is reduced once |
| The claim of a layer used twice | It enters the linear form and is the required value of the product check. Both are the verifier's forms of one sent message. Nothing more is sent |
| The product words `a·b`, `a'·b'` | Not uniform, and they mask nothing. They are data words, as at the ordinary gates |
| The operands of the temporary products | Never sent. The prover uses them for the tables only |
| The weights of the temporary bits, and the scale by `η` in the aligned path (`:175-180`) | Public functions of earlier challenges |
| A pad of the opening used by a layer, or the reverse | No. The words of a layer are data words. The pads of the opening are placed by `prepare_message` |

### 3.3 Jointly with the opening

The opening layer of the model takes any prefix game that is simulated and whose committed data
satisfy the final claim, and proves hiding of the later rows when the pads cover the data and
the view (`CompactS.placementS_staged_successOnly_hvzk_capstone`) [LIBRARY]. Coverage is a
statement about the placement, the coins and the query weights. It holds for every data vector,
so it does not ask how the data words are distributed or which of them were masks. A layer
therefore enters the joint statement in three places and no other:

1. more steps in the prefix, each with its own draw;
2. more data words, which must fit the opening (`hfit`);
3. the final claim, whose query has weights on the new words.

The room conditions and the bounds on the check are functions of the geometry and the placement.
At the payments they are the ones of [`sixteen-lanes.md`](sixteen-lanes.md), unchanged, because
the measured geometry already has the layer.

This is the answer "more rows in the view, not a new disclosure", with one qualification. Item 3
is an obligation of the honest prover, and for a list with layers it is a hypothesis (section 5).

### 3.4 What this does not settle

* **Fiat–Shamir.** The study is of the interactive messages. The claim of a layer is absorbed
  without a work nonce and each pair of round words has one (`proof_len`,
  `transcript_masks.rs:52-66`) [READ]. The model's hash layer has one file set per step list and
  none for this list.
* **Two aborts of a product.** As at the ordinary gates, the Rust also stops when a work nonce
  overflows. The model has one abort ([`Prefix.lean`](../Prefix.lean), "Two aborts of a
  product").
* **Uniform pads.** The mask words are uniform in the model. The Rust draws them from its
  sampler.
* **Nested levels.** The Rust path for circuits without an aligned projection loops over the
  levels (`:221-275`). It was read and fits the same list with `k > 1`. No production key uses
  it.
* **The follow-up with temporary carries**
  ([#1235](https://github.com/zakura-core/common/pull/1235), open) was not studied. Its
  description says that it uses this layer and does not analyse zero knowledge.

## 4. What the library has [LIBRARY]

| File | Declarations | What they say |
| --- | --- | --- |
| [`StepListOpening.lean`](../StepListOpening.lean) | `StepList.attemptLaw`, `publishedLaw`, `attemptSimulator`, `retrySimulator` | The attempt, the retrying prover and their simulators for any list of masked steps, any replay and any index of the committed vector. At the Recovery list they unfold to the Recovery ones |
| | `StepList.successOnly_hvzk_capstone`, `…_pruned_…`, and the two `lateChecked` forms | Hiding for any list when the check implies coverage, or `Prune.GoodSPruned`, from `Schedule.Honest`, the unit word and that every header is possible |
| [`StepListKeyOpening.lean`](../StepListKeyOpening.lean) | `StepList.successOnly_checked_hvzk_capstone`, `StepList.opening_successOnly_checked_hvzk_capstone` | The same for the computable check, and on a `KeyOpening` that holds the committed words |
| `PruneCompact.lean`, `KeyOpeningHiding.lean` | `Recovery.recovery_compact_lateChecked_pruned_hvzk_capstone`, `Recovery.recovery_compact_successOnly_pruned_hvzk_capstone`, `Recovery.opening_successOnly_checked_hvzk_capstone` | Three Recovery capstones, with their statements unchanged, are proved from the `StepList` theorems at the Recovery list |
| [`TemporaryProducts.lean`](../TemporaryProducts.lean) | `Temporary.Label`, `kind`, `schedule p rounds` | The step list with a layer for each entry of `rounds`, between `gateEta` and `gateFinish`. The batch challenge has `4·(k + 1)` coordinates |
| | `schedule_nil`, `kind_base_nil`, `kind_base`, `schedule_length`, `extraWords` | With no layer the list and the kinds are the Recovery ones under `base`. With layers only the kind of `gateFinish` differs. Counts: `r + 3` steps and `1 + 2r + 6` mask words for a layer |
| | `Obligations`, `Obligations.honest`, `simulated` | Under the obligations the prefix with layers is simulated from public data |
| | `opening_successOnly_checked_hvzk_capstone` | The join with the opening for the list with layers, under `Obligations`, `hunit` and `hall` |
| | `payment2_opening_successOnly_checked_hvzk_capstone`, `payment5_…` | The same, under the same hypotheses, at the measured openings of the two payments, with 60,579 and 97,561 committed words and `rounds = [22]`. The profile, the model and the replay are parameters |
| | `Degenerate.obligations`, `Degenerate.query_unit`, `Degenerate.header_possible` | The three hypotheses hold together for a model that sends zeros, with every witness satisfying the statement. The model is not a prover of anything |
| [`TemporaryTable.lean`](../TemporaryTable.lean) | `TempLevel`, `TempLevel.layer` | One level on clear values: the value of a form on the bits with the temporary bits, plus the claim of the level, plus `ρ` and `ρ²` times its terminals, is the value of the projected form on the bits below. No hypothesis on the bits |
| | `honestRounds`, `runOpening_honestRounds` | After the honest rounds the claim is the product of the two terminals |
| | `level_masked`, `TempLevel.layer_masked` | The verifier's invariant through one level: for honest masked messages the four checks of the sacrifice vanish on the committed words, and the verifier's form keeps the clear value |
| | `projectAll`, `projection_all`, `Circuit.projection_temporary` | All levels, projected from the deepest, joined to `Circuit.projection` of the ordinary gates. With no level it is that theorem |

All are for any number of layers and rounds. The definitions of the game in `StepList` repeat
those of `Recovery` (`RecoveryCompact.lean`) for a general list. The module docstring of
`StepListOpening.lean` says why the two sets are kept.

## 5. What is not proved, and why it is not small

**The claim through the layers [PAPER].** `Obligations.claim` says that the committed data satisfy
the final claim of the replay. For the Recovery list it is proved by a chain: the replay
(`Replay.lean`), an invariant along the run (`ClaimChain.lean`), facts on single steps
(`ClaimLocal.lean`), and a table model of the prover that satisfies them (`ClaimTables.lean`).
With layers the argument on paper is the same with one more link for each layer:

1. after `gateEta` the verifier's linear form has, on the committed words, the value of the gate
   form on the bits with the temporary bits (`Circuit.projection`);
2. each layer keeps this, with the form projected one level down (`TempLevel.layer_masked`), and
   its four checks vanish (`level_masked`);
3. batching checks that vanish keeps the value (`Checks.eval_finishAffine`);
4. the rest of the chain is unchanged.

Links 1 to 3 are library lemmas on their own. They are not composed along a run, because the
replay and the prover model with layers do not exist. One point needs care: the Rust samples the
weights of the cell bindings after the layers, and `Circuit.projection_temporary` takes them
before. The two agree when no binding has a coefficient on a temporary bit [PAPER].

**What a statement about a payment proof still needs.** Sizes are estimates from the files they
would follow.

| Item | Follows | Size |
| --- | --- | --- |
| A replay with layers: the verifier's state, the rules of the four new steps, the query with the longer mask segment | `Replay.lean` (462 lines) | ~250 lines |
| The unit word of the query for that replay | `replay_query_blindSq`, `RecoveryCompact.lean` | ~60 lines |
| The claim for a generic replay with layers | `Claim.lean` (368) | ~370 lines |
| The invariant along the run, with the layer links | `ClaimChain.lean` (1,201) | 400–600 lines added, or a port |
| Facts on single steps: a product fact for each layer and the projection through the layers | `ClaimLocal.lean` (762), `StepFacts` | ~150 lines |
| A table model of the prover with temporary bits | `ClaimTables.lean` (1,187); `TemporaryTable.lean` has its algebra | 300–500 lines |
| The data index with the words of the layers and its layout | `DataIdx`, `flatIdx` | ~80 lines |
| The hash layer, the games and the bounds in the random-oracle model for this list | `KeyOpeningRomPlain.lean`, `KeyOpeningRomPallas.lean`, `KeyProfilesRom.lean` (7,300 lines together, written for the Recovery list) | large, mechanical where the files are generic in the list, which was not examined |
| Key generation with temporary products in the trace refinement | `../Spec/Keygen/BinaryBlocks.lean` supports the profile without them [READ] | large |
| Everything that the keys with 16 lanes lack | [`sixteen-lanes.md`](sixteen-lanes.md#6-what-a-full-profile-theorem-still-needs) | as listed there |
| Exact coverage with block-pad blocks | [`exact-coverage.md`](exact-coverage.md) | open |

## 6. Limits of this study

* The Rust was read, not run. No probe or test of the layer was written. The numbers of section
  2.6 are from the existing key probe.
* Nothing here is about a Rust execution. The list with layers is a model, and its agreement with
  the Rust is the reading of section 2.
* "No leak found" is a reading of one commit against the message kinds of the model. It is not a
  proof that the implementation hides its witness.
* The theorems at the two payment openings are hiding given the pruned check. The Rust does not
  run it. How often it passes is the subject of [`sixteen-lanes.md`](sixteen-lanes.md), and
  coverage without a check is open there.
