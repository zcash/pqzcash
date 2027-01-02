# The message before the search

The Rust prover absorbs a message into the transcript, then searches for the nonce of a proof
of work, then samples the challenge. The model of the pinned theorems absorbs the message
after the search, in the step that samples. So the digest that a search hashes differs between
the two. This is one of the differences that make `Matches` false for the model
([What is not proved](../PLAN.md#what-is-not-proved)). This note says what the library proves
in the Rust's order, and what it does not.

## Two parameters

A stage of the transcript is a list of steps. A `coin` step samples blocks of the game; a
`work` step is a search. The model has two choices to make per step, and each is a parameter.

**The framer.** A framer (`Framer`, [OpenWorkLayout](../OpenWorkLayout.lean)) says which byte
strings the transcript absorbs at the first round of a step. It reads the number of steps left
in its stage, the message of the prover at that round and the blocks of the game so far. A
layout has one framer per stage (`frame₁`, `frame₂`, `frame₃` of `WorkChainLayout`). The chain
machine and the shape theorems (`openShape`, `openShape_plain` and the versions with searches)
hold for any framers that keep short messages short (`Framer.Short`). A framer is consulted
once per step, not between the blocks of one squeeze.

**The due rounds.** A predicate `due` on the blocks read so far
([SearchTape](../SearchTape.lean)) says at which rounds the prover sends the message before
the next block of the game. The stage reads the stop rule of the game at the same rounds.
The two cannot be separated; [a section below](#the-stop-rule-is-read-where-the-message-is-sent)
says why. The hypotheses on `due` are `DueLaws`: a due round is a round of a schedule that has
not stopped, and every block of the game is read at a due round or after one. The split of the
tape, the interactive statement with searches and the Fiat–Shamir bound are proved once, for
any `due` with these laws (the declarations with the suffix `At`).

## What the pinned endpoints use

Every endpoint except the three named in the next section is the instance at the gates. Its
framer is `Framer.atCoin`: the message is absorbed at the first round of a `coin` step and
nothing at a search. Its due rounds are `gateAt`: the prover sends at that same round.

Two sets of lemmas say that this instance is the layout and the prover that these endpoints
name:

* The chain. `workAdd_atCoin`, `cstepH_atCoin` and `chashed_atCoin`
  ([WorkChains](../WorkChains.lean)) write out one round of a chain and what a main round
  hashes at `Framer.atCoin`, with no framer in the formula: the framed message at the first
  round of a `coin` step, and no message at a search. `frameAt_atCoin_run` gives their
  hypothesis along a run.
* The prover and the test. The definitions without the suffix (`weave`, `stageOk`,
  `stopWith`, `weaveProver₃`, `weaveRules`, `workGood`) keep their text. Lemmas named
  `…_gateAt` say that the general definitions at `gateAt` are these, up to
  `Recovery.workProverChkAt₃_gateAt` for the prover of the table model. The theorems about
  them are corollaries of the general ones.

## What holds in the order of the Rust

The order of the Rust is the pair `firstAt` and `Framer.atFirst`
([SearchTapeDue](../SearchTapeDue.lean), [WorkChainsFirst](../WorkChainsFirst.lean)). A round
is due under `firstAt` if the stage has not stopped, a `coin` step is left, and the stage has
read nothing yet or its last block was a block of the game. So there is one due round between
two blocks of the game, before any search between them. `L.atFirst f₁ f₂ f₃` is the layout
`L` whose framers absorb what `f₁`, `f₂`, `f₃` give at exactly those rounds
(`frameAt_atFirst`). Three statements are proved there:

* the shape of the prover with searches (`openShape_weaveAt`, `openShape_plain_weaveAt`);
* the interactive statement with searches and its Fiat–Shamir bound
  (`blake2s_atFirst_weave_seeded_open_run_forget_error_bound` and its `plain` version);
* the endpoint of the table model with retries
  (`Recovery.recovery_model_rom_atFirst_work_run_successOnly_finite_security`,
  [RecoveryRomFirstWork](../RecoveryRomFirstWork.lean)).

The bounds are those of the instance at the gates. The hypotheses are those of the instance at
the gates and one more per stage: the framers `f₁`, `f₂`, `f₃` keep short messages short. The
forms named `…_first_…` are stated for any valid layout `L` in place of `L.atFirst f₁ f₂ f₃`.
They have exactly the hypotheses of the instance at the gates, but their transcript need not
absorb the message where it is sent, so they are not statements in the order of the Rust.

Above the table model, the key layer is proved for any due rounds and any valid layout: the
plain random-oracle theorem of Recovery, the key games with their two inputs, and the closed
form of their distance (`Recovery.key_rom_successOnlyAt_chk_finite_security`,
[KeyOpeningRomPlain](../KeyOpeningRomPlain.lean)). The seven measured profiles are stated in the
order of the Rust, at `firstAt` and the layout `keyFirstChains`, with the short round challenge
of the Pallas gate: the key switch authorization
(`Recovery.keySwitchKey_firstUpper_profile_rom_chk_finite_security`,
[KeyRomFirstUpper](../KeyRomFirstUpper.lean), `1 / 2 ^ 152`) and the other six
(`Recovery.joinSplit2_firstUpper_profile_rom_chk_finite_security` and the five like it,
[KeyRomFirstUpperProfiles](../KeyRomFirstUpperProfiles.lean), `1 / 2 ^ 149`). The six are
instances of one statement generic in the geometry and the profile; the key switch authorization
is proved by its own statements, written before the generic one. Each number is that of the
pinned statement of its profile. These are success-only zero knowledge with the check of a
`PublicCheck`. At the key switch authorization the retry policy is bounded in this order too
(`Recovery.keySwitchKey_firstUpper_profile_exhaustion_prob_le`,
[KeyRomFirstUpperComplete](../KeyRomFirstUpperComplete.lean)), with the constant of the pinned
statement, `(2601 / 10 ^ 4) ^ c + 1 / 2 ^ 152`, for the pruned check, and from a bound on the
test of any `PublicCheck`
([Check/KeyRomFirstUpperComplete](../Check/KeyRomFirstUpperComplete.lean)). One publication at
that key is stated in this order as well: the release statements
([ReleaseFirstUpper](../ReleaseFirstUpper.lean)) and the publication statements for a byte
prover ([ComposedFirstUpper](../../TraceRefinement/Internal/ComposedFirstUpper.lean)), at the
pruned check within `2601 / 10 ^ 4 + 1 / 2 ^ 152 + 1 / 2 ^ 152` and at the exact check within
`2 / 10 ^ 30 + 1 / 2 ^ 152 + 1 / 2 ^ 152`, the constants of the pinned statements. The order is
moved no further: not to the completeness, the release or the publication statements of the
other six profiles.

At `firstAt` the stage reads the stop rule of the game before the search, not at the gate of
the `coin` step after it. The next section says why the model must do so. No statement says
that the Rust decides to stop at that point.

A third instance, `stepAt`, makes the first round of every step a due round while a `coin`
step is left. It is for a message that the transcript absorbs in pieces over several steps. No
endpoint uses it.

## What does not hold there

* Apart from the zero-knowledge statements of the seven profiles and, at the key switch
  authorization, the bound on the retry policy, the release and the publication statements,
  every endpoint above the key layer is stated at the gates only: the pruned wrappers, the
  instance theorems, the uncapped forms and, at the other six profiles, the completeness bounds,
  the release theorems and the composed theorems. At key switch authorization the publication
  statements are stated with the circuit side from the specification
  ([ComposedFirstUpper](../../TraceRefinement/Internal/ComposedFirstUpper.lean)), at the pruned
  check and at the exact check. The other forms of the pinned chain are not restated as
  publication statements there: for any `PublicCheck`, at the exact check with the bound
  `2601 / 10 ^ 4`, with the coverage hypothesis, and at the test of level 0. The salted games of
  `KeyOpeningRom.lean` and the endpoints of the Recovery key of `2 ^ 15` words are at the gates
  too.
* Completeness above a stage. The bounds on the probability that a stage with searches ends in
  order ([SearchTapeComplete](../SearchTapeComplete.lean)) hold for any due rounds that obey
  `DueLaws` and two more laws (`DueEnds`: a due round is the first round of a step, and a `coin`
  step is left there), with the bound of the gates; the gates and `firstAt` obey them. Above a
  stage, the bound on an attempt that publishes nothing is stated in the order of the Rust at
  the key switch authorization (`keySwitchKey_firstUpper_profile_exhaustion_prob_le` for the
  pruned check, `keySwitchKey_firstUpper_profile_exhaustion_chk_prob_le` from a bound on the
  test of any `PublicCheck`): the attempt without searches has at the second decoder the bound
  that it has at the first, because it reads the header coins, the frame of the opening and the
  stops of the sacrifices, and the searches at their caps are those of the gates. At the other
  six profiles it is stated at the gates only. One lemma shows that the public test of a stage
  is not empty in this order: `stageOkAt_firstAt_search_coin` exhibits a stage of one search and
  one sample that sends before the search and ends in order. It is one run of one stage, not a
  bound.
* The framer that lists the Rust's absorbs (labels, headers, values the verifier computes) is
  not written. The theorems hold for any short framers, so they do not depend on it, but no
  statement says that a particular framer is the Rust's.

## The stop rule is read where the message is sent

Suppose the prover sends its message at the first round of a search, and the stage reads the
stop rule of the game only at the gate of the `coin` step after the search, as `stopWith`
does. Take the schedule `coin`, `work`, `coin` and a game that stops after its first block.
The stage does not learn this until the gate of the second `coin` step, so it runs the
search. The prover has then sent a message that no view of the game contains, because the
game sends one message per block that it reads. A public test that looks at the gates
accepts this run, and the equation between the view with searches and the view of the game
(`weaveProverAt₃_view`) fails on it.

So the model has one parameter `due` for both: the stage reads the stop rule at the rounds at
which the prover sends (`stopWithAt`). This is what makes the order of the Rust work.

The public test `stageOkAt` has one more conjunct: it rejects a stage that ended with a
message sent whose block of the game was not read (`pendOf`). At the gates and in the order
`firstAt` this conjunct rejects nothing that the rest of the test accepts
(`stageOkAt_gateAt`, `stageOkAt_firstAt`). It matters for other choices of the due rounds,
such as `stepAt`, where a stage can be inside a step with its message sent.

## `Matches` is still unproved, and still false

`MatchesPublication` is proved for no prover. The order of message and search is one difference
between the model and the Rust transcript, and it is removed in the zero-knowledge statements of
the seven profiles and, at the key switch authorization, in the bound on the retry policy, the
release and the publication statements. `Matches` for the attempt of those publication
statements (`keySwitchKeyFirstUpperAttempt`) stays false for a byte prover that follows the
Rust, and the statement stays false for the model at the other profiles too, until these other
differences are removed:

* **Pallas round challenges.** The Rust derives a round challenge of the Pallas gate from a
  sample of 16 bytes, and the model of the pinned endpoints from one of 64 bytes. A second
  decoder has the reading of the Rust. Ten statements at it end at a named model or profile: the
  table model in both orders of message and search, the Recovery key with the Pallas side
  modelled, and the seven measured profiles in the order of the Rust, as success-only zero
  knowledge. The retry policy at the key switch authorization is bounded at it too, and the
  release and the publication statements of that key in the order of the Rust are at it. The
  completeness, the release theorems and the composed theorems of the other profiles are stated
  with 64 bytes. The [note on the round challenge](gate-round-challenge.md) has the details.
  Measured on two captures: 11 samples for KS and 15 for JS2.
* **Digest handed to the ring switch.** The Rust absorbs the digest of the reduction transcript
  into the ring-switch transcript, and the model absorbs nothing of that chain there. In the
  model the place is the header after the root of the ring-switch chain, the parameter `hdr` of
  the key games, which is a function of the chain, the messages and the blocks and cannot be a
  value of the hash. Not measured: the string falls in that header, which the model leaves free,
  so a comparison of lengths does not show it.
* **Context sample.** The Rust takes a fresh sample after trace packing for the context of
  the opening, and the model of the statements above reuses a block of trace packing. Measured
  on two captures: the sample of 32 bytes is the last event of the ring-switch chain. At the
  key switch authorization in the order of the Rust the games have that sample now: the
  statements are restated for a first stage with spare blocks, blocks of the game that no coin
  of the designed prover reads (the names with `Spare`), with the same bounds, and at the
  record `Recovery.keySwitchContext` ([KeySwitchContext](../KeySwitchContext.lean)) the
  ring-switch chain ends with a sample of 32 bytes whose bytes the opening chain absorbs as
  its context (`keySwitchKey_rustContext_publication_finite_security_of_satisfies`,
  [ComposedRustContext](../../TraceRefinement/Internal/ComposedRustContext.lean)). The sample
  is read from `pcs/mod.rs:719-723`, called at `:445`, at common `2aba31a01`; the instance
  `rust-context` of the layout measurement matches it on four captures. No theorem says that
  the prover of the Rust samples there, and that the spare block is the block of the new
  site is by the order of two lists. The statements with `Enc` are kept as they are. At the
  other profiles, and for IronwoodJoinSplit, no statement has this form.
* **Prime sampling.** The Rust samples primes in a loop that tests each candidate and absorbs
  the accepted ones, and the model takes three samples without a test. Measured on two
  captures: 26 samples for KS and 28 for JS2, and 25 and 83 on a second pair.
* **Fp64 sampling.** The Rust samples an Fp64 element by rejection, and the model decodes one
  sample. Not measured: no capture has a rejection, and none is expected to.
* **Framing of the first opening.** The Rust absorbs the opened rows of the first opening as
  one string and the siblings as another, and the model of the statements above absorbs one
  string per element (`plainOpeningEntries`). Measured on two captures. At the key switch
  authorization in the order of the Rust this difference is a parameter now: the games, the
  zero-knowledge statement, the bound on the retry policy, the release and the publication
  statements are stated for any entries `enc` of the first opening with short strings (the
  names with `Enc`), with the same bounds, and the statements above are the case
  `plainOpeningEntries`. `rustOpeningEntries` is the framing of the Rust, read from
  `pcs/beep/mod.rs:1001` and `:1607` at common `2b8f971e4`; no theorem says that the prover
  of the Rust absorbs it. At `rustOpeningEntries` the two strings of the run are matched by
  the instance `rust-opening` of the layout measurement, as strings of a multiple of 16 and of
  32 bytes. At the other profiles, and for IronwoodJoinSplit, no statement has this form.
* **Absorbs that are not messages of the prover.** The Rust absorbs labels, headers and
  values that the verifier computes in the middle of a chain. At the four instances of the
  measurement with places these strings fall in places that the model leaves free, and the
  report lists their lengths. At the key switch authorization the lengths are now written
  down: `Framer.cuts` ([FramerCuts](../FramerCuts.lean)) is the framer that cuts the message
  of a step into strings of the lengths of a table, short for every table, and the
  publication statements are stated at the framers `LayoutReplay.ksCuts₁`, `ksCuts₂`,
  `ksCuts₃` of the measured lengths
  (`keySwitchKey_rustStrings_publication_finite_security_of_satisfies`,
  [ComposedRustStrings](../../TraceRefinement/Internal/ComposedRustStrings.lean)). At the
  instance `rust` of the measurement, which has these framers and headers of the measured
  lengths, no event falls in a place. The difference is narrowed and not removed:
  - the lengths are read from captures, not from the source of the Rust, and what each
    string is (a label, a value of the key, a part of a message) is not recorded;
  - a framer cuts the message of its step. Nothing gives a serialisation `ser` with which
    the message of the model prover at a step is the concatenation of the strings of the
    Rust there, and a framer cannot absorb a string that depends on earlier messages;
  - the headers stay parameters of the statements: the strings that a chain absorbs before
    its first sample are in the shape by their lengths, and no header with the bytes of the
    Rust is written;
  - the counts and the lengths depend on the key: those of IronwoodJoinSplit with two inputs
    are in `js2Strings`, and no statement is at them.

The differences are read from both sources at common `a71b2fe4`, and the round challenge of
the Pallas gate at `2b8f971e4`. The [note on the layout replay](layout-replay.md) has the
measurement: the layout of the endpoints is evaluated and aligned with the events of captured
proofs of KS and JS2, by kinds and lengths. Outside the differences above it found none that a
comparison of lengths can see: with the order of the Rust and the second decoder, every other
fixed string and sample of the model has an event of the run of the same kind and length, in
order. The strings that the model leaves free are not compared, so the list is not known to be
complete. The measurement also found a difference that was on no list: four of the five domain
labels of `Context.label` were older than those of the Rust. The labels are now the Rust's,
and the checker mode of the measurement compares them exactly. The order of message and search
is measured too, as 673 and 885 strings before a search. None of this is a theorem.
