# The message before the search

The Rust prover absorbs a message into the transcript, then searches for the nonce of a proof
of work, then samples the challenge. The model of the pinned theorems absorbs the message
after the search, in the step that samples. So the digest that a search hashes differs between
the two. This is one of the differences that make `Matches` false for the model
([What is not proved](../PLAN.md#what-is-not-proved)). This note says what the library now
proves about the Rust's order, and what it does not.

## Two parameters

A stage of the transcript is a list of steps. A `coin` step samples blocks of the game; a
`work` step is a search. The model has two choices to make per step, and each is now a
parameter.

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
The two cannot be separated; [the finding below](#the-stop-rule-moves-with-the-message) says
why. The hypotheses on `due` are `DueLaws`: a due round is a round of a schedule that has not
stopped, and every block of the game is read at a due round or after one. The split of the
tape, the interactive statement with searches and the Fiat–Shamir bound are proved once, for
any `due` with these laws (the declarations with the suffix `At`).

## What the pinned endpoints use

Every endpoint that existed before this work is the instance at the gates. Its framer is
`Framer.atCoin`: the message is absorbed at the first round of a `coin` step and nothing at a
search. Its due rounds are `gateAt`: the prover sends at that same round. The definitions
without the suffix (`weave`, `stageOk`, `stopWith`, `weaveProver₃`, `weaveRules`, `workGood`)
keep their text, lemmas named `…_gateAt` say that the general definitions at `gateAt` are
these, and the theorems about them are now corollaries of the general ones. No statement of
an endpoint changed.

## What holds in the order of the Rust

The order of the Rust is the pair `firstAt` and `Framer.atFirst`
([SearchTapeDue](../SearchTapeDue.lean), [WorkChainsFirst](../WorkChainsFirst.lean)). A round
is due under `firstAt` if the stage has not stopped, a `coin` step is left, and the stage has
read nothing yet or its last block was a block of the game. So there is one due round between
two blocks of the game, before any search between them. `L.atFirst f₁ f₂ f₃` is the layout
`L` whose framers absorb what `f₁`, `f₂`, `f₃` give at exactly those rounds
(`frameAt_atFirst`). Proved there, with the bounds of the order at the gates and no new
hypothesis:

* the shape of the prover with searches (`openShape_weaveAt`, `openShape_plain_weaveAt`);
* the interactive statement with searches and its Fiat–Shamir bound
  (`blake2s_atFirst_weave_seeded_open_run_forget_error_bound` and its `plain` version);
* the endpoint of the table model with retries
  (`Recovery.recovery_model_rom_atFirst_work_run_successOnly_finite_security`,
  [RecoveryRomFirstWork](../RecoveryRomFirstWork.lean)).

A third instance, `stepAt`, makes every step between two blocks of the game a due round. It
is for a message that the transcript absorbs in pieces over several steps. No endpoint uses
it yet.

## What does not hold there yet

* The endpoints above the table model are stated at the gates only: the Pallas endpoints, the
  key endpoints, the endpoints through the Rust decoder, the seven profiles, the release
  theorems and the composed theorems. Moving one is a change of its statement (the prover,
  the stop rules, the public test, the simulator and the layout each take the `At` form) and
  a replay of its proof with the general lemma. It has not been done for any of them.
* Completeness. The bounds on the probability that a stage with searches ends in order
  ([SearchTapeComplete](../SearchTapeComplete.lean)) are proved at the gates only. The
  theorems in the order of the Rust are success-only.
* The framer that lists the Rust's absorbs (labels, headers, values the verifier computes) is
  not written. The theorems hold for any short framers, so they do not depend on it, but no
  statement says that a particular framer is the Rust's.

## The stop rule moves with the message

An earlier sketch of this work moved only the message: the prover would send it at the first
round of the search, and the stage would still read the stop rule of the game at the gate of
the `coin` step, as `stopWith` does. The argument was that the view of the game already holds
the message that is sent early. That is false after the game has stopped. Take the schedule
`coin`, `work`, `coin` and a game that stops after its first block. The stage does not know
this until the gate of the second `coin` step, so it runs the search. A prover that sends at
the first round of the search has then sent a message that no view of the game contains,
because the game sends one message per block that it reads. The public test of the sketch
accepts this run, and the equation between the two views fails on it.

The repair is the parameter `due`. The stage reads the stop rule wherever the prover sends,
and the public test rejects a stage that ended with a message sent whose block of the game
was not read (`pendOf`). At the gates this test is the old one: a message is pending exactly
inside a `coin` step (`pendOf_gateAt`).

## `Matches` is still unproved, and still false

`MatchesPublication` is proved for no prover. This work removes one of the differences
between the model and the Rust transcript, in the model and below the profile endpoints only.
The statement stays false for the model until the others are removed too:

* the Rust derives a round challenge of the Pallas gate from a sample of 16 bytes, and the
  model from one of 64 bytes (M1);
* the Rust hands the digest of the reduction transcript to the ring switch, and the model
  absorbs nothing of that chain there (M2);
* the Rust takes a fresh context sample after trace packing (M3);
* the Rust samples primes in a loop that tests each candidate and absorbs the accepted ones,
  and the model takes three samples without a test (M5);
* the Rust samples an Fp64 element by rejection, and the model decodes one sample (M6);
* the Rust absorbs the opened rows of the first opening as one string and the siblings as
  another, and the model absorbs one string per element (M12).

The labels are those of the Lean docstrings, where the order of message and search is M4 and
the absorbs that are not messages of the prover are M7. The differences are read from both
sources at common `a71b2fe4`. None is a theorem.
