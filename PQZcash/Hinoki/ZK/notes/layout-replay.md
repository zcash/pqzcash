# The transcript layout of the model against a captured run

**Status (2027-01-02): MEASURED. Runs of a compiled function on four captures of the Rust
prover, two for KS and two for JS2. Nothing here is a theorem about a capture. The comparison
is of kinds and lengths in order, and of bytes for the first root and for the string in the
role of the context alone. About two fifths of the events fall in places that the model
leaves free and are not compared: 39 % for KS and 43 % for JS2 at `first-upper`, and between
12 % and 56 % of a chain. At the instance `rust` no event falls in a place, with lengths that
are themselves read from captures and not derived from the source of the Rust. At the instance
`rust-context` the context sample of the ring switch is a sample of the model too, and the
events of the run alone are those of prime sampling. Agreement is not `MatchesPublication`.
Not reviewed.**

The [note on the message before the search](message-before-search.md) lists the differences
between the transcript of the model and that of the Rust. That list was made by reading the
two sources. This note measures it: the layout of the pinned key endpoints, and three
variants of it, are evaluated, and the result is aligned with the events that the recorder of
the Rust writes for a proof. One of the variants, `first-upper` of the key switch, is the
layout of an endpoint at that key.

## What is compared

**The shape of the model.** `LayoutReplay.shape` ([LayoutReplay](../LayoutReplay.lean))
evaluates a layout `WorkChainLayout` and writes, for each of the five chains, the list of
what the chain hashes: an absorbed string with its length, a sample with its length, or a
place. Its contents come from these definitions of the library:

* the layout `Recovery.keyWorkChains` at the geometry, the caps of the position loops and
  the sites of a profile. For the instance `pinned` this is the term in the endpoints of the
  keys (`ksPinned_layout`, `js2Pinned_layout`): `Geometry.keySwitch`, caps `128`, and
  `keySwitchKeySites`; `Geometry.joinSplit2`, caps `64`, and `joinSplit2Sites`. The sites are
  `StepSites.ofProfile`, that is `chainSites` of `labelSites` and the step lists of the
  profile (`stepSites_labelSites`);
* the steps of a stage, which are the run `crunH` of the chain machine on the schedule of the
  layout (`trace_fst`, `trace₁_entries`, `trace₂_entries`, `trace₃_entries`), so the order of
  framer, search and sample within a step is the one of `cstepH`;
* the headers `pre` and `post` of the layout, and the entries of the first opening
  (`plainOpeningEntries`, without salts, as in `WorkChainLayout.plainRules` of the key games).

The four instances are `pinned` (the framers `Framer.atCoin` and the sites `labelSites`),
`first` (the layout under `WorkChainLayout.atFirst`, the order of the Rust), `upper` (the sites
`labelSitesUpper`, with the round challenge of the Pallas gate read from 16 bytes) and
`first-upper` (both). **Two of them are layouts of endpoints at a key, for both circuits:
`pinned` and `first-upper`.** The second is `Recovery.keyFirstChains` at the sites
`keySwitchKeyUpperSites` (`ksFirstUpper_layout`) and `joinSplit2UpperSites`
(`js2FirstUpper_layout`), the layouts of
`keySwitchKey_firstUpper_profile_rom_chk_finite_security`
([KeyRomFirstUpper](../KeyRomFirstUpper.lean)) and
`joinSplit2_firstUpper_profile_rom_chk_finite_security`
([KeyRomFirstUpperProfiles](../KeyRomFirstUpperProfiles.lean)): zero knowledge at the profile
with the message before the search and the short round challenge, within `1 / 2 ^ 152` and
`1 / 2 ^ 149`. No endpoint at a profile is stated at `first` or `upper` of either circuit. The
other five profiles stated in that order have no capture and no shape. Every instance has the
first opening without salts, as the key games have it.

**A fifth instance, `rust-opening`, is `first-upper` with the first opening in the framing of
the Rust** (`LayoutReplay.rustOpeningShape`): the entries of the first opening are
`rustOpeningEntries` ([Blake2sPlainOpen](../Blake2sPlainOpen.lean)), the opened rows as one
string and then the siblings as one, where the other four have `plainOpeningEntries`, one
string for each field element and each sibling. Its shape is that of `first-upper` outside the
lines of the first opening: two lemmas say that the items of `first-upper` are those of
`firstChains`, `lastHead`, the entries of the opening and `lastTail` (`chains_eq_firstChains`,
`lastItems_eq_head_tail`), and that `renderRust` writes the rest as `render` does is by
reading, and by the two shape files, which differ in those lines alone. For KS it is the shape
of the statements of the key switch authorization at `rustOpeningEntries`
(`keySwitchKey_rustOpening_publication_finite_security_of_satisfies` and the form at the exact
check). This too is by reading: no lemma ties a shape to a game. Its layout is that of
`ksFirstUpper_layout`, and the lines of its first opening are written from
`rustOpeningEntries` by the replay. No statement for any entries is proved for JS2.

**A sixth instance, `rust`, has no place** (`LayoutReplay.rustShape`). It is `rust-opening`
with headers and framers that give every string a length: the headers are strings of zero
bytes of the lengths of a table `Strings` of the circuit (`ksStrings`, `js2Strings`), and the
framers are `Framer.cuts` ([FramerCuts](../FramerCuts.lean)) of the lengths of that table for
each step (`Instance.cutLayout`). **The lengths are read from captures**, not from the source
of the Rust: for each place of `first-upper`, the lengths of the strings that fell in it on
the capture of case 1 on tape 1. The section "The instance `rust`" below says what agreement
with this shape shows. For KS the framers are `ksCuts₁`, `ksCuts₂`, `ksCuts₃`, and the
publication statements at them are
`keySwitchKey_rustStrings_publication_finite_security_of_satisfies` and the form at the exact
check ([ComposedRustStrings](../../TraceRefinement/Internal/ComposedRustStrings.lean)). A
listed difference that the library removes gets an instance of its own, and this one stays,
so that its lines can be measured again.

**A seventh instance, `rust-context`, has the context sample of the ring switch**
(`LayoutReplay.rustContextShape`, [LayoutReplayContext](../LayoutReplayContext.lean)). It is
`rust` at sites with one more site, a sample of 32 bytes at the end of the ring-switch chain,
and a table of the framer of the first stage with one more entry, with no string
(`Instance.contextSites`, `contextCuts₁`, `contextLayout`). The Rust samples there the context
that the opening absorbs (`pcs/mod.rs:719-723`, called at `:445`, and absorbed at
`pcs/beep/mod.rs:1345`, at common `2aba31a01`). In the model the opening chain absorbs
`linkContext`, the first 32 bytes of the last block before its first step, which at these
sites is the block of that sample. For KS the sites are `Recovery.keySwitchKeyContextSites`
(`ksContext_sites`), the layout is `Recovery.keyFirstChains` at them and at the framers
`ksContextCuts₁`, `ksCuts₂`, `ksCuts₃` (`ksRustContext_layout`), and the publication
statements at them are
`keySwitchKey_rustContext_publication_finite_security_of_satisfies` and the form at the exact
check ([ComposedRustContext](../../TraceRefinement/Internal/ComposedRustContext.lean)), by
reading again. For JS2 the shape is evaluated in the same way and no statement is at it.

Three parts of a shape are the replay's own and not terms of the library: the list of the
five chains and their order, the blocks of the tape that each chain of the first stage is
given (the cut of the next chain), and the step from which a position loop is optional. The
assembly of a chain from its header and its steps is written in the replay too. Two
definitions of it are the replay's own: `headerEntries`, the header of a chain around a root
of 32 bytes, and `steps₃`, the steps of the third stage. Three lemmas say that the tokens of
a chain are those of `headerEntries` followed by the steps `steps₁`, or by `tail₃E` and
`steps₃` (`headerItems_tok`, `chainItems_tok`, `lastItems_tok`). None of them mentions a
query. That these are the header and the steps from which the queries `q₁` and `q₃E` of the
layout are built is by reading the definitions of the two. A query also hashes the strings
of the framer for its own round, and the entry of a sample is added after the query that
asks for it, so the last sample of a chain is in no query of that chain.

**What the theorems leave free.** The statements hold for every statement string, head,
header, framing and message of the prover. The shape is evaluated with each of these empty,
and an absorbed entry of length zero is written as a *place*: a position where the model
allows any list of strings. The fixed tokens are the two roots, the context of 32 bytes
(`linkContext`), the nonce of a search, the seed of a circuit search, the samples, and the
entries of the first opening. The steps of the position loops are *optional*: the model
stops such a loop when the positions are found, and the shape has the loop up to its cap.

**The events of the run.** The recorder writes each absorb and each sample of the prover and
of the verifier with its bytes (the format is in the
[trace README](../../TraceRefinement/README.md)). `Layout.report`
([Check/Layout](../../TraceRefinement/Check/Layout.lean)) splits the recording into its
transcripts, aligns each transcript of the prover with a chain of the shape, and counts.

**The alignment.** It is computed by dynamic programming to have the least total weight of
differences. Every difference that the report counts has a positive weight, so no other
assignment has fewer differences by weight. Which events carry the differences is not unique:
in a run of equal events another alignment of the same weight exists. No theorem says that
the function finds the least weight. Four rules matter for reading a report:

* A place takes any number of absorbed strings at no weight, and **what falls in a place is
  not compared at all**: not its lengths, not its order, not whether it is there.
* Two absorbed strings of different lengths are never matched, and a sample is matched to a
  sample.
* The entries of the first opening are repeated tokens: each stands for one or more strings
  of its length. A repeated token that takes no string is a difference, with the weight of a
  fixed token that the run does not have.
* At the instances `rust-opening` and `rust` the two entries of the first opening are tokens
  of the mode `*`: one
  string whose length is a positive multiple of the length of one element, 16 bytes for the
  rows and 32 for the siblings. The number of elements in the string is not compared, and a
  string of another length is not matched. The report counts such a string with the elements
  of the opening.
* A fixed token is matched **by value** where the event stream has a source for the value,
  and by kind and length otherwise. There are two sources. The first root is the first string
  of the first transcript, as the trace specification reads it (`readBinding`); each of the
  five chains has a token for it. The context of a chain is the last sample of an earlier
  transcript: of the circuit transcript for the reduction and the ring switch, of the ring
  switch for the opening. So 8 tokens of a shape are matched by their bytes. One of the 8
  says nothing: in the first transcript the root is compared with itself. The other 7 carry
  information.
  **For the opening the source is the value of the Rust and not that of the model.** The
  context of the opening in the model is `linkContext` of the blocks before it: 32 bytes of
  the block of the last sample of the model's ring-switch chain, which is the 16-byte sample
  of trace packing. The source used here is the sample of 32 bytes that ends the ring-switch
  transcript of the run, and the model does not have that sample (row "Context sample"
  below). So for the opening the match finds the string that has the role of the context in
  the run. It is not agreement with the value that the model hashes there. For the reduction
  and the ring switch the token of the model has the meaning of the source: the model's
  circuit chain ends with a sample of 32 bytes for the context.
  Every other fixed token (a nonce, the second root, a sample) is matched by kind and length
  alone, and the report counts the two sorts apart. The capture could identify two of these:
  `run/wire` has the second root and the nonces. The checker reads `run/events` alone in this
  mode, so they are matched by length.

## How to run it

The checker imports no Mathlib, and the model does. So the comparison has two steps, with a
text file between them:

```sh
lake build PQZcash.Hinoki.ZK.LayoutReplayContext hinoki-check
lake env lean --run scripts/hinoki_layout_shape.lean ks first-upper > ks.shape
.lake/build/bin/hinoki-check layout --key "$d/ks" --run "$d/ks" --shape ks.shape
```

The instance is `pinned`, `first`, `upper`, `first-upper`, `rust-opening`, `rust`,
`rust-context`, `first-upper-point`, `first-upper-point-rows` or
`first-upper-point-rows-digest` (the last three at the profile with the layers of the product
trees checked at one point, the last two with the first opening as one string of rows, as the
Rust frames it after #1511, and the last with a digest round at the end of the reduction
chain; see the last part of the results).

The mode prints a report and a last line of `key=value` words that begins with `LAYOUT`. In
that line `fixed` counts the events matched to a fixed token, `by_value` those of them
matched by their bytes, and `in_places` the events that are not compared. It
exits with `0` whatever the differences of kinds and lengths. It exits with `1` for a file
that it cannot read, for a shape for another circuit, for a run that does not have the eleven
transcripts of a shape of five chains, and for a domain label of the run that is not the
label of the model. It is not part of `hinoki-check bundle` and the trace script
does not call it.

## Results

The captures are proofs of the synthetic case 1 on tape 1, recorded at adapter `808eeca87`
of the Rust repository; the recorder at the later pin `2aba31a01` writes the same bytes. The prover's part of the recording has 1972 events for KS and 2300
for JS2. Event numbers count every frame of `run/events` from zero.

| Chain | KS `pinned` | KS `first-upper` | JS2 `pinned` | JS2 `first-upper` |
|---|---|---|---|---|
| Witness binding (6 and 6 events) | no difference | no difference | no difference | no difference |
| Circuit proof (254 and 389) | 66 run only, 11 lengths; first at event 41 | no difference | 164 run only, 15 lengths; first at 46 | no difference |
| Reduction (1133 and 1348) | 533 run only; first at 276 | 23 run only, all at 276 to 299 | 637 run only; first at 412 | 25 run only, all at 412 to 437 |
| Ring switch (329 and 357) | 82 run only; first at 1425 | 1 run only: the last event, 1725 | 94 run only; first at 1779 | 1 run only: the last event, 2103 |
| Opening (250 and 200) | 18 run only, 2 tokens of the model alone; first at 1756 | 2 tokens of the model alone, at 1861 | 18 run only, 2 of the model alone; first at 2134 | 2 of the model alone, at 2216 |
| All five | 699 run only, 11 lengths, 2 model only, in 342 stretches | 24 run only, 2 model only, in 4 stretches | 913 run only, 15 lengths, 2 model only, in 405 stretches | 26 run only, 2 model only, in 4 stretches |

"Run only" is an event that no token of the model is matched to; "lengths" is a sample
matched to a sample of another length.

### Where the two agree, and how much of it is compared

At `first-upper` every fixed token of the model outside the first opening is matched, in
order, by an event of the same kind and length. The other events fall in places and are not
compared. Both numbers, for each chain:

| Chain | KS matched (by value) | KS not compared | JS2 matched (by value) | JS2 not compared |
|---|---|---|---|---|
| Witness binding | 3 (1) | 3 | 3 (1) | 3 |
| Circuit proof | 140 (1) | 114 | 170 (1) | 219 |
| Reduction | 585 (2) | 525 | 695 (2) | 628 |
| Ring switch | 237 (2) | 91 | 252 (2) | 104 |
| Opening | 220 (2) | 30 | 170 (2) | 30 |
| All five | 1185 (8) | 763 | 1290 (8) | 984 |

As shares of the events of a chain, the strings that are not compared are 50, 45, 46, 28 and
12 % for KS and 50, 56, 47, 29 and 15 % for JS2, in the order of the table. Over the five
chains they are 39 % of 1972 and 43 % of 2300. Of the 8 matches by value, 7 carry
information: the root of the first chain is compared with itself.

So "no difference" in the circuit chain means this: its 140 fixed tokens (each search as a
sample of 32 bytes and a nonce of 8, each round challenge of the Pallas gate as one sample of
16 bytes, the other samples, the root) are matched in order, and its 114 other events are
strings in places. It does not mean that the chain agrees event for event. The events that
are not compared include strings that are listed differences: the digest handed to the ring
switch (event 1404 for KS) and, at `first-upper`, the two strings of the first opening. At
the instance `rust` the digest is not in a place: it is matched, by its length alone, to a
header token of 32 zero bytes. The difference is not removed by that.

What the matched tokens show:

* the number and the order of the searches and the samples of every chain, and the length of
  each sample. In the reduction this covers the number of rounds at each depth of the GKR
  product and the place of the samples for the children and the join; it holds from the end
  of prime sampling to the last event of the chain, 580 and 690 fixed tokens. The chain has
  585 and 695: the context, the root and the three prime samples of the model come before;
* the ring-switch chain up to its last event, which the model does not have;
* the first root in each of the five chains, by its bytes, and the context of the reduction
  and of the ring switch, by its bytes. In the circuit chain the root is event 23 for KS,
  after 15 strings, and event 24 for JS2, after 16; 4 strings follow it before the first
  search. In the first chain the match of the root says nothing;
* where the run absorbs the context of the opening: event 1732 for KS and 2110 for JS2, after
  four strings that follow the root. The string is found by the bytes of the run's own
  context sample (event 1725, 2103), which the model does not have. This shows the place of
  the context and not that its value is the model's;
* the position loops: the run samples 55 and 32 positions for KS, where the model has a loop
  of at most 128 steps twice, and 32 and 25 for JS2, with caps of 64;
* the transcript of the witness binding that the prover replays inside the opening has the
  label and the bytes of the first transcript, and the five transcripts of the verifier have
  the labels and the bytes of those of the prover.

### The differences, measured

| Difference | Instance | KS | JS2 |
|---|---|---|---|
| Message before the search | `pinned`, `upper` | 673 absorbed strings before a search where the model has them after it; first at event 41 | 885; first at 46 |
| Pallas round challenges | `pinned`, `first` | 11 samples: model 64 bytes, run 16; events 47 to 97 | 15 samples; events 55 to 167 |
| Prime sampling | all four | the run has 26 samples of 8 bytes at events 272 to 299, and an absorbed string of 8 bytes after three of them; the model has 3 samples | 28 samples at events 408 to 437 |
| Context sample | all four | a sample of 32 bytes ends the ring-switch chain, event 1725; the model has none | event 2103 |
| Framing of the first opening | all four | the run absorbs two strings, of 13824 and 11424 bytes, events 1861 and 1862; the model has a string of 16 bytes and one of 32 for each element | 8192 and 12416 bytes, events 2216 and 2217 |

The five are on the list of the note. The counts of the first row are the events of
the run alone at `pinned`, less those of prime sampling, the context sample and the two
strings of the first opening. The instance `upper` removes the second row and nothing else, and the instance `first`
removes the first row and nothing else. In an earlier measurement the instances in the order
of the Rust had the first opening with salts, as the table-model endpoints in that order have
it, and a third token of the model alone there; the key endpoint in that order is on the game
without salts at level 0, and the shapes now have the two tokens of `pinned`.

**The labels were a difference that was not on the list, and it is removed.** At the first
measurement the model's `Context.label` ([Blake2s](../Blake2s.lean)) had
`Halo2 BEEP witness binding v1`, `Halo2 BitZ Akita reduction v1`, `Halo2 BitZ ring switch v1`
and `Halo2 BEEP opening v1`, and the captures had `Halo2 BEEP witness binding v2`,
`Halo2 BitZ reduction v2`, `Halo2 BitZ ring switch v2` and `Halo2 BEEP opening v2`, as the Rust
source at common `a71b2fe4` and `2b8f971e4` has (`pcs/mod.rs:35-36`, `pcs/beep/mod.rs:43-44`).
`Context.label` now has the labels of the Rust. The theorems read a label through two facts
alone, that the labels of two contexts differ and that a label is short, and both are proved
again for the new strings; no count and no bound changes. The labels are compared as
strings, not by length: `Layout.labelDifferences` compares the label of every transcript of a
run with the label of the model for that chain, and `hinoki-check layout` fails if one
differs. A run has eleven transcripts: the five chains of the prover, the prover's replay of
the witness binding inside the opening, the four transcripts of the verifier for the chains
after the first, and the verifier's replay of the witness binding inside its opening. The two
replays are compared with the label of the first chain, and a run with another number of
transcripts is rejected, so that none goes unchecked. On the four captures all eleven
start-domain events have the label of the model, and a shape with the old labels is rejected.
An earlier version of the check left out the eleventh transcript, the verifier's replay, and
accepted a run with fewer or more transcripts; the statements above were then too strong.
Tested on altered copies of the two captures of case 1, against the shapes `pinned` and
`first-upper`: with one byte of the label of the eleventh transcript changed the mode exits
with `1` and names transcript 11; the same for the tenth; with the eleventh transcript removed
(ten transcripts) and with a twelfth added it exits with `1` and names the count.
Two of the labels are also equal, by a theorem, to the constants with which the trace checker
replays a capture (`label_witnessBinding`, `label_fp64Reduction`); the trace specification has
no named constant for the other three. The earlier BLAKE3 model (`Hinoki/Blake3.lean`) keeps a
table of its own with the earlier labels and is not compared with the Rust.

### What the comparison cannot see

* **Anything in a place.** The strings that fall in a place are not compared: a string can
  be missing, added or moved inside a place and no difference is reported. The totals
  `events` and `in_places` count the strings, so they move by one for a string that is added
  or removed. This covers 763 of the 1972 events of KS and 984 of the 2300 of JS2 at
  `first-upper`.
* **The order of strings of the same length.** Two absorbed strings of equal length that are
  not matched by value can be swapped and no count changes.
* **Where a position loop stops.** The loop of the model is optional from its first step, so
  a run with more or fewer samples there, up to the cap, gives no difference. At `first` and
  `first-upper` a place follows the first loop, and a string after that loop falls in it and
  is not compared. Nothing follows the second loop: a string after it is reported as an event
  of the run alone. An altered copy of the KS capture with a string of 5 bytes after the last
  sample has 25 events of the run alone at `first-upper`, where the capture has 24.
* **Digest handed to the ring switch.** The run absorbs a string of 32 bytes in the head of the
  ring-switch chain (event 1404 for KS, 1755 for JS2), after the strings that the reduction
  chain also starts with. It falls in the place of the header after the root (`post₁` of the
  layout, which the key games fill with their parameter `hdr`; it is not the `post` of the
  observer). A header of the model is a function of the chain, the messages and the blocks of
  the game, and the digest of the reduction chain is a value of the hash, so no header of the
  model is that string; the comparison does not show this. This is the picture at the
  instances with places, `rust-opening` included. At `rust` the header after the root has
  lengths (`ksStrings.post .ringSwitch`, whose sixth string has 32 bytes), so the digest is
  matched to a token of 32 bytes by kind and length, as any other header string. The model
  still has no step that asks for that digest, and the difference is not removed.
* **Absorbs that are not messages of the prover.** They fall in places too. The report lists
  what each place took. For KS: 15 strings before the root of the circuit chain and 4
  between it and the first search; a string of 45 bytes and three of 32 before the search of
  the first gate round; 7 strings after the root of the reduction chain and 7 after that of
  the ring switch; 34 bytes before the sample of the binding seed; 2048 bytes before the
  search of trace packing; three strings after the root of each binding transcript; in the
  opening, 4 strings between the root and the context and 8 between the context and the first
  search. A round of a sumcheck has two strings of 16 bytes, and one round of the ring-switch
  gate has three.
* **Fp64 sampling.** A rejection would add a sample of 16 bytes. None of the four captures
  has one. The modulus is `2⁶⁴ − 59`, so a rejection has probability about `2⁻⁵⁷` for each
  element and no capture is expected to show one.
* **Header samples.** The shape has no header sample (`n₀ = 0`). The run has none either: the
  two samples of the binding transcript are the two of the model.
* **What a place may hold.** The model's framer reads the steps left, the message at that
  round and the blocks so far, and the comparison does not test that the strings of the run
  are such a function.
* **The bytes of the other fixed tokens.** Apart from the 8 tokens matched by value, a fixed
  token and its event have the same kind and length and nothing more is tested: not that the
  8 bytes are the nonce of the model, nor that the string matched to the token of the second
  root is the second root. That string is event 1801 for KS and 2179 for JS2, the eighth
  string of 32 bytes of the opening transcript, the replay of the binding inside it not
  counted. Its bytes do occur in `run/wire` (at byte
  16970 for KS, 20840 for JS2), but the mode does not read that file.

### The instance `rust-opening`: the first opening in the framing of the Rust before #1511

The last lines of the reports at `first-upper` and at `rust-opening`, on the four captures (case 1 on
tape 1 and case 2 on tape 7 of each circuit). The words that are the same in all eight lines
are left out: `lengths=0`, `labels_differ=0`, `by_value=8`, and `same` for the two replays and
the verifier.

| Capture | Instance | events | fixed | in_places | elements | run_only | model_only | stretches | first_difference |
|---|---|---|---|---|---|---|---|---|---|
| KS, case 1 tape 1 | `first-upper` | 1972 | 1185 | 763 | 0 | 24 | 2 | 4 | 276 |
| | `rust-opening` | 1972 | 1185 | 761 | 2 | 24 | 0 | 3 | 276 |
| KS, case 2 tape 7 | `first-upper` | 1970 | 1184 | 763 | 0 | 23 | 2 | 5 | 275 |
| | `rust-opening` | 1970 | 1184 | 761 | 2 | 23 | 0 | 4 | 275 |
| JS2, case 1 tape 1 | `first-upper` | 2300 | 1290 | 984 | 0 | 26 | 2 | 4 | 412 |
| | `rust-opening` | 2300 | 1290 | 982 | 2 | 26 | 0 | 3 | 412 |
| JS2, case 2 tape 7 | `first-upper` | 2355 | 1290 | 984 | 0 | 81 | 2 | 5 | 411 |
| | `rust-opening` | 2355 | 1290 | 982 | 2 | 81 | 0 | 4 | 411 |

At `rust-opening` the two strings of the first opening (events 1861 and 1862 for KS on tape 1, of
13824 and 11424 bytes) are matched to the two tokens of the mode `*`, where at `first-upper`
they fell in a place and the two repeated tokens had no event. Nothing else moves: the opening
chain has no difference at `rust-opening`, and the events of the run alone are those of prime sampling
and the context sample, as before. What this shows is narrow. A string of 13824 bytes is a
multiple of 16, and one of 11424 a multiple of 32; that the first holds the opened rows and the
second the siblings, and how many of each, is not compared. The events that fall in places,
761 of 1972 for KS and 982 of 2300 for JS2, are still not compared at all.

The statements whose shape this is say nothing about the Rust either. They are the statements
of the key switch authorization in the order of the Rust for ANY entries `enc` of the first
opening with short strings (`WorkChainLayout.plainRulesEnc`; the names have `Enc`), from the
games up to the publication statements
([ComposedFirstUpper](../../TraceRefinement/Internal/ComposedFirstUpper.lean)), and the two
publication statements at `rustOpeningEntries` by name
(`keySwitchKey_rustOpening_publication_finite_security_of_satisfies` and the form at the exact
check), with the same
bounds as at `plainOpeningEntries`: the entries enter the proofs through one hypothesis alone,
that their strings are short (`henc`), so no count and no bound depends on them. The
statements without `Enc` are the case `plainOpeningEntries` and are proved from the general
ones. At `rustOpeningEntries` the model absorbs the two strings that the Rust absorbs at the
first opening before upstream #1511 (`pcs/beep/mod.rs:1001` and `:1607` at common
`2b8f971e4`; at `2e9acf38a` the siblings are not absorbed), by reading both sources and not by
a theorem, and for rows and siblings of fewer than `2 ^ 64` bytes each:
`rustOpeningEntries` cuts a longer string, and the Rust has no such cut.

### The instance `rust`: every string by its length

The last lines of the reports at `rust`, on the same four captures. `lengths=0`,
`labels_differ=0`, `by_value=8` and `same` for the two replays and the verifier, as above.

| Capture | events | fixed | in_places | elements | run_only | model_only | stretches | first_difference |
|---|---|---|---|---|---|---|---|---|
| KS, case 1 tape 1 | 1972 | 1946 | 0 | 2 | 24 | 0 | 3 | 275 |
| KS, case 2 tape 7 | 1970 | 1945 | 0 | 2 | 23 | 0 | 4 | 273 |
| JS2, case 1 tape 1 | 2300 | 2272 | 0 | 2 | 26 | 0 | 3 | 411 |
| JS2, case 2 tape 7 | 2355 | 2272 | 0 | 2 | 81 | 0 | 4 | 409 |

No event falls in a place: the 761 strings of KS and the 982 of JS2 that `rust-opening` does
not compare are fixed tokens here, each matched to an event of its kind and length, in order.
The events of the run alone are prime sampling and the context sample, as before. The first
difference is one or two events earlier: the three primes that the Rust absorbs when it
accepts them are tokens now, between the three samples of the model, so the second sample of
the model is matched to the candidate that follows the first accepted prime, and the
candidates after it that the Rust rejects are events of the run alone.

**What this agreement shows, and what it does not.** The lengths of the table were read from
the capture of case 1 on tape 1 of each circuit, so agreement with that capture is by
construction, apart from the regularity that the table assumes: a table has one list of
lengths for each kind of step (every round of a sumcheck of the compact proof has two strings
of 16 bytes, every search of the opening of a kind the same strings), and the capture has
225 such rounds for KS. Agreement with the second capture of each circuit, another case on
another tape, is not by construction: it says that the lengths and the counts did not move
with the statement, the witness and the tape on that run. It is one more run, not a proof
that they are fixed by the key.

It does not show what the strings are. A string of 32 bytes of the shape is matched to any
string of 32 bytes of the run at that place. Which of the strings are labels, which are
values of the key and which are parts of a message of the prover is not recorded in the
table, and the strings between the first root of a chain and its first sample or search are
all put in the header, by convention: a comparison of lengths cannot tell a header from the
strings of the first step. The shape is evaluated at headers of zero bytes and at empty
messages of the prover cut by the framer, so a length in it is that of a token, whatever its
bytes.

A framer `Framer.cuts` gives strings of the lengths of its table whatever the message is
(`cutTo`). A message with fewer bytes than the total of its step is filled with zero bytes,
and the bytes of a longer one after the last string are dropped; at a step with no length
the whole message is dropped. So the lengths of the shape do not depend on the message at
all, which is why the shape can be evaluated at empty messages, and the strings that the
model chain absorbs before a step are a cut of the message of the prover only when the
serialisation `ser` gives exactly the total length of that step (`flatten_cutTo`). With any
other serialisation the chain absorbs zeros, or a prefix of the message. The 8 bytes that
stand for an accepted prime are an example: the model has no message that holds a prime at
that step, so at these framers they are zero bytes unless `ser` puts them there.

What would show the table wrong: a capture in which the number of strings or one of their
lengths at a step of some kind differs from the table, which the report would give as a
difference of lengths or as events of one side alone at that step. Two captures of each
circuit do not. No lemma says that a table has as many entries as its schedule has steps:
`Framer.cuts` reads the entry by the number of steps left, and with a table of another
length the lengths would be read at other steps. That the tables here have the right length
is seen in the shape files alone.

It does not make the model's transcript that of the Rust. The statements at these framers
(`keySwitchKey_rustStrings_publication_finite_security_of_satisfies`) have the headers and the
serialisation `ser` of the messages as parameters. For the model chain to absorb the strings
of the Rust, the headers must be the strings of the Rust, and the message of the model prover
at each step must be the concatenation of the strings that the Rust absorbs before that step;
no such headers and no such serialisation are written, and a string of the Rust that is a
function of earlier messages and not a part of the message of its step cannot come from a
framer at all. The lengths of KS that no formula gives (`208`, `12016`, `320`, `848`, the
strings of the statement and of the Pallas side) are those of this key.

### The instance `rust-context`: the context sample of the ring switch

The last lines of the reports at `rust` and at `rust-context`, on the same four captures.
`in_places=0`, `elements=2`, `model_only=0`, `lengths=0`, `labels_differ=0`, `by_value=8` and
`same` for the two replays and the verifier at both.

| Capture | Instance | events | fixed | run_only | stretches | first_difference |
|---|---|---|---|---|---|---|
| KS, case 1 tape 1 | `rust` | 1972 | 1946 | 24 | 3 | 275 |
| | `rust-context` | 1972 | 1947 | 23 | 2 | 275 |
| KS, case 2 tape 7 | `rust` | 1970 | 1945 | 23 | 4 | 273 |
| | `rust-context` | 1970 | 1946 | 22 | 3 | 273 |
| JS2, case 1 tape 1 | `rust` | 2300 | 2272 | 26 | 3 | 411 |
| | `rust-context` | 2300 | 2273 | 25 | 2 | 411 |
| JS2, case 2 tape 7 | `rust` | 2355 | 2272 | 81 | 4 | 409 |
| | `rust-context` | 2355 | 2273 | 80 | 3 | 409 |

The shape file of `rust-context` is that of `rust` with one more line, `S 32`, at the end of
the ring-switch chain, and the shape files of the six other instances are byte for byte those
of the revision before. At `rust` the sample of 32 bytes that ends the ring switch (event 1725
of KS on tape 1) was an event of the run alone. At `rust-context` it is matched to that line,
and the ring-switch chain and the opening chain have no difference; the events of the run
alone are all in the reduction chain, in the two stretches of prime sampling (for KS on tape
1, 13 samples of 8 bytes from event 275 and 10 from event 290).

What this shows is one event on each capture. The token of the context in the opening chain
was matched by its bytes before as well (`by_value=8` at both instances): the checker takes
the bytes of the context from the last sample of the ring-switch transcript of the run, and
finds them in the header of the opening. Before, that sample was one that the model did not
have, so the match found the place of the context and not a value that the model hashes. Now
the model has a sample of that length at that place and its opening chain absorbs the first
32 bytes of the block of that sample (`linkContext`). That the two are the same block is the
model's definition; the comparison sees a sample of 32 bytes in one chain and a string with
its bytes in the next, and it does not compare the bytes of a sample of the model, which are
those of its own tape.

The statements at this shape are those with *spare blocks*
([KeySwitchContext](../KeySwitchContext.lean)). In the games the block of the new sample is a
block of the first stage that no coin of the designed prover reads: round 602 of the step
list, the round of the scalar of trace packing, squeezes two blocks, and the decoder reads the
first. That the second is the block of the new site is by the order of the two lists, and no
lemma says it.

### Two tests of the comparison

Two altered copies of the KS capture were compared, to see that the report moves when it
should.

* *The model's own framing of the first opening.* The two strings at events 1861 and 1862
  are replaced by 6 strings of 16 bytes and 7 of 32. At `pinned` and at `first-upper` the
  report then has 13 elements of the opening and no token of the model alone. The counts of
  the matched tokens (`fixed`, `by_value`, `lengths`) are those of the capture. The others
  move with the two strings that were replaced. The altered copy has 1983 events where the
  capture has 1972. At `pinned` the two strings were events of the run alone, which go from
  699 to 697, and the stretches from 342 to 341. At `first-upper` they were in a place: the
  strings in places go from 763 to 761, the events of the run alone stay 24, and the
  stretches go from 4 to 3. So the row "Framing of the first opening" is reported for
  the capture because of its two strings, and is not reported for a run that frames the
  opening as the model does.
* *The root removed.* The root of the circuit chain, event 23, is deleted. At `first-upper`
  the report then has a third token of the model alone, the first root by value, in the
  circuit chain. Before tokens were matched by value this test gave no difference.

### A second pair of captures

The same comparison on proofs of the synthetic case 2 on tape 7 gives the same rows, with
other numbers where the run depends on the tape: prime sampling has 25 samples for KS and 83
for JS2, and the first position loop of KS has 54 samples. The alignment of a loop of equal
samples is not unique, so the event numbers inside prime sampling say where the stretch is
and not which sample is the accepted one.

### At `2e9acf38a`: the layers checked at one point, and the first opening after #1511

Captures of case 1 on tape 1 recorded at common `2e9acf38a` (`hinoki-trace` of that pin), where
upstream has merged #1474 (the products checked at one point) and #1511 (the first opening
absorbs its rows alone: `Transcript::fields`, `pcs/beep/mod.rs:1143`, called at `:1849`; the
siblings and salts are on the wire only). The instance `first-upper-point` is `first-upper` at
the profile with the flag `Profile.pointwise`; `first-upper-point-rows` is that with the first
opening written from `rustRowsOpeningEntries`, one line for one string of rows. Neither has the
context sample. `lengths=0`, `labels_differ=0`, `by_value=8` and `same` for the two replays and
the verifier at all four.

| Capture | Instance | events | fixed | in_places | elements | run_only | model_only | stretches | first_difference |
|---|---|---|---|---|---|---|---|---|---|
| KS | `first-upper-point` | 1923 | 1114 | 734 | 0 | 75 | 2 | 5 | 275 |
| | `first-upper-point-rows` | 1923 | 1114 | 733 | 1 | 75 | 0 | 4 | 275 |
| JS2 | `first-upper-point` | 2201 | 1202 | 941 | 0 | 58 | 10 | 6 | 213 |
| | `first-upper-point-rows` | 2201 | 1202 | 940 | 1 | 58 | 8 | 5 | 213 |

At `first-upper-point` the two tokens of the first opening, one or more strings of 16 and of 32
bytes, have no event: the Rust absorbs one string of rows, which falls in a place, and no
siblings. At `first-upper-point-rows` that string is matched to the one line of the opening,
and at KS the opening chain has no difference. The events of the KS run alone are 74 samples
of 8 bytes of prime sampling in the reduction chain and the context sample at the end of the
ring switch, which these shapes do not have. At JS2 the 8 tokens of the model alone that
remain are those of the Pallas product sumcheck, which the Rust at this pin has replaced by a
check at one point and the hybrid profile keeps. What this shows is as narrow as at
`rust-opening`: one string of a multiple of 16 bytes, on one capture of each circuit.

The instance `first-upper-point-rows-digest` is `first-upper-point-rows` with a digest round at
the end of the reduction chain, the sites `keySwitchKeyPointDigestSites` of
[PointKeysRomDigest](../PointKeysRomDigest.lean) without the context sample. Its shape has two
more lines than `first-upper-point-rows`, a place and a sample of 32 bytes, and is otherwise
the same file. **No capture shows the round.** The Rust takes the digest with
`Transcript::digest`, which feeds the hash nothing, and the recorder writes no event for it;
the 32 bytes are in `run/events` only as the string that the ring-switch chain absorbs in its
head, which falls in a place here. So the sample line of the round has no event. The
comparison does not report it as a token of the model alone: a sample of another length weighs
3 and an event of the run alone 40, so the alignment of least weight pairs eight samples of
16 bytes of the model with samples of 8 bytes of prime sampling, and the line of the digest
with a sample of 16 bytes of the run. On the KS
capture: `fixed=1106`, `in_places=733`, `elements=1`, `run_only=74`, `model_only=0`,
`lengths=9`, `stretches=6`, where `first-upper-point-rows` has `fixed=1114`, `run_only=75`,
`lengths=0`, `stretches=4`. The nine changes of length are that pairing and no difference of
the transcripts: the other four chains have the lines of `first-upper-point-rows`. What the
instance shows is that the shape with the round is the shape without it plus those two lines.

## What agreement means

Agreement says that, on these captures, the Rust takes the samples and the searches that the
evaluated layout has, with the same lengths and in the same order, absorbs the first root where
the layout has it, and absorbs a context where the layout has one. For the reduction and the
ring switch that context is the sample that the model has. For the opening it is a sample of the
run that the model does not have, so only its place agrees, at every instance but
`rust-context`, where the model has that sample. About the strings in the places it says
nothing. It is evidence that the site tables, the step lists and the schedule of the model
describe the samples and the searches of the Rust outside the listed differences. It does not
say that a framer and headers exist with which the model's transcript is that of the Rust, and
it is not a step of a proof of `MatchesPublication`: that statement is about bytes, for every
tape, and the measurement is about lengths, on four.

One publication statement has a measured shape as its model transcript. At key switch
authorization, `keySwitchKey_firstUpper_publication_finite_security_of_satisfies` and the form
at the exact check
([ComposedFirstUpper](../../TraceRefinement/Internal/ComposedFirstUpper.lean)) are stated for
the games whose layout is the shape `first-upper` of KS (`ksFirstUpper_layout`). Their
hypothesis `Matches` is not supported by this measurement, for the reasons of this section, and
it is still false for a byte prover that follows the Rust, by the differences that remain at
this shape: the three of the table above (prime sampling, the context sample, the framing of the
first opening) and those that the comparison cannot see (the digest handed to the ring switch,
the absorbs that are not messages, Fp64 sampling). The statements at `rustOpeningEntries`,
`keySwitchKey_rustOpening_publication_finite_security_of_satisfies` and the form at the exact
check, have the shape `rust-opening` of KS, by reading and by no lemma. There the framing of
the first opening is no longer a difference; the other five remain, and the search caps are
the model's, so `Matches` is still false for a byte prover that follows the Rust there too.
The statements at the framers of the measured lengths,
`keySwitchKey_rustStrings_publication_finite_security_of_satisfies` and the form at the exact
check, have the shape `rust` of KS at headers of the measured lengths, by reading again. There
the absorbs that are not messages agree with four captures by kind and length, which narrows
that difference and does not remove it (section "The instance `rust`"), and prime sampling,
the context sample, the digest handed to the ring switch and Fp64 sampling remain. The
statements at the record of the context sample,
`keySwitchKey_rustContext_publication_finite_security_of_satisfies` and the form at the exact
check ([ComposedRustContext](../../TraceRefinement/Internal/ComposedRustContext.lean)), have
the shape `rust-context` of KS, by reading. There the model has the context sample, and prime
sampling, the digest handed to the ring switch and Fp64 sampling remain, with the absorbs
that are not messages narrowed as at `rust`; the search caps are the model's, so `Matches` is
still false there for a byte prover that follows the Rust. JS2 has no publication statement
at its shape `first-upper`, `rust-opening`, `rust` or `rust-context`.
