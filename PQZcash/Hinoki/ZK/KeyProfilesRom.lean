module

public import PQZcash.Hinoki.ZK.KeyProfiles
public import PQZcash.Hinoki.ZK.KeyOpeningInstance

@[expose] public section

/-!
# Zero knowledge and completeness at the five production keys, with the profile fixed

`KeyOpeningRomPallas.lean` states zero knowledge of the designed prover in the random-oracle
model, and completeness of its retry policy, for any profile that has the integers
`KeyNumbers` and step sites of given sizes. `KeyProfiles.lean` defines the profiles of the
production keys. This file puts the two together for the five keys: IronwoodJoinSplit with two
inputs and with five, OrchardRecovery, SaplingRecovery and the key switch authorization. Every
statement here holds for every head `head`, so in both orders of the transcript, except the
artificial instances, which take `head = []` ("Both orders of the transcript",
`KeyOpeningRom.lean`).

Three statements are kept apart for the proof system. This file has the second and the third.

1. Hiding given the check: `KeyOpeningHiding.lean`. Exact, no probability. Not here.
2. Completeness of the retry policy: the `_profile_exhaustion_prob_le` theorems.
3. Zero knowledge of the hashed prover in the random-oracle model: the
   `_profile_rom_finite_security` theorems.

## Results

| Key | Zero knowledge | No proof after `c` attempts |
| --- | --- | --- |
| IronwoodJoinSplit, two inputs | `1 / 2 ^ 149` | `(101 / 10 ^ 6) ^ c + 1 / 2 ^ 149` |
| OrchardRecovery | `1 / 2 ^ 149` | `(115 / 10 ^ 6) ^ c + 1 / 2 ^ 149` |
| IronwoodJoinSplit, five inputs | `1 / 2 ^ 149` | `(30 / 10 ^ 6) ^ c + 1 / 2 ^ 149` |
| SaplingRecovery | `1 / 2 ^ 149` | `(160 / 10 ^ 6) ^ c + 1 / 2 ^ 149` |
| Key switch authorization | `1 / 2 ^ 152` | `(2601 / 10 ^ 4) ^ c + 1 / 2 ^ 152` |

A sixth key, the Orchard key switch, has the same two statements at its measured profile in
`KeySwitchOrchard/ProfileRom.lean`: `1 / 2 ^ 149` and `(44 / 10 ^ 6) ^ c + 1 / 2 ^ 149`.

The five keys are stated at their own openings of the zero-suffix layout with the fixed
placement (`Geometry.joinSplit2` and its siblings, `KeyOpening.lean`), through the statements
at these openings in `KeyOpeningRomPallas.lean` and `KeyOpeningInstance.lean`. Their hypothesis
`hblocks`, the number of blocks of 128 words that the committed words fill, is proved from the
profile (`joinSplit2_dataBlocks` and its siblings: 242, 270, 542 and 406); at the key switch the
3692 committed words are at most the 3712 of its 53 occupied blocks (`keySwitchKey_words_le`).
Under the hypothesis `CoinFreeIndepPruned`, which is proved at no size,
`joinSplit2_pallas_rom_exhaustion_indep_prob_le` and its siblings in `KeyOpeningRomPallas.lean`
bound an attempt by `73`, `81`, `11` and `102` over `10 ^ 12`; this file does not state them at
the profiles.

For at most `2 ^ 10` attempts and `2 ^ 64` queries to each oracle before and after the proof;
the budget of the leaf oracle counts the queries of both kinds, with and without a salt.

The games are `keyPlainRealGame` and `keyPlainSimGame` (`KeyPlainRom.lean`) at the opening of
each key: the first tree has no salts and each attempt draws one seed, for the salts of the tree of
level 1, as in the opening of BEEP at zakura-core `18b3a519`. Only the salts are those of that
revision; the other differences from the Rust are those of
`recovery_final_rom_successOnly_finite_security`. The terms of the first tree without salts fit
in the constant `A` of each key (`KeyOpeningRomPlain.lean`, "The first tree without salts").

`exists_joinSplit2_profile_instance` and its four siblings show that the hypotheses hold
together at each profile, for an empty circuit. The `_profile_sim_view_exists` theorems say
that the simulator returns a view for some randomness. **The statements of completeness at the
key switch authorization are not in this file but in `KeyProfilesSwitchDegree.lean`**: the
bound of the table (`keySwitchKey_profile_exhaustion_prob_le`), the view of the simulator and
the instance with both statements. Its constant is weak, where those of the four other keys
are small.

The five per-key sections are written out in full, one per key, and maintained by hand. Those of
IronwoodJoinSplit with two and five inputs and of OrchardRecovery differ only in each key's
numerals; SaplingRecovery has the gate of one product, and the key switch section has kind (3)
only.

## What is fixed, and where it comes from

The profile, the pad addresses, the number of data columns and of witness words are those of
`KeyProfiles.lean`: measured at key generation in a scratch copy of the Rust at `9e958c4c`
(the key switch at `8fd5d966`, with the same numbers at `9e958c4c`), with the constants read
from the source (the table of that module says which). The words pack
`2 ^ 7` bits, limbs have 13 digits of 20 bits, and the base field is the Pallas base field
(read). From these the file proves what the general statements assumed of a profile:

* `KeyNumbers`, the data words, and that the pads end inside the witness words.
* The sizes of the step sites (`hT`, `hcb`, `hnc`, `hcbits`). The sites are
  `StepSites.ofProfile` of the profile: the table `labelSites` of the model, a reading of the
  Rust at `aebabca8`, applied to the measured profile. Their numbers of searches in each
  transcript, and the bits of each search of the compact proof, are those of one honest proof
  of the key, measured at `8fd5d966` and again, with the same counts, at `9e958c4c`
  (`notes/key-profiles-tz.md`, section 2). The table was not read again at either revision.
  **The order of the sites was compared with the Rust by a script outside the Lean, with one proof
  per key. It is not a theorem.** Review 9 (`notes/review9.md`, N2) transcribed `labelSites` over
  the step lists and compared the result, site by site and in order, with one measured honest
  proof of the Rust at `8fd5d966` for each of the five keys. The three transcripts agree after the
  two differences that `RecoverySites.lean` lists: the rejection loop of the primes, and the
  context sample after trace packing. The order was not compared again at `9e958c4c`.
* The sacrifices: one with a Pallas challenge, and with a challenge of `F128` 18, or 16 at the
  key switch (`hsp`, `hsf`).

## The two keys with one product

SaplingRecovery and the key switch authorization have one product, below the four of the
product sumcheck. Two things differ from the other three keys.

* **The product has its own sacrifice.** The step list has no rows 7 to 9, and the product of
  row 5 has six pad words and the three checks of its sacrifice (`PallasRows.lean`, "The two
  branches of the products"). Nothing in the statements of this file changes for it: the
  hypotheses are those of the other keys.
* **The cap of `2 ^ 16` on a search of the compact proof is of the model alone.** These
  relations have no selection, so the Rust writes the nonce of such a search on 8 bytes and
  does not cap it (`compact_opening_work`, `circuit/relation/mod.rs:710-712`;
  `pcs/mod.rs:553-560`; read at `8fd5d966`; `compact_opening_work` is still false at these two
  keys at `9e958c4c`). `Site.work` caps every one at `2 ^ 16`. The completeness bound counts
  the cap as a failed attempt (`cbits.length / 2 ^ 184` for one attempt, inside the
  `160 / 10 ^ 6` of SaplingRecovery). The zero-knowledge bound is between the two modelled
  games, and both have the cap. A prover without the cap differs from the modelled one with
  probability at most `2 ^ 10 * 370 / 2 ^ 184`, and **that distance is in no theorem**.

## What stays a hypothesis

* **The facts on the compiled circuit**: `hshape`, `hread`, `hcirc`, `hrel`, and the limbs
  `hslot`, `hpos`, `hwidth`, `hlen`, `hlimb`. They are assumed of the arguments `circuit`,
  `gate`, `limbs` and `data`, and **proved for no circuit of Hinoki**. The scope of this
  development, by its owner's decision, is zero knowledge of the proof system and not of one
  circuit. So no theorem here is about the circuit of IronwoodJoinSplit, of a recovery or of
  the key switch.
* `D`: the basis of the trace packing is trace-dual. **The basis is a parameter of the theorems
  here.** `RustBasis.lean` defines the basis of the Rust, and `RustBasis.dualBasis` proves `D`
  for it. No theorem of this file is restated at that basis; `ReleaseRustBasis.lean` does so for
  the two release theorems. The instances here use a basis that `exists_dualBasis` gives by
  choice.
* The header: `hall₀`, and `hn`, the samples of the header reading and of the step list are
  at most `2 ^ 16`. The encodings: `hser`, `hserO`, `hstmt`, `hhead`, `hhdr`, `hhdrO₁`, `hhdrO₂`,
  `hframe`. The witness `hw`. The budgets `hc`, `hpre`, `hpost`, `hQ₁`, `hQ₃`.

## What is not shown

* That a production relation has the profile fixed here: the numbers are literals of one
  build (`KeyProfiles.lean`, "What is not shown"). Nothing pins the digests of the keys of
  OrchardRecovery and SaplingRecovery.
* These statements on the Rust's message of `2 ^ n` words: they are about the prefix model of
  `KeyOpening.lean`. `ZeroSuffixRows.lean` proves that the disclosures
  of the message, read on the model's words extended by zeros, are the model's, and
  `ZeroSuffixHiding.lean` proves hiding of one attempt on the message; that the Rust's prover
  commits to that extension is a reading. Common `a71b2fe4` implements fixed placement.
* **Completeness at the key switch, in this file.** It is in `KeyProfilesSwitchDegree.lean`:
  `keySwitchKey_profile_exhaustion_prob_le` has no hypothesis on the positions and a weak
  constant, `2601 / 10 ^ 4` per attempt, far above the constants of the four other keys and
  above the rate measured at the full-message geometry. The sharp constant at that key is
  conditional.
* **The order of the pad words of the Pallas reduction** is that of the draws in this file, for
  their addresses and for their terms in the Pallas congruence, so for their leaves in the
  trees of its three fingerprints. At the three keys with batched products (IronwoodJoinSplit
  with two and five inputs, OrchardRecovery) this is not the order of the Rust in either
  respect.
  `KeyProfilesOrder.lean` has the statements of this file at these keys for every order of the
  pad words and at the order of the Rust (`joinSplit2_rust_rom_finite_security` and the
  others), with the same hypotheses and numbers; there the terms are listed by address, as the
  Rust lists them. At the two keys with one product (SaplingRecovery, the key switch
  authorization) the list `rustSlots` is the order of the draws (`saplingRecovery_rustOrder`,
  `keySwitchKey_rustOrder`). That `rustSlots` is the Rust's index arithmetic, that `rustArity`
  and `rustLayoutWords` are the Rust's `arity` and `Layout::words`, and that the Rust lists the
  terms by word index are readings (`PallasOrder.lean`), not theorems about the Rust.
* Everything that `joinSplit2_rom_successOnly_finite_security` lists as idealized: the hash is
  modelled by random oracles, the caps of the searches and of the loops are of the model, the
  prover is the designed one and not the Rust.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder
  FinalInstance CompElliptic.Fields.Pasta
open scoped ENNReal

/-! ## The step lists of the five profiles -/

/-- The step sites of IronwoodJoinSplit with two inputs: the table `labelSites` at its profile. They
do not depend on the unused committed bits. -/
def joinSplit2Sites : StepSites := StepSites.ofProfile (Profile.joinSplit2 0)

/-- The bits of the `357` searches of the compact proof of IronwoodJoinSplit with two inputs: 352 of
2 bits and one each of 4, 5, 6, 8 and 9 bits, as measured on one honest proof. -/
def joinSplit2CompactBits : List ℕ := List.replicate 352 2 ++ [4, 5, 6, 8, 9]

/-- IronwoodJoinSplit with two inputs has `357` searches of the compact proof. -/
theorem joinSplit2CompactBits_length : joinSplit2CompactBits.length = 357 := by
  simp only [joinSplit2CompactBits, List.length_append, List.length_replicate,
    List.length_cons, List.length_nil]

/-- A search of the compact proof of IronwoodJoinSplit with two inputs has at most 9 bits. -/
theorem joinSplit2CompactBits_le : ∀ b ∈ joinSplit2CompactBits, b ≤ 9 := by
  intro b hb
  simp only [joinSplit2CompactBits, List.mem_append, List.mem_replicate, List.mem_cons,
    List.not_mem_nil, or_false] at hb
  omega

/-- The step list of IronwoodJoinSplit with two inputs has `716` samples, for the numbers of samples
`rustCnt` and any number of unused committed bits. -/
theorem joinSplit2_nRounds (slackBits : ℕ) :
    nRounds (kind (Profile.joinSplit2 slackBits)) rustCnt
        (schedule (Profile.joinSplit2 slackBits)) = 716 := by
  have h : nRounds (kind (Profile.joinSplit2 0)) rustCnt
      (schedule (Profile.joinSplit2 0)) = 716 := by
    decide +kernel
  exact (nRounds_slackBits (Profile.joinSplit2 0) slackBits).trans h

/-- IronwoodJoinSplit with two inputs has one sacrifice with a Pallas challenge and 18 with a
challenge of `F128`. -/
theorem joinSplit2_stopCounts (slackBits : ℕ) :
    pallasStopCount (Profile.joinSplit2 slackBits) = 1 ∧
      f128StopCount (Profile.joinSplit2 slackBits) = 18 := by
  have h : pallasStopCount (Profile.joinSplit2 0) = 1 ∧
      f128StopCount (Profile.joinSplit2 0) = 18 := by
    decide +kernel
  have h' := stopCounts_slackBits (Profile.joinSplit2 0) slackBits
  exact ⟨h'.1.trans h.1, h'.2.trans h.2⟩

/-- **The sizes of the step sites of IronwoodJoinSplit with two inputs**: every site is good, the
blocks of streams are the samples of the step list, and the searches are the `357` of the compact
proof with the bits `joinSplit2CompactBits` and `40` of the circuit transcript. The counts are those
measured on one honest proof at `9e958c4c` and at `8fd5d966`. The order of the sites was compared
with one such proof at `8fd5d966` by a script outside the Lean, not by a theorem (see the module
docstring). -/
theorem joinSplit2Sites_sized (slackBits : ℕ) :
    joinSplit2Sites.Sized
      (nRounds (kind (Profile.joinSplit2 slackBits)) rustCnt
        (schedule (Profile.joinSplit2 slackBits)))
      joinSplit2CompactBits 40 where
  good := by
    have h : joinSplit2Sites.all.all Site.good = true := by decide +kernel
    exact fun s hs => List.all_eq_true.mp h s hs
  rounds := (StepSites.ofProfile_samples _).trans
    (nRounds_slackBits (Profile.joinSplit2 0) slackBits).symm
  searches := by decide +kernel

/-- **The committed words of IronwoodJoinSplit with two inputs fill `242` blocks of 128 words**: its
`30916` committed words (`joinSplit2_dataWords`) rounded up to whole blocks. With the 24 blocks of
the region they are the 266 occupied blocks of its opening (`Geometry.joinSplit2`). This is the
hypothesis `hblocks` of the statements at that opening. -/
theorem joinSplit2_dataBlocks (slackBits : ℕ) :
    (dataWords (Profile.joinSplit2 slackBits) 30047 + 127) / 128 = 242 :=
  (congrArg (fun n => (n + 127) / 128) (joinSplit2_dataWords slackBits)).trans (by norm_num)

/-- The pads of IronwoodJoinSplit with two inputs end inside its `30047` witness words of `2 ^ 7`
bits. -/
theorem joinSplit2_end_le : joinSplit2Addresses.endBit ≤ 30047 * 2 ^ 7 := by
  rw [joinSplit2Addresses_starts.2.2.2.2.2]
  norm_num

/-- The step sites of OrchardRecovery: the table `labelSites` at its profile. They do not depend on
the unused committed bits. -/
def orchardRecoverySites : StepSites := StepSites.ofProfile (Profile.orchardRecovery 0)

/-- The bits of the `369` searches of the compact proof of OrchardRecovery: 364 of 2 bits and one
each of 4, 5, 6, 8 and 9 bits, as measured on one honest proof. -/
def orchardRecoveryCompactBits : List ℕ := List.replicate 364 2 ++ [4, 5, 6, 8, 9]

/-- OrchardRecovery has `369` searches of the compact proof. -/
theorem orchardRecoveryCompactBits_length : orchardRecoveryCompactBits.length = 369 := by
  simp only [orchardRecoveryCompactBits, List.length_append, List.length_replicate,
    List.length_cons, List.length_nil]

/-- A search of the compact proof of OrchardRecovery has at most 9 bits. -/
theorem orchardRecoveryCompactBits_le : ∀ b ∈ orchardRecoveryCompactBits, b ≤ 9 := by
  intro b hb
  simp only [orchardRecoveryCompactBits, List.mem_append, List.mem_replicate, List.mem_cons,
    List.not_mem_nil, or_false] at hb
  omega

/-- The step list of OrchardRecovery has `732` samples, for the numbers of samples `rustCnt` and any
number of unused committed bits. -/
theorem orchardRecovery_nRounds (slackBits : ℕ) :
    nRounds (kind (Profile.orchardRecovery slackBits)) rustCnt
        (schedule (Profile.orchardRecovery slackBits)) = 732 := by
  have h : nRounds (kind (Profile.orchardRecovery 0)) rustCnt
      (schedule (Profile.orchardRecovery 0)) = 732 := by
    decide +kernel
  exact (nRounds_slackBits (Profile.orchardRecovery 0) slackBits).trans h

/-- OrchardRecovery has one sacrifice with a Pallas challenge and 18 with a challenge of `F128`. -/
theorem orchardRecovery_stopCounts (slackBits : ℕ) :
    pallasStopCount (Profile.orchardRecovery slackBits) = 1 ∧
      f128StopCount (Profile.orchardRecovery slackBits) = 18 := by
  have h : pallasStopCount (Profile.orchardRecovery 0) = 1 ∧
      f128StopCount (Profile.orchardRecovery 0) = 18 := by
    decide +kernel
  have h' := stopCounts_slackBits (Profile.orchardRecovery 0) slackBits
  exact ⟨h'.1.trans h.1, h'.2.trans h.2⟩

/-- **The sizes of the step sites of OrchardRecovery**: every site is good, the blocks of streams
are the samples of the step list, and the searches are the `369` of the compact proof with the bits
`orchardRecoveryCompactBits` and `41` of the circuit transcript. The counts are those measured on
one honest proof at `9e958c4c` and at `8fd5d966`. The order of the sites was compared with one such
proof at `8fd5d966` by a script outside the Lean, not by a theorem (see the module docstring). -/
theorem orchardRecoverySites_sized (slackBits : ℕ) :
    orchardRecoverySites.Sized
      (nRounds (kind (Profile.orchardRecovery slackBits)) rustCnt
        (schedule (Profile.orchardRecovery slackBits)))
      orchardRecoveryCompactBits 41 where
  good := by
    have h : orchardRecoverySites.all.all Site.good = true := by decide +kernel
    exact fun s hs => List.all_eq_true.mp h s hs
  rounds := (StepSites.ofProfile_samples _).trans
    (nRounds_slackBits (Profile.orchardRecovery 0) slackBits).symm
  searches := by decide +kernel

/-- **The committed words of OrchardRecovery fill `270` blocks of 128 words**: its `34525`
committed words (`orchardRecovery_dataWords`) rounded up to whole blocks. With the 24 blocks of
the region they are the 294 occupied blocks of its opening (`Geometry.orchardRecovery`). This is
the hypothesis `hblocks` of the statements at that opening. -/
theorem orchardRecovery_dataBlocks (slackBits : ℕ) :
    (dataWords (Profile.orchardRecovery slackBits) 33632 + 127) / 128 = 270 :=
  (congrArg (fun n => (n + 127) / 128) (orchardRecovery_dataWords slackBits)).trans (by norm_num)

/-- The pads of OrchardRecovery end inside its `33632` witness words of `2 ^ 7` bits. -/
theorem orchardRecovery_end_le : orchardRecoveryAddresses.endBit ≤ 33632 * 2 ^ 7 := by
  rw [orchardRecoveryAddresses_starts.2.2.2.2.2]
  norm_num

/-- The step sites of IronwoodJoinSplit with five inputs: the table `labelSites` at its profile.
They do not depend on the unused committed bits. -/
def joinSplit5Sites : StepSites := StepSites.ofProfile (Profile.joinSplit5 0)

/-- The bits of the `394` searches of the compact proof of IronwoodJoinSplit with five inputs: 389
of 2 bits and one each of 4, 5, 7, 8 and 9 bits, as measured on one honest proof. -/
def joinSplit5CompactBits : List ℕ := List.replicate 389 2 ++ [4, 5, 7, 8, 9]

/-- IronwoodJoinSplit with five inputs has `394` searches of the compact proof. -/
theorem joinSplit5CompactBits_length : joinSplit5CompactBits.length = 394 := by
  simp only [joinSplit5CompactBits, List.length_append, List.length_replicate,
    List.length_cons, List.length_nil]

/-- A search of the compact proof of IronwoodJoinSplit with five inputs has at most 9 bits. -/
theorem joinSplit5CompactBits_le : ∀ b ∈ joinSplit5CompactBits, b ≤ 9 := by
  intro b hb
  simp only [joinSplit5CompactBits, List.mem_append, List.mem_replicate, List.mem_cons,
    List.not_mem_nil, or_false] at hb
  omega

/-- The step list of IronwoodJoinSplit with five inputs has `764` samples, for the numbers of
samples `rustCnt` and any number of unused committed bits. -/
theorem joinSplit5_nRounds (slackBits : ℕ) :
    nRounds (kind (Profile.joinSplit5 slackBits)) rustCnt
        (schedule (Profile.joinSplit5 slackBits)) = 764 := by
  have h : nRounds (kind (Profile.joinSplit5 0)) rustCnt
      (schedule (Profile.joinSplit5 0)) = 764 := by
    decide +kernel
  exact (nRounds_slackBits (Profile.joinSplit5 0) slackBits).trans h

/-- IronwoodJoinSplit with five inputs has one sacrifice with a Pallas challenge and 18 with a
challenge of `F128`. -/
theorem joinSplit5_stopCounts (slackBits : ℕ) :
    pallasStopCount (Profile.joinSplit5 slackBits) = 1 ∧
      f128StopCount (Profile.joinSplit5 slackBits) = 18 := by
  have h : pallasStopCount (Profile.joinSplit5 0) = 1 ∧
      f128StopCount (Profile.joinSplit5 0) = 18 := by
    decide +kernel
  have h' := stopCounts_slackBits (Profile.joinSplit5 0) slackBits
  exact ⟨h'.1.trans h.1, h'.2.trans h.2⟩

/-- **The sizes of the step sites of IronwoodJoinSplit with five inputs**: every site is good, the
blocks of streams are the samples of the step list, and the searches are the `394` of the compact
proof with the bits `joinSplit5CompactBits` and `44` of the circuit transcript. The counts are those
measured on one honest proof at `9e958c4c` and at `8fd5d966`. The order of the sites was compared
with one such proof at `8fd5d966` by a script outside the Lean, not by a theorem (see the module
docstring). -/
theorem joinSplit5Sites_sized (slackBits : ℕ) :
    joinSplit5Sites.Sized
      (nRounds (kind (Profile.joinSplit5 slackBits)) rustCnt
        (schedule (Profile.joinSplit5 slackBits)))
      joinSplit5CompactBits 44 where
  good := by
    have h : joinSplit5Sites.all.all Site.good = true := by decide +kernel
    exact fun s hs => List.all_eq_true.mp h s hs
  rounds := (StepSites.ofProfile_samples _).trans
    (nRounds_slackBits (Profile.joinSplit5 0) slackBits).symm
  searches := by decide +kernel

/-- **The committed words of IronwoodJoinSplit with five inputs fill `542` blocks of 128
words**: its `69332` committed words (`joinSplit5_dataWords`) rounded up to whole blocks. With
the 24 blocks of the region they are the 566 occupied blocks of its opening
(`Geometry.joinSplit5`). This is the hypothesis `hblocks` of the statements at that opening. -/
theorem joinSplit5_dataBlocks (slackBits : ℕ) :
    (dataWords (Profile.joinSplit5 slackBits) 68389 + 127) / 128 = 542 :=
  (congrArg (fun n => (n + 127) / 128) (joinSplit5_dataWords slackBits)).trans (by norm_num)

/-- The pads of IronwoodJoinSplit with five inputs end inside its `68389` witness words of `2 ^ 7`
bits. -/
theorem joinSplit5_end_le : joinSplit5Addresses.endBit ≤ 68389 * 2 ^ 7 := by
  rw [joinSplit5Addresses_starts.2.2.2.2.2]
  norm_num

/-- The step sites of SaplingRecovery: the table `labelSites` at its profile. They do not depend on
the unused committed bits. -/
def saplingRecoverySites : StepSites := StepSites.ofProfile (Profile.saplingRecovery 0)

/-- The bits of the `370` searches of the compact proof of SaplingRecovery: 365 of 2 bits and one
each of 4, 5, 6, 8 and 9 bits, as measured on one honest proof. -/
def saplingRecoveryCompactBits : List ℕ := List.replicate 365 2 ++ [4, 5, 6, 8, 9]

/-- SaplingRecovery has `370` searches of the compact proof. -/
theorem saplingRecoveryCompactBits_length : saplingRecoveryCompactBits.length = 370 := by
  simp only [saplingRecoveryCompactBits, List.length_append, List.length_replicate,
    List.length_cons, List.length_nil]

/-- A search of the compact proof of SaplingRecovery has at most 9 bits. -/
theorem saplingRecoveryCompactBits_le : ∀ b ∈ saplingRecoveryCompactBits, b ≤ 9 := by
  intro b hb
  simp only [saplingRecoveryCompactBits, List.mem_append, List.mem_replicate, List.mem_cons,
    List.not_mem_nil, or_false] at hb
  omega

/-- The step list of SaplingRecovery has `720` samples, for the numbers of samples `rustCnt` and any
number of unused committed bits. -/
theorem saplingRecovery_nRounds (slackBits : ℕ) :
    nRounds (kind (Profile.saplingRecovery slackBits)) rustCnt
        (schedule (Profile.saplingRecovery slackBits)) = 720 := by
  have h : nRounds (kind (Profile.saplingRecovery 0)) rustCnt
      (schedule (Profile.saplingRecovery 0)) = 720 := by
    decide +kernel
  exact (nRounds_slackBits (Profile.saplingRecovery 0) slackBits).trans h

/-- SaplingRecovery has one sacrifice with a Pallas challenge and 18 with a challenge of `F128`. -/
theorem saplingRecovery_stopCounts (slackBits : ℕ) :
    pallasStopCount (Profile.saplingRecovery slackBits) = 1 ∧
      f128StopCount (Profile.saplingRecovery slackBits) = 18 := by
  have h : pallasStopCount (Profile.saplingRecovery 0) = 1 ∧
      f128StopCount (Profile.saplingRecovery 0) = 18 := by
    decide +kernel
  have h' := stopCounts_slackBits (Profile.saplingRecovery 0) slackBits
  exact ⟨h'.1.trans h.1, h'.2.trans h.2⟩

/-- **The sizes of the step sites of SaplingRecovery**: every site is good, the blocks of streams
are the samples of the step list, and the searches are the `370` of the compact proof with the bits
`saplingRecoveryCompactBits` and `43` of the circuit transcript. The counts are those measured on
one honest proof at `9e958c4c` and at `8fd5d966`. The order of the sites was compared with one such
proof at `8fd5d966` by a script outside the Lean, not by a theorem (see the module docstring). -/
theorem saplingRecoverySites_sized (slackBits : ℕ) :
    saplingRecoverySites.Sized
      (nRounds (kind (Profile.saplingRecovery slackBits)) rustCnt
        (schedule (Profile.saplingRecovery slackBits)))
      saplingRecoveryCompactBits 43 where
  good := by
    have h : saplingRecoverySites.all.all Site.good = true := by decide +kernel
    exact fun s hs => List.all_eq_true.mp h s hs
  rounds := (StepSites.ofProfile_samples _).trans
    (nRounds_slackBits (Profile.saplingRecovery 0) slackBits).symm
  searches := by decide +kernel

/-- **The committed words of SaplingRecovery fill `406` blocks of 128 words**: its `51932`
committed words (`saplingRecovery_dataWords`) rounded up to whole blocks. With the 24 blocks of
the region they are the 430 occupied blocks of its opening (`Geometry.saplingRecovery`). This is
the hypothesis `hblocks` of the statements at that opening. -/
theorem saplingRecovery_dataBlocks (slackBits : ℕ) :
    (dataWords (Profile.saplingRecovery slackBits) 51037 + 127) / 128 = 406 :=
  (congrArg (fun n => (n + 127) / 128) (saplingRecovery_dataWords slackBits)).trans (by norm_num)

/-- The pads of SaplingRecovery end inside its `51037` witness words of `2 ^ 7` bits. -/
theorem saplingRecovery_end_le : saplingRecoveryAddresses.endBit ≤ 51037 * 2 ^ 7 := by
  rw [saplingRecoveryAddresses_starts.2.2.2.2.2]
  norm_num

/-- The step sites of the key switch authorization: the table `labelSites` at its profile. They do
not depend on the unused committed bits. -/
def keySwitchKeySites : StepSites := StepSites.ofProfile (Profile.keySwitchKey 0)

/-- The bits of the `300` searches of the compact proof of the key switch authorization: 295 of 2
bits and one each of 4, 5, 6, 8 and 9 bits, as measured on one honest proof. -/
def keySwitchKeyCompactBits : List ℕ := List.replicate 295 2 ++ [4, 5, 6, 8, 9]

/-- the key switch authorization has `300` searches of the compact proof. -/
theorem keySwitchKeyCompactBits_length : keySwitchKeyCompactBits.length = 300 := by
  simp only [keySwitchKeyCompactBits, List.length_append, List.length_replicate,
    List.length_cons, List.length_nil]

/-- A search of the compact proof of the key switch authorization has at most 9 bits. -/
theorem keySwitchKeyCompactBits_le : ∀ b ∈ keySwitchKeyCompactBits, b ≤ 9 := by
  intro b hb
  simp only [keySwitchKeyCompactBits, List.mem_append, List.mem_replicate, List.mem_cons,
    List.not_mem_nil, or_false] at hb
  omega

/-- The step list of the key switch authorization has `614` samples, for the numbers of samples
`rustCnt` and any number of unused committed bits. -/
theorem keySwitchKey_nRounds (slackBits : ℕ) :
    nRounds (kind (Profile.keySwitchKey slackBits)) rustCnt
        (schedule (Profile.keySwitchKey slackBits)) = 614 := by
  have h : nRounds (kind (Profile.keySwitchKey 0)) rustCnt
      (schedule (Profile.keySwitchKey 0)) = 614 := by
    decide +kernel
  exact (nRounds_slackBits (Profile.keySwitchKey 0) slackBits).trans h

/-- the key switch authorization has one sacrifice with a Pallas challenge and 16 with a challenge
of `F128`. -/
theorem keySwitchKey_stopCounts (slackBits : ℕ) :
    pallasStopCount (Profile.keySwitchKey slackBits) = 1 ∧
      f128StopCount (Profile.keySwitchKey slackBits) = 16 := by
  have h : pallasStopCount (Profile.keySwitchKey 0) = 1 ∧
      f128StopCount (Profile.keySwitchKey 0) = 16 := by
    decide +kernel
  have h' := stopCounts_slackBits (Profile.keySwitchKey 0) slackBits
  exact ⟨h'.1.trans h.1, h'.2.trans h.2⟩

/-- **The sizes of the step sites of the key switch authorization**: every site is good, the blocks
of streams are the samples of the step list, and the searches are the `300` of the compact proof
with the bits `keySwitchKeyCompactBits` and `34` of the circuit transcript. The counts are those
measured on one honest proof at `8fd5d966`. The order of the sites was compared with one such proof
by a script outside the Lean, not by a theorem (see the module docstring). -/
theorem keySwitchKeySites_sized (slackBits : ℕ) :
    keySwitchKeySites.Sized
      (nRounds (kind (Profile.keySwitchKey slackBits)) rustCnt
        (schedule (Profile.keySwitchKey slackBits)))
      keySwitchKeyCompactBits 34 where
  good := by
    have h : keySwitchKeySites.all.all Site.good = true := by decide +kernel
    exact fun s hs => List.all_eq_true.mp h s hs
  rounds := (StepSites.ofProfile_samples _).trans
    (nRounds_slackBits (Profile.keySwitchKey 0) slackBits).symm
  searches := by decide +kernel

/-- The committed words of the key switch authorization fit its opening of 53 occupied blocks:
there are at most `3712` (`KeyOpening.keySwitch_occupied`). -/
theorem keySwitchKey_words_le (slackBits : ℕ) :
    dataWords (Profile.keySwitchKey slackBits) 2941 ≤ 3712 :=
  (le_of_eq (keySwitchKey_dataWords slackBits)).trans (by norm_num)

/-- The pads of the key switch authorization end inside its `2941` witness words of `2 ^ 7` bits. -/
theorem keySwitchKey_end_le : keySwitchKeyAddresses.endBit ≤ 2941 * 2 ^ 7 := by
  rw [keySwitchKeyAddresses_starts.2.2.2.2.2]
  norm_num

/-! ## IronwoodJoinSplit with two inputs, at `2 ^ 16` words -/

section JoinSplit2

variable {Stmt Wit HC Hd : Type} {header : Stmt → HC → Hd} (slackBits : ℕ)
  (R₀ : HeaderReading Stmt HC Hd header Geometry.joinSplit2) (fq2 : Block → Fp64.Fq2) (Why : Type)
  (coord : F128 → Fin 128 → F128) (basis dual : Fin 128 → F128) (rho : F128) (g : F128ˣ)
  (data : Stmt → Wit → ℕ → Bool) (slots : ℕ)
  (limbs : Ctx Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
    (Fin Geometry.joinSplit2.pins → F128) → List Limb)
  (gate : Ctx Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
    (Fin Geometry.joinSplit2.pins → F128) →
    (Fin 15 → PallasBaseField) → Gate PallasBaseField)
  (circuit : Ctx Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
    (Fin Geometry.joinSplit2.pins → F128) → Circuit F128)
  (gateWeight : Ctx Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
    (Fin Geometry.joinSplit2.pins → F128) →
    List F128 → ℕ → F128)
  (bindWeight : Ctx Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
    (Fin Geometry.joinSplit2.pins → F128) →
    List (Event (Profile.joinSplit2 slackBits) PallasBaseField Fp64.Fq2) → ℕ → F128)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 18 + 2 ^ 17)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.joinSplit2.pins → F128)
    (Chunk (sorts PallasBaseField Fp64.Fq2)) F128 → List UInt8)
  {Aux γ : Type} (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))

variable [chk : PublicCheck joinSplit2S] in
/-- `joinSplit2ProfileRealGame` with `Decoder.goodChk`, the check of a `PublicCheck`, in place of
`Decoder.good`. `joinSplit2ProfileRealGame` is the case `PublicCheck.pruned`
(`joinSplit2ProfileRealGameChk_pruned`). -/
noncomputable def joinSplit2ProfileRealGameChk (Satisfies : Stmt → Wit → Prop) (x : Stmt)
    (w : Wit) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  joinSplit2PallasRealGameChk (Fp := PallasBaseField) (p := Profile.joinSplit2 slackBits) R₀ fq2
    Why joinSplit2Addresses 30047 7 coord basis dual rho g 37 data pallasCanon 20 13 slots
    limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO joinSplit2Sites stmt head hdr
    hdrO₁ hdrO₂ frame Satisfies (joinSplit2_dataBlocks slackBits) x w c pre post

/-- **The real game of IronwoodJoinSplit with two inputs.** `joinSplit2PallasRealGame` at the
profile `Profile.joinSplit2`, the pad addresses `joinSplit2Addresses`, `30047` witness words of `2 ^
7` bits, 37 data columns, limbs of 13 digits of 20 bits, the Pallas base field and the step sites
`joinSplit2Sites`. The limbs, the gate, the circuit and the bits of the witness stay parameters. -/
noncomputable def joinSplit2ProfileRealGame (Satisfies : Stmt → Wit → Prop) (x : Stmt)
    (w : Wit) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  joinSplit2PallasRealGame (Fp := PallasBaseField) (p := Profile.joinSplit2 slackBits) R₀ fq2
    Why joinSplit2Addresses 30047 7 coord basis dual rho g 37 data pallasCanon 20 13 slots
    limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO joinSplit2Sites stmt head hdr
    hdrO₁ hdrO₂ frame Satisfies (joinSplit2_dataBlocks slackBits) x w c pre post

/-- At the pruned check, `joinSplit2ProfileRealGameChk` is `joinSplit2ProfileRealGame`. -/
theorem joinSplit2ProfileRealGameChk_pruned (Satisfies : Stmt → Wit → Prop) (x : Stmt)
    (w : Wit) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    joinSplit2ProfileRealGameChk (chk := PublicCheck.pruned joinSplit2S) slackBits R₀ fq2 Why coord
        basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO
        stmt head hdr hdrO₁ hdrO₂ frame Satisfies x w c pre post =
      joinSplit2ProfileRealGame slackBits R₀ fq2 Why coord basis dual rho g data slots limbs gate
        circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies x w c pre post :=
  rfl

variable [chk : PublicCheck joinSplit2S] in
/-- `joinSplit2ProfileSimGame` with `Decoder.goodChk`, the check of a `PublicCheck`, in place of
`Decoder.good`. `joinSplit2ProfileSimGame` is the case `PublicCheck.pruned`. -/
noncomputable def joinSplit2ProfileSimGameChk (x : Stmt) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  joinSplit2PallasSimGameChk (Fp := PallasBaseField) (p := Profile.joinSplit2 slackBits) R₀ fq2
    Why joinSplit2Addresses 30047 7 coord basis dual rho g 37 data pallasCanon 20 13 slots
    limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO joinSplit2Sites stmt head hdr
    hdrO₁ hdrO₂ frame (joinSplit2_dataBlocks slackBits) x c pre post

/-- **The simulated game of IronwoodJoinSplit with two inputs.** `joinSplit2PallasSimGame` at the
same choices. Neither a witness nor the relation `Satisfies` is an argument. -/
noncomputable def joinSplit2ProfileSimGame (x : Stmt) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  joinSplit2ProfileSimGameChk (chk := PublicCheck.pruned joinSplit2S) slackBits R₀ fq2 Why coord
    basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt
    head hdr hdrO₁ hdrO₂ frame x c pre post

variable [chk : PublicCheck joinSplit2S] in
/-- `joinSplit2_profile_rom_finite_security` for the check of a `PublicCheck`: the same statement
with `Decoder.goodChk` in place of `Decoder.good`. `joinSplit2_profile_rom_finite_security` is the
case `PublicCheck.pruned`. -/
theorem joinSplit2_profile_rom_chk_finite_security
    {Satisfies : Stmt → Wit → Prop} (D : DualBasis 128 coord basis dual rho)
    (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + 13 ≤ 25)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ 20)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ 20 - 1) ^ 2 < 2 ^ 58)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ 37 * 2 ^ 16)
    (hshape : ∀ cx, (circuit cx).WellFormed 21)
    (hread : ∀ cx, (circuit cx).Below 3792256)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
        (Fin Geometry.joinSplit2.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ 22) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
        (Fin Geometry.joinSplit2.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin 15 → PallasBaseField,
        gateSum [2, 3, 4, 5, 3] 15
            ((gate cx e).table slots fun s =>
              (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    (hn : R₀.nh + 716 ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    EventClose
      (joinSplit2ProfileRealGameChk slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies x w c pre post)
      (joinSplit2ProfileSimGameChk slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame x
        c pre post)
      (1 / 2 ^ 149) := by
  have hread' : ∀ cx, (circuit cx).Below joinSplit2Addresses.firstBit := by
    rw [joinSplit2Addresses_starts.1]
    exact hread
  have hn' : R₀.nh + nRounds (kind (Profile.joinSplit2 slackBits)) rustCnt
      (schedule (Profile.joinSplit2 slackBits)) ≤ 2 ^ 16 := by
    rw [joinSplit2_nRounds]
    exact hn
  exact joinSplit2_pallas_rom_numeric_successOnly_chk_finite_security
    (Fp := PallasBaseField) (p := Profile.joinSplit2 slackBits) R₀ fq2 Why
    joinSplit2Addresses 30047 7 coord basis dual rho g 37 data pallasCanon 20 13 slots
    limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO joinSplit2Sites stmt head hdr
    hdrO₁ hdrO₂ frame (joinSplit2_dataWords slackBits) (joinSplit2_keyNumbers slackBits) D
    (show 2 ^ 7 ≤ 128 by norm_num) (show 7 ≤ 22 by norm_num) joinSplit2_end_le
    (by decide +kernel) hslot hpos hwidth hlen hlimb hshape hread' hcirc hrel hall₀ hser hserO
    (joinSplit2Sites_sized slackBits) joinSplit2CompactBits_length hn' hstmt hhead hhdr hhdrO₁
    hhdrO₂ hframe hw hc hpre hpost hQ₁ hQ₃

/-- **Zero knowledge of the designed prover at the profile of IronwoodJoinSplit with two inputs: the
real and the simulated game are within `1 / 2 ^ 149`**, for at most `2 ^ 10` attempts and `2 ^ 64`
queries to each oracle before and after the proof. The games are
`keyPlainRealGame` and `keyPlainSimGame`, whose first tree has no salts as at zakura-core
`18b3a519` (see the module docstring of `KeyProfilesRom.lean`).

Statement 3 of three; not hiding given the check and not completeness. It is
`joinSplit2_pallas_rom_numeric_successOnly_finite_security` with the profile, the pad
addresses, the integers `KeyNumbers` and the sizes of the step sites proved. The numbers of the
profile are measured at `9e958c4c` (`KeyProfiles.lean`). Its key is checked against a pinned digest.

**The facts on the compiled circuit are assumed and proved for no circuit of Hinoki**: `hshape`,
`hread`, `hcirc`, `hrel` and the limbs `hslot`, `hpos`, `hwidth`, `hlen`, `hlimb`. The other
hypotheses: `D`, the basis is trace-dual (the basis is a parameter; `RustBasis.dualBasis` proves
`D` at the basis of the Rust); the header `hall₀`, `hn`; the
encodings `hser`, `hserO`, `hstmt`, `hhead`, `hhdr`, `hhdrO₁`, `hhdrO₂`, `hframe`; the witness `hw`;
the budgets `hc`, `hpre`, `hpost`, `hQ₁`, `hQ₃`. See the module docstring for what is not shown. -/
theorem joinSplit2_profile_rom_finite_security
    {Satisfies : Stmt → Wit → Prop} (D : DualBasis 128 coord basis dual rho)
    (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + 13 ≤ 25)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ 20)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ 20 - 1) ^ 2 < 2 ^ 58)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ 37 * 2 ^ 16)
    (hshape : ∀ cx, (circuit cx).WellFormed 21)
    (hread : ∀ cx, (circuit cx).Below 3792256)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
        (Fin Geometry.joinSplit2.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ 22) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
        (Fin Geometry.joinSplit2.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin 15 → PallasBaseField,
        gateSum [2, 3, 4, 5, 3] 15
            ((gate cx e).table slots fun s =>
              (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    (hn : R₀.nh + 716 ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    EventClose
      (joinSplit2ProfileRealGame slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies x w c pre post)
      (joinSplit2ProfileSimGame slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame x
        c pre post)
      (1 / 2 ^ 149) :=
  joinSplit2_profile_rom_chk_finite_security (chk := PublicCheck.pruned joinSplit2S) slackBits R₀
    fq2 Why coord basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂
    ser serO stmt head hdr hdrO₁ hdrO₂ frame D hslot hpos hwidth hlen hlimb hshape hread hcirc hrel
    hall₀ hser hserO hn hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hc hpre hpost hQ₁ hQ₃

/-- **Completeness of the retry policy at the profile of IronwoodJoinSplit with two inputs: the
hashed prover with `c ≤ 2 ^ 10` attempts gives the observer no proof with probability at most `(101
/ 10 ^ 6) ^ c + 1 / 2 ^ 149`**, with no hypothesis on the positions.

Statement 2 of three, for the designed prover with the caps of the model, the pruned check and the
reject of a zero coin; it is not hiding. It is `joinSplit2_pallas_rom_exhaustion_tier2_prob_le` with
the profile, `KeyNumbers`, the sizes of the step sites, the bits of the searches, the sacrifices and
the Pallas base field proved. The hypotheses are those of `joinSplit2_profile_rom_finite_security`
without the observer after the proof: **the facts on the compiled circuit are assumed and proved for
no circuit of Hinoki**. -/
theorem joinSplit2_profile_exhaustion_prob_le
    {Satisfies : Stmt → Wit → Prop} (D : DualBasis 128 coord basis dual rho)
    (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + 13 ≤ 25)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ 20)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ 20 - 1) ^ 2 < 2 ^ 58)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ 37 * 2 ^ 16)
    (hshape : ∀ cx, (circuit cx).WellFormed 21)
    (hread : ∀ cx, (circuit cx).Below 3792256)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
        (Fin Geometry.joinSplit2.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ 22) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
        (Fin Geometry.joinSplit2.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin 15 → PallasBaseField,
        gateSum [2, 3, 4, 5, 3] 15
            ((gate cx e).table slots fun s =>
              (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    (hn : R₀.nh + 716 ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (joinSplit2ProfileRealGame slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
      gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
      Satisfies x w c pre fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure
        {some false} ≤
      (101 / 10 ^ 6) ^ c + 1 / 2 ^ 149 := by
  have hread' : ∀ cx, (circuit cx).Below joinSplit2Addresses.firstBit := by
    rw [joinSplit2Addresses_starts.1]
    exact hread
  have hn' : R₀.nh + nRounds (kind (Profile.joinSplit2 slackBits)) rustCnt
      (schedule (Profile.joinSplit2 slackBits)) ≤ 2 ^ 16 := by
    rw [joinSplit2_nRounds]
    exact hn
  have hsp : pallasStopCount (Profile.joinSplit2 slackBits) ≤ 2 ^ 16 := by
    rw [(joinSplit2_stopCounts slackBits).1]
    norm_num
  have hsf : f128StopCount (Profile.joinSplit2 slackBits) ≤ 2 ^ 16 := by
    rw [(joinSplit2_stopCounts slackBits).2]
    norm_num
  have : NeZero PALLAS_BASE_CARD := ⟨by decide⟩
  exact joinSplit2_pallas_rom_exhaustion_tier2_prob_le
    (Fp := PallasBaseField) (p := Profile.joinSplit2 slackBits) R₀ fq2 Why
    joinSplit2Addresses 30047 7 coord basis dual rho g 37 data pallasCanon 20 13 slots
    limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO joinSplit2Sites stmt head hdr
    hdrO₁ hdrO₂ frame (joinSplit2_dataBlocks slackBits) (joinSplit2_keyNumbers slackBits) D
    (show 2 ^ 7 ≤ 128 by norm_num) (show 7 ≤ 22 by norm_num) joinSplit2_end_le
    (by decide +kernel) hslot hpos hwidth hlen hlimb hshape hread' hcirc hrel hall₀ hser hserO
    (joinSplit2Sites_sized slackBits)
    ((le_of_eq joinSplit2CompactBits_length).trans (by norm_num)) (by norm_num)
    joinSplit2CompactBits_le
    hn' hsp hsf hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw PALLAS_BASE_CARD (ZMod.card _)
    (by decide +kernel) (by decide +kernel) hc hpre hQ₁

/-- **The simulator at the profile of IronwoodJoinSplit with two inputs returns a view for some
randomness.** `joinSplit2SimView` is one attempt of the simulator, a function of the statement and
of its own randomness that reads no witness; the simulated game `joinSplit2ProfileSimGame` runs it
at most `c` times (`keyPlainSimGame_eq_run`). It is `joinSplit2_sim_view_exists` with the profile,
the sizes of the step sites, the bits of the searches, the sacrifices and the Pallas base field
proved, so it has no hypothesis: an attempt fails with probability at most `101 / 10 ^ 6`. The
limbs, the gate and the circuit are parameters and nothing is assumed of them. -/
theorem joinSplit2_profile_sim_view_exists (x : Stmt) :
    ∃ ρ, joinSplit2SimView (Fp := PallasBaseField) (p := Profile.joinSplit2 slackBits)
      (P := PadAddresses.pallasCompiled joinSplit2Addresses 30047 7 coord basis dual rho g
        fq2Quadratic 37 data pallasCanon 20 13 slots limbs gate circuit gateWeight
        bindWeight)
      fq2 Why joinSplit2Sites stmt head hdr hdrO₁ hdrO₂ frame R₀ ser serO
      (joinSplit2_dataBlocks slackBits) x ρ ≠ none := by
  have hsp : pallasStopCount (Profile.joinSplit2 slackBits) ≤ 2 ^ 16 := by
    rw [(joinSplit2_stopCounts slackBits).1]
    norm_num
  have hsf : f128StopCount (Profile.joinSplit2 slackBits) ≤ 2 ^ 16 := by
    rw [(joinSplit2_stopCounts slackBits).2]
    norm_num
  have : NeZero PALLAS_BASE_CARD := ⟨by decide⟩
  exact joinSplit2_sim_view_exists fq2 Why joinSplit2Sites stmt head hdr hdrO₁ hdrO₂ frame R₀
    ser serO (joinSplit2_dataBlocks slackBits) (joinSplit2Sites_sized slackBits)
    ((le_of_eq joinSplit2CompactBits_length).trans (by norm_num)) (by norm_num)
    joinSplit2CompactBits_le hsp hsf x PALLAS_BASE_CARD (ZMod.card _)
    (by decide +kernel) (by decide +kernel)

end JoinSplit2

/-! ## OrchardRecovery, at `2 ^ 16` words -/

section OrchardRecovery

variable {Stmt Wit HC Hd : Type} {header : Stmt → HC → Hd} (slackBits : ℕ)
  (R₀ : HeaderReading Stmt HC Hd header Geometry.orchardRecovery) (fq2 : Block → Fp64.Fq2)
  (Why : Type)
  (coord : F128 → Fin 128 → F128) (basis dual : Fin 128 → F128) (rho : F128) (g : F128ˣ)
  (data : Stmt → Wit → ℕ → Bool) (slots : ℕ)
  (limbs : Ctx Stmt (Hd × (Fin Geometry.orchardRecovery.pins → F128))
    (Fin Geometry.orchardRecovery.pins → F128) → List Limb)
  (gate : Ctx Stmt (Hd × (Fin Geometry.orchardRecovery.pins → F128))
    (Fin Geometry.orchardRecovery.pins → F128) →
    (Fin 16 → PallasBaseField) → Gate PallasBaseField)
  (circuit : Ctx Stmt (Hd × (Fin Geometry.orchardRecovery.pins → F128))
    (Fin Geometry.orchardRecovery.pins → F128) → Circuit F128)
  (gateWeight : Ctx Stmt (Hd × (Fin Geometry.orchardRecovery.pins → F128))
    (Fin Geometry.orchardRecovery.pins → F128) →
    List F128 → ℕ → F128)
  (bindWeight : Ctx Stmt (Hd × (Fin Geometry.orchardRecovery.pins → F128))
    (Fin Geometry.orchardRecovery.pins → F128) →
    List (Event (Profile.orchardRecovery slackBits) PallasBaseField Fp64.Fq2) → ℕ → F128)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 18 + 2 ^ 17)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.orchardRecovery.pins → F128)
    (Chunk (sorts PallasBaseField Fp64.Fq2)) F128 → List UInt8)
  {Aux γ : Type} (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))

/-- **The real game of OrchardRecovery.** `orchardRecoveryPallasRealGame` at the profile
`Profile.orchardRecovery`, the pad addresses `orchardRecoveryAddresses`, `33632` witness words of `2
^ 7` bits, 64 data columns, limbs of 13 digits of 20 bits, the Pallas base field and the step sites
`orchardRecoverySites`. The limbs, the gate, the circuit and the bits of the witness stay
parameters. -/
noncomputable def orchardRecoveryProfileRealGame (Satisfies : Stmt → Wit → Prop) (x : Stmt)
    (w : Wit) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  orchardRecoveryPallasRealGame (Fp := PallasBaseField) (p := Profile.orchardRecovery slackBits) R₀
    fq2 Why orchardRecoveryAddresses 33632 7 coord basis dual rho g 64 data pallasCanon 20 13 slots
    limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO orchardRecoverySites stmt head
    hdr hdrO₁ hdrO₂ frame Satisfies (orchardRecovery_dataBlocks slackBits) x w c pre post

/-- **The simulated game of OrchardRecovery.** `orchardRecoveryPallasSimGame` at the same choices.
Neither a witness nor the relation `Satisfies` is an argument. -/
noncomputable def orchardRecoveryProfileSimGame (x : Stmt) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  orchardRecoveryPallasSimGame (Fp := PallasBaseField) (p := Profile.orchardRecovery slackBits) R₀
    fq2 Why orchardRecoveryAddresses 33632 7 coord basis dual rho g 64 data pallasCanon 20 13 slots
    limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO orchardRecoverySites stmt head
    hdr hdrO₁ hdrO₂ frame (orchardRecovery_dataBlocks slackBits) x c pre post

/-- **Zero knowledge of the designed prover at the profile of OrchardRecovery: the real and the
simulated game are within `1 / 2 ^ 149`**, for at most `2 ^ 10` attempts and `2 ^ 64` queries to
each oracle before and after the proof. The games are
`keyPlainRealGame` and `keyPlainSimGame`, whose first tree has no salts as at zakura-core
`18b3a519` (see the module docstring of `KeyProfilesRom.lean`).

Statement 3 of three; not hiding given the check and not completeness. It is
`orchardRecovery_pallas_rom_numeric_successOnly_finite_security` with the profile, the
pad addresses, the integers `KeyNumbers` and the sizes of the step sites proved. The numbers of the
profile are measured at `9e958c4c` (`KeyProfiles.lean`). No digest is pinned for its key.

**The facts on the compiled circuit are assumed and proved for no circuit of Hinoki**: `hshape`,
`hread`, `hcirc`, `hrel` and the limbs `hslot`, `hpos`, `hwidth`, `hlen`, `hlimb`. The other
hypotheses: `D`, the basis is trace-dual (the basis is a parameter; `RustBasis.dualBasis` proves
`D` at the basis of the Rust); the header `hall₀`, `hn`; the
encodings `hser`, `hserO`, `hstmt`, `hhead`, `hhdr`, `hhdrO₁`, `hhdrO₂`, `hframe`; the witness `hw`;
the budgets `hc`, `hpre`, `hpost`, `hQ₁`, `hQ₃`. See the module docstring for what is not shown. -/
theorem orchardRecovery_profile_rom_finite_security
    {Satisfies : Stmt → Wit → Prop} (D : DualBasis 128 coord basis dual rho)
    (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + 13 ≤ 25)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ 20)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ 20 - 1) ^ 2 < 2 ^ 59)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ 64 * 2 ^ 16)
    (hshape : ∀ cx, (circuit cx).WellFormed 15)
    (hread : ∀ cx, (circuit cx).Below 4243968)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.orchardRecovery.pins → F128))
        (Fin Geometry.orchardRecovery.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ 23) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.orchardRecovery.pins → F128))
        (Fin Geometry.orchardRecovery.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin 16 → PallasBaseField,
        gateSum [2, 3, 4, 5, 3] 15
            ((gate cx e).table slots fun s =>
              (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    (hn : R₀.nh + 732 ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    EventClose
      (orchardRecoveryProfileRealGame slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies x w c pre post)
      (orchardRecoveryProfileSimGame slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame x
        c pre post)
      (1 / 2 ^ 149) := by
  have hread' : ∀ cx, (circuit cx).Below orchardRecoveryAddresses.firstBit := by
    rw [orchardRecoveryAddresses_starts.1]
    exact hread
  have hn' : R₀.nh + nRounds (kind (Profile.orchardRecovery slackBits)) rustCnt
      (schedule (Profile.orchardRecovery slackBits)) ≤ 2 ^ 16 := by
    rw [orchardRecovery_nRounds]
    exact hn
  exact orchardRecovery_pallas_rom_numeric_successOnly_finite_security
    (Fp := PallasBaseField) (p := Profile.orchardRecovery slackBits) R₀ fq2 Why
    orchardRecoveryAddresses 33632 7 coord basis dual rho g 64 data pallasCanon 20 13 slots
    limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO orchardRecoverySites stmt head
    hdr hdrO₁ hdrO₂ frame (orchardRecovery_dataWords slackBits) (orchardRecovery_keyNumbers
    slackBits) D (show 2 ^ 7 ≤ 128 by norm_num) (show 7 ≤ 23 by norm_num) orchardRecovery_end_le
    (by decide +kernel) hslot hpos hwidth hlen hlimb hshape hread' hcirc hrel hall₀ hser hserO
    (orchardRecoverySites_sized slackBits) orchardRecoveryCompactBits_length hn' hstmt hhead hhdr
    hhdrO₁ hhdrO₂ hframe hw hc hpre hpost hQ₁ hQ₃

/-- **Completeness of the retry policy at the profile of OrchardRecovery: the hashed prover with `c
≤ 2 ^ 10` attempts gives the observer no proof with probability at most `(115 / 10 ^ 6) ^ c + 1 / 2
^ 149`**, with no hypothesis on the positions.

Statement 2 of three, for the designed prover with the caps of the model, the pruned check and the
reject of a zero coin; it is not hiding. It is `orchardRecovery_pallas_rom_exhaustion_tier2_prob_le`
with the profile, `KeyNumbers`, the sizes of the step sites, the bits of the searches, the
sacrifices and the Pallas base field proved. The hypotheses are those of
`orchardRecovery_profile_rom_finite_security` without the observer after the proof: **the facts on
the compiled circuit are assumed and proved for no circuit of Hinoki**. -/
theorem orchardRecovery_profile_exhaustion_prob_le
    {Satisfies : Stmt → Wit → Prop} (D : DualBasis 128 coord basis dual rho)
    (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + 13 ≤ 25)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ 20)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ 20 - 1) ^ 2 < 2 ^ 59)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ 64 * 2 ^ 16)
    (hshape : ∀ cx, (circuit cx).WellFormed 15)
    (hread : ∀ cx, (circuit cx).Below 4243968)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.orchardRecovery.pins → F128))
        (Fin Geometry.orchardRecovery.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ 23) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.orchardRecovery.pins → F128))
        (Fin Geometry.orchardRecovery.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin 16 → PallasBaseField,
        gateSum [2, 3, 4, 5, 3] 15
            ((gate cx e).table slots fun s =>
              (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    (hn : R₀.nh + 732 ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (orchardRecoveryProfileRealGame slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
      gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
      Satisfies x w c pre fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure
        {some false} ≤
      (115 / 10 ^ 6) ^ c + 1 / 2 ^ 149 := by
  have hread' : ∀ cx, (circuit cx).Below orchardRecoveryAddresses.firstBit := by
    rw [orchardRecoveryAddresses_starts.1]
    exact hread
  have hn' : R₀.nh + nRounds (kind (Profile.orchardRecovery slackBits)) rustCnt
      (schedule (Profile.orchardRecovery slackBits)) ≤ 2 ^ 16 := by
    rw [orchardRecovery_nRounds]
    exact hn
  have hsp : pallasStopCount (Profile.orchardRecovery slackBits) ≤ 2 ^ 16 := by
    rw [(orchardRecovery_stopCounts slackBits).1]
    norm_num
  have hsf : f128StopCount (Profile.orchardRecovery slackBits) ≤ 2 ^ 16 := by
    rw [(orchardRecovery_stopCounts slackBits).2]
    norm_num
  have : NeZero PALLAS_BASE_CARD := ⟨by decide⟩
  exact orchardRecovery_pallas_rom_exhaustion_tier2_prob_le
    (Fp := PallasBaseField) (p := Profile.orchardRecovery slackBits) R₀ fq2 Why
    orchardRecoveryAddresses 33632 7 coord basis dual rho g 64 data pallasCanon 20 13 slots
    limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO orchardRecoverySites stmt head
    hdr hdrO₁ hdrO₂ frame (orchardRecovery_dataBlocks slackBits) (orchardRecovery_keyNumbers
    slackBits) D
    (show 2 ^ 7 ≤ 128 by norm_num) (show 7 ≤ 23 by norm_num) orchardRecovery_end_le
    (by decide +kernel) hslot hpos hwidth hlen hlimb hshape hread' hcirc hrel hall₀ hser hserO
    (orchardRecoverySites_sized slackBits)
    ((le_of_eq orchardRecoveryCompactBits_length).trans (by norm_num)) (by norm_num)
    orchardRecoveryCompactBits_le
    hn' hsp hsf hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw PALLAS_BASE_CARD (ZMod.card _)
    (by decide +kernel) (by decide +kernel) hc hpre hQ₁

/-- **The simulator at the profile of OrchardRecovery returns a view for some randomness.**
`orchardRecoverySimView` is one attempt of the simulator, a function of the statement and of its own
randomness that reads no witness; the simulated game `orchardRecoveryProfileSimGame` runs it at most
`c` times (`keyPlainSimGame_eq_run`). It is `orchardRecovery_sim_view_exists` with the profile, the
sizes of the step sites, the bits of the searches, the sacrifices and the Pallas base field proved,
so it has no hypothesis: an attempt fails with probability at most `115 / 10 ^ 6`. The limbs, the
gate and the circuit are parameters and nothing is assumed of them. -/
theorem orchardRecovery_profile_sim_view_exists (x : Stmt) :
    ∃ ρ, orchardRecoverySimView (Fp := PallasBaseField) (p := Profile.orchardRecovery slackBits)
      (P := PadAddresses.pallasCompiled orchardRecoveryAddresses 33632 7 coord basis dual rho g
        fq2Quadratic 64 data pallasCanon 20 13 slots limbs gate circuit gateWeight
        bindWeight)
      fq2 Why orchardRecoverySites stmt head hdr hdrO₁ hdrO₂ frame R₀ ser serO
      (orchardRecovery_dataBlocks slackBits) x ρ ≠ none := by
  have hsp : pallasStopCount (Profile.orchardRecovery slackBits) ≤ 2 ^ 16 := by
    rw [(orchardRecovery_stopCounts slackBits).1]
    norm_num
  have hsf : f128StopCount (Profile.orchardRecovery slackBits) ≤ 2 ^ 16 := by
    rw [(orchardRecovery_stopCounts slackBits).2]
    norm_num
  have : NeZero PALLAS_BASE_CARD := ⟨by decide⟩
  exact orchardRecovery_sim_view_exists fq2 Why orchardRecoverySites stmt head hdr hdrO₁ hdrO₂ frame
    R₀ ser serO (orchardRecovery_dataBlocks slackBits) (orchardRecoverySites_sized slackBits)
    ((le_of_eq orchardRecoveryCompactBits_length).trans (by norm_num)) (by norm_num)
    orchardRecoveryCompactBits_le hsp hsf x PALLAS_BASE_CARD (ZMod.card _)
    (by decide +kernel) (by decide +kernel)

end OrchardRecovery

/-! ## IronwoodJoinSplit with five inputs, at `2 ^ 17` words -/

section JoinSplit5

variable {Stmt Wit HC Hd : Type} {header : Stmt → HC → Hd} (slackBits : ℕ)
  (R₀ : HeaderReading Stmt HC Hd header Geometry.joinSplit5) (fq2 : Block → Fp64.Fq2) (Why : Type)
  (coord : F128 → Fin 128 → F128) (basis dual : Fin 128 → F128) (rho : F128) (g : F128ˣ)
  (data : Stmt → Wit → ℕ → Bool) (slots : ℕ)
  (limbs : Ctx Stmt (Hd × (Fin Geometry.joinSplit5.pins → F128))
    (Fin Geometry.joinSplit5.pins → F128) → List Limb)
  (gate : Ctx Stmt (Hd × (Fin Geometry.joinSplit5.pins → F128))
    (Fin Geometry.joinSplit5.pins → F128) →
    (Fin 16 → PallasBaseField) → Gate PallasBaseField)
  (circuit : Ctx Stmt (Hd × (Fin Geometry.joinSplit5.pins → F128))
    (Fin Geometry.joinSplit5.pins → F128) → Circuit F128)
  (gateWeight : Ctx Stmt (Hd × (Fin Geometry.joinSplit5.pins → F128))
    (Fin Geometry.joinSplit5.pins → F128) →
    List F128 → ℕ → F128)
  (bindWeight : Ctx Stmt (Hd × (Fin Geometry.joinSplit5.pins → F128))
    (Fin Geometry.joinSplit5.pins → F128) →
    List (Event (Profile.joinSplit5 slackBits) PallasBaseField Fp64.Fq2) → ℕ → F128)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 19 + 2 ^ 18)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.joinSplit5.pins → F128)
    (Chunk (sorts PallasBaseField Fp64.Fq2)) F128 → List UInt8)
  {Aux γ : Type} (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))

/-- **The real game of IronwoodJoinSplit with five inputs.** `joinSplit5PallasRealGame` at the
profile `Profile.joinSplit5`, the pad addresses `joinSplit5Addresses`, `68389` witness words of `2 ^
7` bits, 79 data columns, limbs of 13 digits of 20 bits, the Pallas base field and the step sites
`joinSplit5Sites`. The limbs, the gate, the circuit and the bits of the witness stay parameters. -/
noncomputable def joinSplit5ProfileRealGame (Satisfies : Stmt → Wit → Prop) (x : Stmt)
    (w : Wit) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  joinSplit5PallasRealGame (Fp := PallasBaseField) (p := Profile.joinSplit5 slackBits) R₀ fq2
    Why joinSplit5Addresses 68389 7 coord basis dual rho g 79 data pallasCanon 20 13 slots
    limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO joinSplit5Sites stmt head hdr
    hdrO₁ hdrO₂ frame Satisfies (joinSplit5_dataBlocks slackBits) x w c pre post

/-- **The simulated game of IronwoodJoinSplit with five inputs.** `joinSplit5PallasSimGame` at the
same choices. Neither a witness nor the relation `Satisfies` is an argument. -/
noncomputable def joinSplit5ProfileSimGame (x : Stmt) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  joinSplit5PallasSimGame (Fp := PallasBaseField) (p := Profile.joinSplit5 slackBits) R₀ fq2
    Why joinSplit5Addresses 68389 7 coord basis dual rho g 79 data pallasCanon 20 13 slots
    limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO joinSplit5Sites stmt head hdr
    hdrO₁ hdrO₂ frame (joinSplit5_dataBlocks slackBits) x c pre post

/-- **Zero knowledge of the designed prover at the profile of IronwoodJoinSplit with five inputs:
the real and the simulated game are within `1 / 2 ^ 149`**, for at most `2 ^ 10` attempts and `2 ^
64` queries to each oracle before and after the proof. The games are
`keyPlainRealGame` and `keyPlainSimGame`, whose first tree has no salts as at zakura-core
`18b3a519` (see the module docstring of `KeyProfilesRom.lean`).

Statement 3 of three; not hiding given the check and not completeness. It is
`joinSplit5_pallas_rom_numeric_successOnly_finite_security` with the profile, the pad
addresses, the integers `KeyNumbers` and the sizes of the step sites proved. The numbers of the
profile are measured at `9e958c4c` (`KeyProfiles.lean`). Its key is checked against a pinned digest.

**The facts on the compiled circuit are assumed and proved for no circuit of Hinoki**: `hshape`,
`hread`, `hcirc`, `hrel` and the limbs `hslot`, `hpos`, `hwidth`, `hlen`, `hlimb`. The other
hypotheses: `D`, the basis is trace-dual (the basis is a parameter; `RustBasis.dualBasis` proves
`D` at the basis of the Rust); the header `hall₀`, `hn`; the
encodings `hser`, `hserO`, `hstmt`, `hhead`, `hhdr`, `hhdrO₁`, `hhdrO₂`, `hframe`; the witness `hw`;
the budgets `hc`, `hpre`, `hpost`, `hQ₁`, `hQ₃`. See the module docstring for what is not shown. -/
theorem joinSplit5_profile_rom_finite_security
    {Satisfies : Stmt → Wit → Prop} (D : DualBasis 128 coord basis dual rho)
    (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + 13 ≤ 25)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ 20)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ 20 - 1) ^ 2 < 2 ^ 59)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ 79 * 2 ^ 16)
    (hshape : ∀ cx, (circuit cx).WellFormed 22)
    (hread : ∀ cx, (circuit cx).Below 8686208)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.joinSplit5.pins → F128))
        (Fin Geometry.joinSplit5.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ 24) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.joinSplit5.pins → F128))
        (Fin Geometry.joinSplit5.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin 16 → PallasBaseField,
        gateSum [2, 3, 4, 5, 3] 17
            ((gate cx e).table slots fun s =>
              (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    (hn : R₀.nh + 764 ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    EventClose
      (joinSplit5ProfileRealGame slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies x w c pre post)
      (joinSplit5ProfileSimGame slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame x
        c pre post)
      (1 / 2 ^ 149) := by
  have hread' : ∀ cx, (circuit cx).Below joinSplit5Addresses.firstBit := by
    rw [joinSplit5Addresses_starts.1]
    exact hread
  have hn' : R₀.nh + nRounds (kind (Profile.joinSplit5 slackBits)) rustCnt
      (schedule (Profile.joinSplit5 slackBits)) ≤ 2 ^ 16 := by
    rw [joinSplit5_nRounds]
    exact hn
  exact joinSplit5_pallas_rom_numeric_successOnly_finite_security
    (Fp := PallasBaseField) (p := Profile.joinSplit5 slackBits) R₀ fq2 Why
    joinSplit5Addresses 68389 7 coord basis dual rho g 79 data pallasCanon 20 13 slots
    limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO joinSplit5Sites stmt head hdr
    hdrO₁ hdrO₂ frame (joinSplit5_dataWords slackBits) (joinSplit5_keyNumbers slackBits) D
    (show 2 ^ 7 ≤ 128 by norm_num) (show 7 ≤ 24 by norm_num) joinSplit5_end_le
    (by decide +kernel) hslot hpos hwidth hlen hlimb hshape hread' hcirc hrel hall₀ hser hserO
    (joinSplit5Sites_sized slackBits) joinSplit5CompactBits_length hn' hstmt hhead hhdr hhdrO₁
    hhdrO₂ hframe hw hc hpre hpost hQ₁ hQ₃

/-- **Completeness of the retry policy at the profile of IronwoodJoinSplit with five inputs: the
hashed prover with `c ≤ 2 ^ 10` attempts gives the observer no proof with probability at most `(30 /
10 ^ 6) ^ c + 1 / 2 ^ 149`**, with no hypothesis on the positions.

Statement 2 of three, for the designed prover with the caps of the model, the pruned check and the
reject of a zero coin; it is not hiding. It is `joinSplit5_pallas_rom_exhaustion_tier2_prob_le` with
the profile, `KeyNumbers`, the sizes of the step sites, the bits of the searches, the sacrifices and
the Pallas base field proved. The hypotheses are those of `joinSplit5_profile_rom_finite_security`
without the observer after the proof: **the facts on the compiled circuit are assumed and proved for
no circuit of Hinoki**. -/
theorem joinSplit5_profile_exhaustion_prob_le
    {Satisfies : Stmt → Wit → Prop} (D : DualBasis 128 coord basis dual rho)
    (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + 13 ≤ 25)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ 20)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ 20 - 1) ^ 2 < 2 ^ 59)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ 79 * 2 ^ 16)
    (hshape : ∀ cx, (circuit cx).WellFormed 22)
    (hread : ∀ cx, (circuit cx).Below 8686208)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.joinSplit5.pins → F128))
        (Fin Geometry.joinSplit5.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ 24) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.joinSplit5.pins → F128))
        (Fin Geometry.joinSplit5.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin 16 → PallasBaseField,
        gateSum [2, 3, 4, 5, 3] 17
            ((gate cx e).table slots fun s =>
              (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    (hn : R₀.nh + 764 ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (joinSplit5ProfileRealGame slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
      gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
      Satisfies x w c pre fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure
        {some false} ≤
      (30 / 10 ^ 6) ^ c + 1 / 2 ^ 149 := by
  have hread' : ∀ cx, (circuit cx).Below joinSplit5Addresses.firstBit := by
    rw [joinSplit5Addresses_starts.1]
    exact hread
  have hn' : R₀.nh + nRounds (kind (Profile.joinSplit5 slackBits)) rustCnt
      (schedule (Profile.joinSplit5 slackBits)) ≤ 2 ^ 16 := by
    rw [joinSplit5_nRounds]
    exact hn
  have hsp : pallasStopCount (Profile.joinSplit5 slackBits) ≤ 2 ^ 16 := by
    rw [(joinSplit5_stopCounts slackBits).1]
    norm_num
  have hsf : f128StopCount (Profile.joinSplit5 slackBits) ≤ 2 ^ 16 := by
    rw [(joinSplit5_stopCounts slackBits).2]
    norm_num
  have : NeZero PALLAS_BASE_CARD := ⟨by decide⟩
  exact joinSplit5_pallas_rom_exhaustion_tier2_prob_le
    (Fp := PallasBaseField) (p := Profile.joinSplit5 slackBits) R₀ fq2 Why
    joinSplit5Addresses 68389 7 coord basis dual rho g 79 data pallasCanon 20 13 slots
    limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO joinSplit5Sites stmt head hdr
    hdrO₁ hdrO₂ frame (joinSplit5_dataBlocks slackBits) (joinSplit5_keyNumbers slackBits) D
    (show 2 ^ 7 ≤ 128 by norm_num) (show 7 ≤ 24 by norm_num) joinSplit5_end_le
    (by decide +kernel) hslot hpos hwidth hlen hlimb hshape hread' hcirc hrel hall₀ hser hserO
    (joinSplit5Sites_sized slackBits)
    ((le_of_eq joinSplit5CompactBits_length).trans (by norm_num)) (by norm_num)
    joinSplit5CompactBits_le
    hn' hsp hsf hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw PALLAS_BASE_CARD (ZMod.card _)
    (by decide +kernel) (by decide +kernel) hc hpre hQ₁

/-- **The simulator at the profile of IronwoodJoinSplit with five inputs returns a view for some
randomness.** `joinSplit5SimView` is one attempt of the simulator, a function of the statement and
of its own randomness that reads no witness; the simulated game `joinSplit5ProfileSimGame` runs it
at most `c` times (`keyPlainSimGame_eq_run`). It is `joinSplit5_sim_view_exists` with the profile,
the sizes of the step sites, the bits of the searches, the sacrifices and the Pallas base field
proved, so it has no hypothesis: an attempt fails with probability at most `30 / 10 ^ 6`. The limbs,
the gate and the circuit are parameters and nothing is assumed of them. -/
theorem joinSplit5_profile_sim_view_exists (x : Stmt) :
    ∃ ρ, joinSplit5SimView (Fp := PallasBaseField) (p := Profile.joinSplit5 slackBits)
      (P := PadAddresses.pallasCompiled joinSplit5Addresses 68389 7 coord basis dual rho g
        fq2Quadratic 79 data pallasCanon 20 13 slots limbs gate circuit gateWeight
        bindWeight)
      fq2 Why joinSplit5Sites stmt head hdr hdrO₁ hdrO₂ frame R₀ ser serO
      (joinSplit5_dataBlocks slackBits) x ρ ≠ none := by
  have hsp : pallasStopCount (Profile.joinSplit5 slackBits) ≤ 2 ^ 16 := by
    rw [(joinSplit5_stopCounts slackBits).1]
    norm_num
  have hsf : f128StopCount (Profile.joinSplit5 slackBits) ≤ 2 ^ 16 := by
    rw [(joinSplit5_stopCounts slackBits).2]
    norm_num
  have : NeZero PALLAS_BASE_CARD := ⟨by decide⟩
  exact joinSplit5_sim_view_exists fq2 Why joinSplit5Sites stmt head hdr hdrO₁ hdrO₂ frame R₀
    ser serO (joinSplit5_dataBlocks slackBits) (joinSplit5Sites_sized slackBits)
    ((le_of_eq joinSplit5CompactBits_length).trans (by norm_num)) (by norm_num)
    joinSplit5CompactBits_le hsp hsf x PALLAS_BASE_CARD (ZMod.card _)
    (by decide +kernel) (by decide +kernel)

end JoinSplit5

/-! ## SaplingRecovery, at `2 ^ 16` words -/

section SaplingRecovery

variable {Stmt Wit HC Hd : Type} {header : Stmt → HC → Hd} (slackBits : ℕ)
  (R₀ : HeaderReading Stmt HC Hd header Geometry.saplingRecovery) (fq2 : Block → Fp64.Fq2)
  (Why : Type)
  (coord : F128 → Fin 128 → F128) (basis dual : Fin 128 → F128) (rho : F128) (g : F128ˣ)
  (data : Stmt → Wit → ℕ → Bool) (slots : ℕ)
  (limbs : Ctx Stmt (Hd × (Fin Geometry.saplingRecovery.pins → F128))
    (Fin Geometry.saplingRecovery.pins → F128) → List Limb)
  (gate : Ctx Stmt (Hd × (Fin Geometry.saplingRecovery.pins → F128))
    (Fin Geometry.saplingRecovery.pins → F128) →
    (Fin 16 → PallasBaseField) → Gate PallasBaseField)
  (circuit : Ctx Stmt (Hd × (Fin Geometry.saplingRecovery.pins → F128))
    (Fin Geometry.saplingRecovery.pins → F128) → Circuit F128)
  (gateWeight : Ctx Stmt (Hd × (Fin Geometry.saplingRecovery.pins → F128))
    (Fin Geometry.saplingRecovery.pins → F128) →
    List F128 → ℕ → F128)
  (bindWeight : Ctx Stmt (Hd × (Fin Geometry.saplingRecovery.pins → F128))
    (Fin Geometry.saplingRecovery.pins → F128) →
    List (Event (Profile.saplingRecovery slackBits) PallasBaseField Fp64.Fq2) → ℕ → F128)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 18 + 2 ^ 17)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.saplingRecovery.pins → F128)
    (Chunk (sorts PallasBaseField Fp64.Fq2)) F128 → List UInt8)
  {Aux γ : Type} (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))

/-- **The real game of SaplingRecovery.** `saplingRecoveryPallasRealGame` at the profile
`Profile.saplingRecovery`, the pad addresses `saplingRecoveryAddresses`, `51037` witness words of `2
^ 7` bits, 98 data columns, limbs of 13 digits of 20 bits, the Pallas base field and the step sites
`saplingRecoverySites`. The limbs, the gate, the circuit and the bits of the witness stay
parameters. -/
noncomputable def saplingRecoveryProfileRealGame (Satisfies : Stmt → Wit → Prop) (x : Stmt)
    (w : Wit) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  saplingRecoveryPallasRealGame (Fp := PallasBaseField) (p := Profile.saplingRecovery slackBits) R₀
    fq2 Why saplingRecoveryAddresses 51037 7 coord basis dual rho g 98 data pallasCanon 20 13 slots
    limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO saplingRecoverySites stmt head
    hdr hdrO₁ hdrO₂ frame Satisfies (saplingRecovery_dataBlocks slackBits) x w c pre post

/-- **The simulated game of SaplingRecovery.** `saplingRecoveryPallasSimGame` at the same choices.
Neither a witness nor the relation `Satisfies` is an argument. -/
noncomputable def saplingRecoveryProfileSimGame (x : Stmt) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  saplingRecoveryPallasSimGame (Fp := PallasBaseField) (p := Profile.saplingRecovery slackBits) R₀
    fq2 Why saplingRecoveryAddresses 51037 7 coord basis dual rho g 98 data pallasCanon 20 13 slots
    limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO saplingRecoverySites stmt head
    hdr hdrO₁ hdrO₂ frame (saplingRecovery_dataBlocks slackBits) x c pre post

/-- **Zero knowledge of the designed prover at the profile of SaplingRecovery: the real and the
simulated game are within `1 / 2 ^ 149`**, for at most `2 ^ 10` attempts and `2 ^ 64` queries to
each oracle before and after the proof. The games are
`keyPlainRealGame` and `keyPlainSimGame`, whose first tree has no salts as at zakura-core
`18b3a519` (see the module docstring of `KeyProfilesRom.lean`).

Statement 3 of three; not hiding given the check and not completeness. It is
`saplingRecovery_pallas_rom_numeric_successOnly_finite_security` with the profile, the
pad addresses, the integers `KeyNumbers` and the sizes of the step sites proved. The numbers of the
profile are measured at `9e958c4c` (`KeyProfiles.lean`). No digest is pinned for its key.

**One product, with its own sacrifice.** The profile is below the four products of the product
sumcheck (`saplingRecovery_unbatched`): the step list has no rows 7 to 9, and the product of row 5
has six pad words and the three checks of its sacrifice (`PallasRows.lean`, "The two branches of the
products").

**The cap of `2 ^ 16` on a search of the compact proof is of the model alone at this key.** The
relation has no selection, so the Rust does not cap these searches (`compact_opening_work`,
`circuit/relation/mod.rs:710-712`; `pcs/mod.rs:553-560`; read at `8fd5d966`), and `Site.work` caps
each of them at `2 ^ 16`. The bound is between the two modelled games, and both have the cap. A
prover without it differs from the modelled one with probability at most `2 ^ 10 * 370 / 2 ^ 184`, a
search of at most 9 bits passing `2 ^ 16` nonces with probability at most `e ^ -128`; **that
distance is in no theorem.**

**The facts on the compiled circuit are assumed and proved for no circuit of Hinoki**: `hshape`,
`hread`, `hcirc`, `hrel` and the limbs `hslot`, `hpos`, `hwidth`, `hlen`, `hlimb`. The other
hypotheses: `D`, the basis is trace-dual (the basis is a parameter; `RustBasis.dualBasis` proves
`D` at the basis of the Rust); the header `hall₀`, `hn`; the
encodings `hser`, `hserO`, `hstmt`, `hhead`, `hhdr`, `hhdrO₁`, `hhdrO₂`, `hframe`; the witness `hw`;
the budgets `hc`, `hpre`, `hpost`, `hQ₁`, `hQ₃`. See the module docstring for what is not shown. -/
theorem saplingRecovery_profile_rom_finite_security
    {Satisfies : Stmt → Wit → Prop} (D : DualBasis 128 coord basis dual rho)
    (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + 13 ≤ 25)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ 20)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ 20 - 1) ^ 2 < 2 ^ 59)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ 98 * 2 ^ 16)
    (hshape : ∀ cx, (circuit cx).WellFormed 16)
    (hread : ∀ cx, (circuit cx).Below 6488704)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.saplingRecovery.pins → F128))
        (Fin Geometry.saplingRecovery.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ 23) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.saplingRecovery.pins → F128))
        (Fin Geometry.saplingRecovery.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin 16 → PallasBaseField,
        gateSum [2] 17
            ((gate cx e).table slots fun s =>
              (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    (hn : R₀.nh + 720 ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    EventClose
      (saplingRecoveryProfileRealGame slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies x w c pre post)
      (saplingRecoveryProfileSimGame slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame x
        c pre post)
      (1 / 2 ^ 149) := by
  have hread' : ∀ cx, (circuit cx).Below saplingRecoveryAddresses.firstBit := by
    rw [saplingRecoveryAddresses_starts.1]
    exact hread
  have hn' : R₀.nh + nRounds (kind (Profile.saplingRecovery slackBits)) rustCnt
      (schedule (Profile.saplingRecovery slackBits)) ≤ 2 ^ 16 := by
    rw [saplingRecovery_nRounds]
    exact hn
  exact saplingRecovery_pallas_rom_numeric_successOnly_finite_security
    (Fp := PallasBaseField) (p := Profile.saplingRecovery slackBits) R₀ fq2 Why
    saplingRecoveryAddresses 51037 7 coord basis dual rho g 98 data pallasCanon 20 13 slots
    limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO saplingRecoverySites stmt head
    hdr hdrO₁ hdrO₂ frame (saplingRecovery_dataWords slackBits) (saplingRecovery_keyNumbers
    slackBits) D (show 2 ^ 7 ≤ 128 by norm_num) (show 7 ≤ 23 by norm_num) saplingRecovery_end_le
    (by decide +kernel) hslot hpos hwidth hlen hlimb hshape hread' hcirc hrel hall₀ hser hserO
    (saplingRecoverySites_sized slackBits) saplingRecoveryCompactBits_length hn' hstmt hhead hhdr
    hhdrO₁ hhdrO₂ hframe hw hc hpre hpost hQ₁ hQ₃

/-- **Completeness of the retry policy at the profile of SaplingRecovery: the hashed prover with `c
≤ 2 ^ 10` attempts gives the observer no proof with probability at most `(160 / 10 ^ 6) ^ c + 1 / 2
^ 149`**, with no hypothesis on the positions.

Statement 2 of three, for the designed prover with the caps of the model, the pruned check and the
reject of a zero coin; it is not hiding. It is `saplingRecovery_pallas_rom_exhaustion_tier2_prob_le`
with the profile, `KeyNumbers`, the sizes of the step sites, the bits of the searches, the
sacrifices and the Pallas base field proved. The hypotheses are those of
`saplingRecovery_profile_rom_finite_security` without the observer after the proof: **the facts on
the compiled circuit are assumed and proved for no circuit of Hinoki**.

**The cap of `2 ^ 16` on a search of the compact proof is of the model alone at this key.** The
relation has no selection, so the Rust does not cap these searches (`compact_opening_work`,
`circuit/relation/mod.rs:710-712`; `pcs/mod.rs:553-560`; read at `8fd5d966`), and `Site.work` caps
each of them at `2 ^ 16`. **The bound counts the cap as a failed attempt**: the modelled attempt
stops at it with probability at most `370 / 2 ^ 184`, which is inside `160 / 10 ^ 6`, where the Rust
would go on. The bound is for the modelled prover; what it gives for a prover without the cap is in
no theorem. -/
theorem saplingRecovery_profile_exhaustion_prob_le
    {Satisfies : Stmt → Wit → Prop} (D : DualBasis 128 coord basis dual rho)
    (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + 13 ≤ 25)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ 20)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ 20 - 1) ^ 2 < 2 ^ 59)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ 98 * 2 ^ 16)
    (hshape : ∀ cx, (circuit cx).WellFormed 16)
    (hread : ∀ cx, (circuit cx).Below 6488704)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.saplingRecovery.pins → F128))
        (Fin Geometry.saplingRecovery.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ 23) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.saplingRecovery.pins → F128))
        (Fin Geometry.saplingRecovery.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin 16 → PallasBaseField,
        gateSum [2] 17
            ((gate cx e).table slots fun s =>
              (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    (hn : R₀.nh + 720 ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (saplingRecoveryProfileRealGame slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
      gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
      Satisfies x w c pre fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure
        {some false} ≤
      (160 / 10 ^ 6) ^ c + 1 / 2 ^ 149 := by
  have hread' : ∀ cx, (circuit cx).Below saplingRecoveryAddresses.firstBit := by
    rw [saplingRecoveryAddresses_starts.1]
    exact hread
  have hn' : R₀.nh + nRounds (kind (Profile.saplingRecovery slackBits)) rustCnt
      (schedule (Profile.saplingRecovery slackBits)) ≤ 2 ^ 16 := by
    rw [saplingRecovery_nRounds]
    exact hn
  have hsp : pallasStopCount (Profile.saplingRecovery slackBits) ≤ 2 ^ 16 := by
    rw [(saplingRecovery_stopCounts slackBits).1]
    norm_num
  have hsf : f128StopCount (Profile.saplingRecovery slackBits) ≤ 2 ^ 16 := by
    rw [(saplingRecovery_stopCounts slackBits).2]
    norm_num
  have : NeZero PALLAS_BASE_CARD := ⟨by decide⟩
  exact saplingRecovery_pallas_rom_exhaustion_tier2_prob_le
    (Fp := PallasBaseField) (p := Profile.saplingRecovery slackBits) R₀ fq2 Why
    saplingRecoveryAddresses 51037 7 coord basis dual rho g 98 data pallasCanon 20 13 slots
    limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO saplingRecoverySites stmt head
    hdr hdrO₁ hdrO₂ frame (saplingRecovery_dataBlocks slackBits) (saplingRecovery_keyNumbers
    slackBits) D
    (show 2 ^ 7 ≤ 128 by norm_num) (show 7 ≤ 23 by norm_num) saplingRecovery_end_le
    (by decide +kernel) hslot hpos hwidth hlen hlimb hshape hread' hcirc hrel hall₀ hser hserO
    (saplingRecoverySites_sized slackBits)
    ((le_of_eq saplingRecoveryCompactBits_length).trans (by norm_num)) (by norm_num)
    saplingRecoveryCompactBits_le
    hn' hsp hsf hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw PALLAS_BASE_CARD (ZMod.card _)
    (by decide +kernel) (by decide +kernel) hc hpre hQ₁

/-- **The simulator at the profile of SaplingRecovery returns a view for some randomness.**
`saplingRecoverySimView` is one attempt of the simulator, a function of the statement and of its own
randomness that reads no witness; the simulated game `saplingRecoveryProfileSimGame` runs it at most
`c` times (`keyPlainSimGame_eq_run`). It is `saplingRecovery_sim_view_exists` with the profile, the
sizes of the step sites, the bits of the searches, the sacrifices and the Pallas base field proved,
so it has no hypothesis: an attempt fails with probability at most `160 / 10 ^ 6`. The limbs, the
gate and the circuit are parameters and nothing is assumed of them. -/
theorem saplingRecovery_profile_sim_view_exists (x : Stmt) :
    ∃ ρ, saplingRecoverySimView (Fp := PallasBaseField) (p := Profile.saplingRecovery slackBits)
      (P := PadAddresses.pallasCompiled saplingRecoveryAddresses 51037 7 coord basis dual rho g
        fq2Quadratic 98 data pallasCanon 20 13 slots limbs gate circuit gateWeight
        bindWeight)
      fq2 Why saplingRecoverySites stmt head hdr hdrO₁ hdrO₂ frame R₀ ser serO
      (saplingRecovery_dataBlocks slackBits) x ρ ≠ none := by
  have hsp : pallasStopCount (Profile.saplingRecovery slackBits) ≤ 2 ^ 16 := by
    rw [(saplingRecovery_stopCounts slackBits).1]
    norm_num
  have hsf : f128StopCount (Profile.saplingRecovery slackBits) ≤ 2 ^ 16 := by
    rw [(saplingRecovery_stopCounts slackBits).2]
    norm_num
  have : NeZero PALLAS_BASE_CARD := ⟨by decide⟩
  exact saplingRecovery_sim_view_exists fq2 Why saplingRecoverySites stmt head hdr hdrO₁ hdrO₂ frame
    R₀ ser serO (saplingRecovery_dataBlocks slackBits) (saplingRecoverySites_sized slackBits)
    ((le_of_eq saplingRecoveryCompactBits_length).trans (by norm_num)) (by norm_num)
    saplingRecoveryCompactBits_le hsp hsf x PALLAS_BASE_CARD (ZMod.card _)
    (by decide +kernel) (by decide +kernel)

end SaplingRecovery

/-! ## The key switch authorization, at `2 ^ 13` words -/

section KeySwitchKey

variable {Stmt Wit HC Hd : Type} {header : Stmt → HC → Hd} (slackBits : ℕ)
  (R₀ : HeaderReading Stmt HC Hd header Geometry.keySwitch) (fq2 : Block → Fp64.Fq2) (Why : Type)
  (coord : F128 → Fin 128 → F128) (basis dual : Fin 128 → F128) (rho : F128) (g : F128ˣ)
  (data : Stmt → Wit → ℕ → Bool) (slots : ℕ)
  (limbs : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
    (Fin Geometry.keySwitch.pins → F128) → List Limb)
  (gate : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
    (Fin Geometry.keySwitch.pins → F128) →
    (Fin 11 → PallasBaseField) → Gate PallasBaseField)
  (circuit : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
    (Fin Geometry.keySwitch.pins → F128) → Circuit F128)
  (gateWeight : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
    (Fin Geometry.keySwitch.pins → F128) →
    List F128 → ℕ → F128)
  (bindWeight : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
    (Fin Geometry.keySwitch.pins → F128) →
    List (Event (Profile.keySwitchKey slackBits) PallasBaseField Fp64.Fq2) → ℕ → F128)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 13 + 2 ^ 13)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.keySwitch.pins → F128)
    (Chunk (sorts PallasBaseField Fp64.Fq2)) F128 → List UInt8)
  {Aux γ : Type} (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))

variable [chk : PublicCheck keySwitchS] in
/-- `keySwitchKeyProfileRealGame` with `Decoder.goodChk`, the check of a `PublicCheck`, in place of
`Decoder.good`. `keySwitchKeyProfileRealGame` is the case `PublicCheck.pruned`
(`keySwitchKeyProfileRealGameChk_pruned`). -/
noncomputable def keySwitchKeyProfileRealGameChk (Satisfies : Stmt → Wit → Prop) (x : Stmt)
    (w : Wit) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  keySwitchPallasRealGameChk (Fp := PallasBaseField) (p := Profile.keySwitchKey slackBits) R₀ fq2
    Why keySwitchKeyAddresses 2941 7 coord basis dual rho g 16 data pallasCanon 20 13 slots
    limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO keySwitchKeySites stmt head hdr
    hdrO₁ hdrO₂ frame Satisfies (keySwitchKey_words_le slackBits) x w c pre post

/-- **The real game of the key switch authorization.** `keySwitchPallasRealGame` at the profile
`Profile.keySwitchKey`, the pad addresses `keySwitchKeyAddresses`, `2941` witness words of `2 ^ 7`
bits, 16 data columns, limbs of 13 digits of 20 bits, the Pallas base field and the step sites
`keySwitchKeySites`. The limbs, the gate, the circuit and the bits of the witness stay parameters.
-/
noncomputable def keySwitchKeyProfileRealGame (Satisfies : Stmt → Wit → Prop) (x : Stmt)
    (w : Wit) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  keySwitchPallasRealGame (Fp := PallasBaseField) (p := Profile.keySwitchKey slackBits) R₀ fq2
    Why keySwitchKeyAddresses 2941 7 coord basis dual rho g 16 data pallasCanon 20 13 slots
    limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO keySwitchKeySites stmt head hdr
    hdrO₁ hdrO₂ frame Satisfies (keySwitchKey_words_le slackBits) x w c pre post

/-- At the pruned check, `keySwitchKeyProfileRealGameChk` is `keySwitchKeyProfileRealGame`. -/
theorem keySwitchKeyProfileRealGameChk_pruned (Satisfies : Stmt → Wit → Prop) (x : Stmt)
    (w : Wit) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    keySwitchKeyProfileRealGameChk (chk := PublicCheck.pruned keySwitchS) slackBits R₀ fq2 Why coord
        basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO
        stmt head hdr hdrO₁ hdrO₂ frame Satisfies x w c pre post =
      keySwitchKeyProfileRealGame slackBits R₀ fq2 Why coord basis dual rho g data slots limbs gate
        circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies x w c pre post :=
  rfl

variable [chk : PublicCheck keySwitchS] in
/-- `keySwitchKeyProfileSimGame` with `Decoder.goodChk`, the check of a `PublicCheck`, in place of
`Decoder.good`. `keySwitchKeyProfileSimGame` is the case `PublicCheck.pruned`. -/
noncomputable def keySwitchKeyProfileSimGameChk (x : Stmt) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  keySwitchPallasSimGameChk (Fp := PallasBaseField) (p := Profile.keySwitchKey slackBits) R₀ fq2
    Why keySwitchKeyAddresses 2941 7 coord basis dual rho g 16 data pallasCanon 20 13 slots
    limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO keySwitchKeySites stmt head hdr
    hdrO₁ hdrO₂ frame (keySwitchKey_words_le slackBits) x c pre post

/-- **The simulated game of the key switch authorization.** `keySwitchPallasSimGame` at the same
choices. Neither a witness nor the relation `Satisfies` is an argument. -/
noncomputable def keySwitchKeyProfileSimGame (x : Stmt) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  keySwitchKeyProfileSimGameChk (chk := PublicCheck.pruned keySwitchS) slackBits R₀ fq2 Why coord
    basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt
    head hdr hdrO₁ hdrO₂ frame x c pre post

variable [chk : PublicCheck keySwitchS] in
/-- `keySwitchKey_profile_rom_finite_security` for the check of a `PublicCheck`: the same statement
with `Decoder.goodChk` in place of `Decoder.good`. `keySwitchKey_profile_rom_finite_security` is the
case `PublicCheck.pruned`. -/
theorem keySwitchKey_profile_rom_chk_finite_security
    {Satisfies : Stmt → Wit → Prop} (D : DualBasis 128 coord basis dual rho)
    (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + 13 ≤ 25)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ 20)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ 20 - 1) ^ 2 < 2 ^ 55)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ 16 * 2 ^ 14)
    (hshape : ∀ cx, (circuit cx).WellFormed 17)
    (hread : ∀ cx, (circuit cx).Below 357248)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
        (Fin Geometry.keySwitch.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ 20) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
        (Fin Geometry.keySwitch.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin 11 → PallasBaseField,
        gateSum [2] 11
            ((gate cx e).table slots fun s =>
              (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    (hn : R₀.nh + 614 ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    EventClose
      (keySwitchKeyProfileRealGameChk slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies x w c pre post)
      (keySwitchKeyProfileSimGameChk slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame x
        c pre post)
      (1 / 2 ^ 152) := by
  have hread' : ∀ cx, (circuit cx).Below keySwitchKeyAddresses.firstBit := by
    rw [keySwitchKeyAddresses_starts.1]
    exact hread
  have hn' : R₀.nh + nRounds (kind (Profile.keySwitchKey slackBits)) rustCnt
      (schedule (Profile.keySwitchKey slackBits)) ≤ 2 ^ 16 := by
    rw [keySwitchKey_nRounds]
    exact hn
  exact keySwitchKey_pallas_rom_numeric_successOnly_chk_finite_security
    (Fp := PallasBaseField) (p := Profile.keySwitchKey slackBits) R₀ fq2 Why
    keySwitchKeyAddresses 2941 7 coord basis dual rho g 16 data pallasCanon 20 13 slots
    limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO keySwitchKeySites stmt head hdr
    hdrO₁ hdrO₂ frame (keySwitchKey_dataWords slackBits) (keySwitchKey_keyNumbers slackBits) D
    (show 2 ^ 7 ≤ 128 by norm_num) (show 7 ≤ 20 by norm_num) keySwitchKey_end_le
    (by decide +kernel) hslot hpos hwidth hlen hlimb hshape hread' hcirc hrel hall₀ hser hserO
    (keySwitchKeySites_sized slackBits) keySwitchKeyCompactBits_length hn' hstmt hhead hhdr hhdrO₁
    hhdrO₂ hframe hw hc hpre hpost hQ₁ hQ₃

/-- **Zero knowledge of the designed prover at the profile of the key switch authorization: the real
and the simulated game are within `1 / 2 ^ 152`**, for at most `2 ^ 10` attempts and `2 ^ 64`
queries to each oracle before and after the proof. The games are
`keyPlainRealGame` and `keyPlainSimGame`, whose first tree has no salts as at zakura-core
`18b3a519` (see the module docstring of `KeyProfilesRom.lean`).

Statement 3 of three; not hiding given the check and not completeness. It is
`keySwitchKey_pallas_rom_numeric_successOnly_finite_security` with the profile, the pad addresses,
the integers `KeyNumbers` and the sizes of the step sites proved. The numbers of the profile are
measured at `8fd5d966`, and the same at `9e958c4c` (`KeyProfiles.lean`). Its key is checked
against a pinned digest.

**One product, with its own sacrifice.** The profile is below the four products of the product
sumcheck (`keySwitchKey_unbatched`): the step list has no rows 7 to 9, and the product of row 5 has
six pad words and the three checks of its sacrifice (`PallasRows.lean`, "The two branches of the
products").

**The cap of `2 ^ 16` on a search of the compact proof is of the model alone at this key.** The
relation has no selection, so the Rust does not cap these searches (`compact_opening_work`,
`circuit/relation/mod.rs:710-712`; `pcs/mod.rs:553-560`; read at `8fd5d966`), and `Site.work` caps
each of them at `2 ^ 16`. The bound is between the two modelled games, and both have the cap. A
prover without it differs from the modelled one with probability at most `2 ^ 10 * 300 / 2 ^ 184`, a
search of at most 9 bits passing `2 ^ 16` nonces with probability at most `e ^ -128`; **that
distance is in no theorem.**

**This theorem says nothing on completeness.** Completeness of the retry policy at this key is
`keySwitchKey_profile_exhaustion_prob_le` (`KeyProfilesSwitchDegree.lean`): no hypothesis on the
positions, and a weak constant, `2601 / 10 ^ 4` per attempt.

**The facts on the compiled circuit are assumed and proved for no circuit of Hinoki**: `hshape`,
`hread`, `hcirc`, `hrel` and the limbs `hslot`, `hpos`, `hwidth`, `hlen`, `hlimb`. The other
hypotheses: `D`, the basis is trace-dual (the basis is a parameter; `RustBasis.dualBasis` proves
`D` at the basis of the Rust); the header `hall₀`, `hn`; the
encodings `hser`, `hserO`, `hstmt`, `hhead`, `hhdr`, `hhdrO₁`, `hhdrO₂`, `hframe`; the witness `hw`;
the budgets `hc`, `hpre`, `hpost`, `hQ₁`, `hQ₃`. See the module docstring for what is not shown. -/
theorem keySwitchKey_profile_rom_finite_security
    {Satisfies : Stmt → Wit → Prop} (D : DualBasis 128 coord basis dual rho)
    (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + 13 ≤ 25)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ 20)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ 20 - 1) ^ 2 < 2 ^ 55)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ 16 * 2 ^ 14)
    (hshape : ∀ cx, (circuit cx).WellFormed 17)
    (hread : ∀ cx, (circuit cx).Below 357248)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
        (Fin Geometry.keySwitch.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ 20) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
        (Fin Geometry.keySwitch.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin 11 → PallasBaseField,
        gateSum [2] 11
            ((gate cx e).table slots fun s =>
              (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    (hn : R₀.nh + 614 ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    EventClose
      (keySwitchKeyProfileRealGame slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies x w c pre post)
      (keySwitchKeyProfileSimGame slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame x
        c pre post)
      (1 / 2 ^ 152) :=
  keySwitchKey_profile_rom_chk_finite_security (chk := PublicCheck.pruned keySwitchS) slackBits R₀
    fq2 Why coord basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂
    ser serO stmt head hdr hdrO₁ hdrO₂ frame D hslot hpos hwidth hlen hlimb hshape hread hcirc hrel
    hall₀ hser hserO hn hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hc hpre hpost hQ₁ hQ₃

end KeySwitchKey

/-! ## The hypotheses hold together at each profile -/

section Instances

variable (slackBits : ℕ) (basis dual : Fin 128 → F128) (rho : F128) {Aux γ : Type}

/-- The real game of the artificial instance at the profile of IronwoodJoinSplit with two inputs:
`joinSplit2ProfileRealGame` for the statement and the witness `()`, the relation `True`, the empty
circuit, the zero gate, no limb, the header of the binding points alone and empty encodings. -/
noncomputable def joinSplit2InstanceReal (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  joinSplit2ProfileRealGame (Stmt := Unit) (Wit := Unit) slackBits
    (pointsReading (Stmt := Unit) Geometry.joinSplit2) (fun _ => 0) Unit
    (fun x i => Trace.tr 128 (dual i * x)) basis dual rho 1 (fun _ _ _ => false) 0 (fun _ => [])
    (fun _ _ => ⟨fun _ => 0, 0, fun _ _ _ _ => 0⟩) (fun _ => emptyCircuit) (fun _ _ _ => 0)
    (fun _ _ _ => 0) (fun _ _ => []) (fun _ _ => []) (fun _ => []) (fun _ => []) [] []
    (fun _ _ _ => []) (fun _ _ => []) (fun _ _ => []) (fun _ => []) (fun _ _ => True) () () c
    pre post

/-- The simulated game of the artificial instance at the profile of IronwoodJoinSplit with two
inputs: `joinSplit2ProfileSimGame` at the same choices. -/
noncomputable def joinSplit2InstanceSim (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  joinSplit2ProfileSimGame (Stmt := Unit) (Wit := Unit) slackBits
    (pointsReading (Stmt := Unit) Geometry.joinSplit2) (fun _ => 0) Unit
    (fun x i => Trace.tr 128 (dual i * x)) basis dual rho 1 (fun _ _ _ => false) 0 (fun _ => [])
    (fun _ _ => ⟨fun _ => 0, 0, fun _ _ _ _ => 0⟩) (fun _ => emptyCircuit) (fun _ _ _ => 0)
    (fun _ _ _ => 0) (fun _ _ => []) (fun _ _ => []) (fun _ => []) (fun _ => []) [] []
    (fun _ _ _ => []) (fun _ _ => []) (fun _ _ => []) (fun _ => []) () c pre post

/-- The two games of the artificial instance at the profile of IronwoodJoinSplit with two inputs are
within `1 / 2 ^ 149`: `joinSplit2_profile_rom_finite_security` with every hypothesis but the
trace-dual basis proved. The facts on the circuit hold because the circuit has no gate and the
Pallas gate is zero; nothing follows for a circuit that constrains its bits. -/
theorem joinSplit2_instance_rom_finite_security
    (D : DualBasis 128 (fun x i => Trace.tr 128 (dual i * x)) basis dual rho) {c : ℕ}
    (hc : c ≤ 2 ^ 10) {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    EventClose (joinSplit2InstanceReal slackBits basis dual rho c pre post)
      (joinSplit2InstanceSim slackBits basis dual rho c pre post) (1 / 2 ^ 149) :=
  joinSplit2_profile_rom_finite_security (Stmt := Unit) (Wit := Unit) slackBits
    (pointsReading (Stmt := Unit) Geometry.joinSplit2) (fun _ => 0) Unit
    (fun x i => Trace.tr 128 (dual i * x)) basis dual rho 1 (fun _ _ _ => false) 0 (fun _ => [])
    (fun _ _ => ⟨fun _ => 0, 0, fun _ _ _ _ => 0⟩) (fun _ => emptyCircuit) (fun _ _ _ => 0)
    (fun _ _ _ => 0) (fun _ _ => []) (fun _ _ => []) (fun _ => []) (fun _ => []) [] []
    (fun _ _ _ => []) (fun _ _ => []) (fun _ _ => []) (fun _ => [])
    (Satisfies := fun _ _ => True) D
    (by simp) (by simp) (by simp) (by simp) (by simp)
    (fun _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit]⟩)
    (fun _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit], by simp [emptyCircuit],
      by simp [emptyCircuit]⟩)
    (fun _ _ _ _ _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit]⟩)
    (by
      intro cx w _ e
      simp [gateSum, Gate.table, Gate.linear, Finset.sum_range_succ])
    (pointsReading_hall Geometry.joinSplit2) (by simp) (by simp)
    (show Geometry.joinSplit2.pins + 716 ≤ 2 ^ 16 by decide)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (x := ()) (w := ()) trivial hc hpre
    hpost hQ₁ hQ₃

/-- The real game of the artificial instance at the profile of IronwoodJoinSplit with two inputs
publishes no proof with probability at most `(101 / 10 ^ 6) ^ c + 1 / 2 ^ 149`:
`joinSplit2_profile_exhaustion_prob_le` with every hypothesis but the trace-dual basis proved. -/
theorem joinSplit2_instance_exhaustion_prob_le
    (D : DualBasis 128 (fun x i => Trace.tr 128 (dual i * x)) basis dual rho) {c : ℕ}
    (hc : c ≤ 2 ^ 10) {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (joinSplit2InstanceReal slackBits basis dual rho c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (101 / 10 ^ 6) ^ c + 1 / 2 ^ 149 :=
  joinSplit2_profile_exhaustion_prob_le (Stmt := Unit) (Wit := Unit) slackBits
    (pointsReading (Stmt := Unit) Geometry.joinSplit2) (fun _ => 0) Unit
    (fun x i => Trace.tr 128 (dual i * x)) basis dual rho 1 (fun _ _ _ => false) 0 (fun _ => [])
    (fun _ _ => ⟨fun _ => 0, 0, fun _ _ _ _ => 0⟩) (fun _ => emptyCircuit) (fun _ _ _ => 0)
    (fun _ _ _ => 0) (fun _ _ => []) (fun _ _ => []) (fun _ => []) (fun _ => []) [] []
    (fun _ _ _ => []) (fun _ _ => []) (fun _ _ => []) (fun _ => [])
    (Satisfies := fun _ _ => True) D
    (by simp) (by simp) (by simp) (by simp) (by simp)
    (fun _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit]⟩)
    (fun _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit], by simp [emptyCircuit],
      by simp [emptyCircuit]⟩)
    (fun _ _ _ _ _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit]⟩)
    (by
      intro cx w _ e
      simp [gateSum, Gate.table, Gate.linear, Finset.sum_range_succ])
    (pointsReading_hall Geometry.joinSplit2) (by simp) (by simp)
    (show Geometry.joinSplit2.pins + 716 ≤ 2 ^ 16 by decide)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (x := ()) (w := ()) trivial
    hc hpre hQ₁

/-- The real game of the artificial instance at the profile of OrchardRecovery:
`orchardRecoveryProfileRealGame` for the statement and the witness `()`, the relation `True`, the
empty circuit, the zero gate, no limb, the header of the binding points alone and empty encodings.
-/
noncomputable def orchardRecoveryInstanceReal (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  orchardRecoveryProfileRealGame (Stmt := Unit) (Wit := Unit) slackBits
    (pointsReading (Stmt := Unit) Geometry.orchardRecovery) (fun _ => 0) Unit
    (fun x i => Trace.tr 128 (dual i * x)) basis dual rho 1 (fun _ _ _ => false) 0 (fun _ => [])
    (fun _ _ => ⟨fun _ => 0, 0, fun _ _ _ _ => 0⟩) (fun _ => emptyCircuit) (fun _ _ _ => 0)
    (fun _ _ _ => 0) (fun _ _ => []) (fun _ _ => []) (fun _ => []) (fun _ => []) [] []
    (fun _ _ _ => []) (fun _ _ => []) (fun _ _ => []) (fun _ => []) (fun _ _ => True) () () c
    pre post

/-- The simulated game of the artificial instance at the profile of OrchardRecovery:
`orchardRecoveryProfileSimGame` at the same choices. -/
noncomputable def orchardRecoveryInstanceSim (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  orchardRecoveryProfileSimGame (Stmt := Unit) (Wit := Unit) slackBits
    (pointsReading (Stmt := Unit) Geometry.orchardRecovery) (fun _ => 0) Unit
    (fun x i => Trace.tr 128 (dual i * x)) basis dual rho 1 (fun _ _ _ => false) 0 (fun _ => [])
    (fun _ _ => ⟨fun _ => 0, 0, fun _ _ _ _ => 0⟩) (fun _ => emptyCircuit) (fun _ _ _ => 0)
    (fun _ _ _ => 0) (fun _ _ => []) (fun _ _ => []) (fun _ => []) (fun _ => []) [] []
    (fun _ _ _ => []) (fun _ _ => []) (fun _ _ => []) (fun _ => []) () c pre post

/-- The two games of the artificial instance at the profile of OrchardRecovery are within `1 / 2 ^
149`: `orchardRecovery_profile_rom_finite_security` with every hypothesis but the trace-dual basis
proved. The facts on the circuit hold because the circuit has no gate and the Pallas gate is zero;
nothing follows for a circuit that constrains its bits. -/
theorem orchardRecovery_instance_rom_finite_security
    (D : DualBasis 128 (fun x i => Trace.tr 128 (dual i * x)) basis dual rho) {c : ℕ}
    (hc : c ≤ 2 ^ 10) {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    EventClose (orchardRecoveryInstanceReal slackBits basis dual rho c pre post)
      (orchardRecoveryInstanceSim slackBits basis dual rho c pre post) (1 / 2 ^ 149) :=
  orchardRecovery_profile_rom_finite_security (Stmt := Unit) (Wit := Unit) slackBits
    (pointsReading (Stmt := Unit) Geometry.orchardRecovery) (fun _ => 0) Unit
    (fun x i => Trace.tr 128 (dual i * x)) basis dual rho 1 (fun _ _ _ => false) 0 (fun _ => [])
    (fun _ _ => ⟨fun _ => 0, 0, fun _ _ _ _ => 0⟩) (fun _ => emptyCircuit) (fun _ _ _ => 0)
    (fun _ _ _ => 0) (fun _ _ => []) (fun _ _ => []) (fun _ => []) (fun _ => []) [] []
    (fun _ _ _ => []) (fun _ _ => []) (fun _ _ => []) (fun _ => [])
    (Satisfies := fun _ _ => True) D
    (by simp) (by simp) (by simp) (by simp) (by simp)
    (fun _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit]⟩)
    (fun _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit], by simp [emptyCircuit],
      by simp [emptyCircuit]⟩)
    (fun _ _ _ _ _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit]⟩)
    (by
      intro cx w _ e
      simp [gateSum, Gate.table, Gate.linear, Finset.sum_range_succ])
    (pointsReading_hall Geometry.orchardRecovery) (by simp) (by simp)
    (show Geometry.orchardRecovery.pins + 732 ≤ 2 ^ 16 by decide)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (x := ()) (w := ()) trivial hc hpre
    hpost hQ₁ hQ₃

/-- The real game of the artificial instance at the profile of OrchardRecovery publishes no proof
with probability at most `(115 / 10 ^ 6) ^ c + 1 / 2 ^ 149`:
`orchardRecovery_profile_exhaustion_prob_le` with every hypothesis but the trace-dual basis proved.
-/
theorem orchardRecovery_instance_exhaustion_prob_le
    (D : DualBasis 128 (fun x i => Trace.tr 128 (dual i * x)) basis dual rho) {c : ℕ}
    (hc : c ≤ 2 ^ 10) {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (orchardRecoveryInstanceReal slackBits basis dual rho c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (115 / 10 ^ 6) ^ c + 1 / 2 ^ 149 :=
  orchardRecovery_profile_exhaustion_prob_le (Stmt := Unit) (Wit := Unit) slackBits
    (pointsReading (Stmt := Unit) Geometry.orchardRecovery) (fun _ => 0) Unit
    (fun x i => Trace.tr 128 (dual i * x)) basis dual rho 1 (fun _ _ _ => false) 0 (fun _ => [])
    (fun _ _ => ⟨fun _ => 0, 0, fun _ _ _ _ => 0⟩) (fun _ => emptyCircuit) (fun _ _ _ => 0)
    (fun _ _ _ => 0) (fun _ _ => []) (fun _ _ => []) (fun _ => []) (fun _ => []) [] []
    (fun _ _ _ => []) (fun _ _ => []) (fun _ _ => []) (fun _ => [])
    (Satisfies := fun _ _ => True) D
    (by simp) (by simp) (by simp) (by simp) (by simp)
    (fun _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit]⟩)
    (fun _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit], by simp [emptyCircuit],
      by simp [emptyCircuit]⟩)
    (fun _ _ _ _ _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit]⟩)
    (by
      intro cx w _ e
      simp [gateSum, Gate.table, Gate.linear, Finset.sum_range_succ])
    (pointsReading_hall Geometry.orchardRecovery) (by simp) (by simp)
    (show Geometry.orchardRecovery.pins + 732 ≤ 2 ^ 16 by decide)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (x := ()) (w := ()) trivial
    hc hpre hQ₁

/-- The real game of the artificial instance at the profile of IronwoodJoinSplit with five inputs:
`joinSplit5ProfileRealGame` for the statement and the witness `()`, the relation `True`, the empty
circuit, the zero gate, no limb, the header of the binding points alone and empty encodings. -/
noncomputable def joinSplit5InstanceReal (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  joinSplit5ProfileRealGame (Stmt := Unit) (Wit := Unit) slackBits
    (pointsReading (Stmt := Unit) Geometry.joinSplit5) (fun _ => 0) Unit
    (fun x i => Trace.tr 128 (dual i * x)) basis dual rho 1 (fun _ _ _ => false) 0 (fun _ => [])
    (fun _ _ => ⟨fun _ => 0, 0, fun _ _ _ _ => 0⟩) (fun _ => emptyCircuit) (fun _ _ _ => 0)
    (fun _ _ _ => 0) (fun _ _ => []) (fun _ _ => []) (fun _ => []) (fun _ => []) [] []
    (fun _ _ _ => []) (fun _ _ => []) (fun _ _ => []) (fun _ => []) (fun _ _ => True) () () c
    pre post

/-- The simulated game of the artificial instance at the profile of IronwoodJoinSplit with five
inputs: `joinSplit5ProfileSimGame` at the same choices. -/
noncomputable def joinSplit5InstanceSim (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  joinSplit5ProfileSimGame (Stmt := Unit) (Wit := Unit) slackBits
    (pointsReading (Stmt := Unit) Geometry.joinSplit5) (fun _ => 0) Unit
    (fun x i => Trace.tr 128 (dual i * x)) basis dual rho 1 (fun _ _ _ => false) 0 (fun _ => [])
    (fun _ _ => ⟨fun _ => 0, 0, fun _ _ _ _ => 0⟩) (fun _ => emptyCircuit) (fun _ _ _ => 0)
    (fun _ _ _ => 0) (fun _ _ => []) (fun _ _ => []) (fun _ => []) (fun _ => []) [] []
    (fun _ _ _ => []) (fun _ _ => []) (fun _ _ => []) (fun _ => []) () c pre post

/-- The two games of the artificial instance at the profile of IronwoodJoinSplit with five inputs
are within `1 / 2 ^ 149`: `joinSplit5_profile_rom_finite_security` with every hypothesis but the
trace-dual basis proved. The facts on the circuit hold because the circuit has no gate and the
Pallas gate is zero; nothing follows for a circuit that constrains its bits. -/
theorem joinSplit5_instance_rom_finite_security
    (D : DualBasis 128 (fun x i => Trace.tr 128 (dual i * x)) basis dual rho) {c : ℕ}
    (hc : c ≤ 2 ^ 10) {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    EventClose (joinSplit5InstanceReal slackBits basis dual rho c pre post)
      (joinSplit5InstanceSim slackBits basis dual rho c pre post) (1 / 2 ^ 149) :=
  joinSplit5_profile_rom_finite_security (Stmt := Unit) (Wit := Unit) slackBits
    (pointsReading (Stmt := Unit) Geometry.joinSplit5) (fun _ => 0) Unit
    (fun x i => Trace.tr 128 (dual i * x)) basis dual rho 1 (fun _ _ _ => false) 0 (fun _ => [])
    (fun _ _ => ⟨fun _ => 0, 0, fun _ _ _ _ => 0⟩) (fun _ => emptyCircuit) (fun _ _ _ => 0)
    (fun _ _ _ => 0) (fun _ _ => []) (fun _ _ => []) (fun _ => []) (fun _ => []) [] []
    (fun _ _ _ => []) (fun _ _ => []) (fun _ _ => []) (fun _ => [])
    (Satisfies := fun _ _ => True) D
    (by simp) (by simp) (by simp) (by simp) (by simp)
    (fun _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit]⟩)
    (fun _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit], by simp [emptyCircuit],
      by simp [emptyCircuit]⟩)
    (fun _ _ _ _ _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit]⟩)
    (by
      intro cx w _ e
      simp [gateSum, Gate.table, Gate.linear, Finset.sum_range_succ])
    (pointsReading_hall Geometry.joinSplit5) (by simp) (by simp)
    (show Geometry.joinSplit5.pins + 764 ≤ 2 ^ 16 by decide)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (x := ()) (w := ()) trivial hc hpre
    hpost hQ₁ hQ₃

/-- The real game of the artificial instance at the profile of IronwoodJoinSplit with five inputs
publishes no proof with probability at most `(30 / 10 ^ 6) ^ c + 1 / 2 ^ 149`:
`joinSplit5_profile_exhaustion_prob_le` with every hypothesis but the trace-dual basis proved. -/
theorem joinSplit5_instance_exhaustion_prob_le
    (D : DualBasis 128 (fun x i => Trace.tr 128 (dual i * x)) basis dual rho) {c : ℕ}
    (hc : c ≤ 2 ^ 10) {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (joinSplit5InstanceReal slackBits basis dual rho c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (30 / 10 ^ 6) ^ c + 1 / 2 ^ 149 :=
  joinSplit5_profile_exhaustion_prob_le (Stmt := Unit) (Wit := Unit) slackBits
    (pointsReading (Stmt := Unit) Geometry.joinSplit5) (fun _ => 0) Unit
    (fun x i => Trace.tr 128 (dual i * x)) basis dual rho 1 (fun _ _ _ => false) 0 (fun _ => [])
    (fun _ _ => ⟨fun _ => 0, 0, fun _ _ _ _ => 0⟩) (fun _ => emptyCircuit) (fun _ _ _ => 0)
    (fun _ _ _ => 0) (fun _ _ => []) (fun _ _ => []) (fun _ => []) (fun _ => []) [] []
    (fun _ _ _ => []) (fun _ _ => []) (fun _ _ => []) (fun _ => [])
    (Satisfies := fun _ _ => True) D
    (by simp) (by simp) (by simp) (by simp) (by simp)
    (fun _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit]⟩)
    (fun _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit], by simp [emptyCircuit],
      by simp [emptyCircuit]⟩)
    (fun _ _ _ _ _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit]⟩)
    (by
      intro cx w _ e
      simp [gateSum, Gate.table, Gate.linear, Finset.sum_range_succ])
    (pointsReading_hall Geometry.joinSplit5) (by simp) (by simp)
    (show Geometry.joinSplit5.pins + 764 ≤ 2 ^ 16 by decide)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (x := ()) (w := ()) trivial
    hc hpre hQ₁

/-- The real game of the artificial instance at the profile of SaplingRecovery:
`saplingRecoveryProfileRealGame` for the statement and the witness `()`, the relation `True`, the
empty circuit, the zero gate, no limb, the header of the binding points alone and empty encodings.
-/
noncomputable def saplingRecoveryInstanceReal (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  saplingRecoveryProfileRealGame (Stmt := Unit) (Wit := Unit) slackBits
    (pointsReading (Stmt := Unit) Geometry.saplingRecovery) (fun _ => 0) Unit
    (fun x i => Trace.tr 128 (dual i * x)) basis dual rho 1 (fun _ _ _ => false) 0 (fun _ => [])
    (fun _ _ => ⟨fun _ => 0, 0, fun _ _ _ _ => 0⟩) (fun _ => emptyCircuit) (fun _ _ _ => 0)
    (fun _ _ _ => 0) (fun _ _ => []) (fun _ _ => []) (fun _ => []) (fun _ => []) [] []
    (fun _ _ _ => []) (fun _ _ => []) (fun _ _ => []) (fun _ => []) (fun _ _ => True) () () c
    pre post

/-- The simulated game of the artificial instance at the profile of SaplingRecovery:
`saplingRecoveryProfileSimGame` at the same choices. -/
noncomputable def saplingRecoveryInstanceSim (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  saplingRecoveryProfileSimGame (Stmt := Unit) (Wit := Unit) slackBits
    (pointsReading (Stmt := Unit) Geometry.saplingRecovery) (fun _ => 0) Unit
    (fun x i => Trace.tr 128 (dual i * x)) basis dual rho 1 (fun _ _ _ => false) 0 (fun _ => [])
    (fun _ _ => ⟨fun _ => 0, 0, fun _ _ _ _ => 0⟩) (fun _ => emptyCircuit) (fun _ _ _ => 0)
    (fun _ _ _ => 0) (fun _ _ => []) (fun _ _ => []) (fun _ => []) (fun _ => []) [] []
    (fun _ _ _ => []) (fun _ _ => []) (fun _ _ => []) (fun _ => []) () c pre post

/-- The two games of the artificial instance at the profile of SaplingRecovery are within `1 / 2 ^
149`: `saplingRecovery_profile_rom_finite_security` with every hypothesis but the trace-dual basis
proved. The facts on the circuit hold because the circuit has no gate and the Pallas gate is zero;
nothing follows for a circuit that constrains its bits. -/
theorem saplingRecovery_instance_rom_finite_security
    (D : DualBasis 128 (fun x i => Trace.tr 128 (dual i * x)) basis dual rho) {c : ℕ}
    (hc : c ≤ 2 ^ 10) {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    EventClose (saplingRecoveryInstanceReal slackBits basis dual rho c pre post)
      (saplingRecoveryInstanceSim slackBits basis dual rho c pre post) (1 / 2 ^ 149) :=
  saplingRecovery_profile_rom_finite_security (Stmt := Unit) (Wit := Unit) slackBits
    (pointsReading (Stmt := Unit) Geometry.saplingRecovery) (fun _ => 0) Unit
    (fun x i => Trace.tr 128 (dual i * x)) basis dual rho 1 (fun _ _ _ => false) 0 (fun _ => [])
    (fun _ _ => ⟨fun _ => 0, 0, fun _ _ _ _ => 0⟩) (fun _ => emptyCircuit) (fun _ _ _ => 0)
    (fun _ _ _ => 0) (fun _ _ => []) (fun _ _ => []) (fun _ => []) (fun _ => []) [] []
    (fun _ _ _ => []) (fun _ _ => []) (fun _ _ => []) (fun _ => [])
    (Satisfies := fun _ _ => True) D
    (by simp) (by simp) (by simp) (by simp) (by simp)
    (fun _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit]⟩)
    (fun _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit], by simp [emptyCircuit],
      by simp [emptyCircuit]⟩)
    (fun _ _ _ _ _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit]⟩)
    (by
      intro cx w _ e
      simp [gateSum, Gate.table, Gate.linear])
    (pointsReading_hall Geometry.saplingRecovery) (by simp) (by simp)
    (show Geometry.saplingRecovery.pins + 720 ≤ 2 ^ 16 by decide)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (x := ()) (w := ()) trivial hc hpre
    hpost hQ₁ hQ₃

/-- The real game of the artificial instance at the profile of SaplingRecovery publishes no proof
with probability at most `(160 / 10 ^ 6) ^ c + 1 / 2 ^ 149`:
`saplingRecovery_profile_exhaustion_prob_le` with every hypothesis but the trace-dual basis proved.
-/
theorem saplingRecovery_instance_exhaustion_prob_le
    (D : DualBasis 128 (fun x i => Trace.tr 128 (dual i * x)) basis dual rho) {c : ℕ}
    (hc : c ≤ 2 ^ 10) {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (saplingRecoveryInstanceReal slackBits basis dual rho c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (160 / 10 ^ 6) ^ c + 1 / 2 ^ 149 :=
  saplingRecovery_profile_exhaustion_prob_le (Stmt := Unit) (Wit := Unit) slackBits
    (pointsReading (Stmt := Unit) Geometry.saplingRecovery) (fun _ => 0) Unit
    (fun x i => Trace.tr 128 (dual i * x)) basis dual rho 1 (fun _ _ _ => false) 0 (fun _ => [])
    (fun _ _ => ⟨fun _ => 0, 0, fun _ _ _ _ => 0⟩) (fun _ => emptyCircuit) (fun _ _ _ => 0)
    (fun _ _ _ => 0) (fun _ _ => []) (fun _ _ => []) (fun _ => []) (fun _ => []) [] []
    (fun _ _ _ => []) (fun _ _ => []) (fun _ _ => []) (fun _ => [])
    (Satisfies := fun _ _ => True) D
    (by simp) (by simp) (by simp) (by simp) (by simp)
    (fun _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit]⟩)
    (fun _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit], by simp [emptyCircuit],
      by simp [emptyCircuit]⟩)
    (fun _ _ _ _ _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit]⟩)
    (by
      intro cx w _ e
      simp [gateSum, Gate.table, Gate.linear])
    (pointsReading_hall Geometry.saplingRecovery) (by simp) (by simp)
    (show Geometry.saplingRecovery.pins + 720 ≤ 2 ^ 16 by decide)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (x := ()) (w := ()) trivial
    hc hpre hQ₁

/-- The real game of the artificial instance at the profile of the key switch authorization:
`keySwitchKeyProfileRealGame` for the statement and the witness `()`, the relation `True`, the empty
circuit, the zero gate, no limb, the header of the binding points alone and empty encodings. -/
noncomputable def keySwitchKeyInstanceReal (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  keySwitchKeyProfileRealGame (Stmt := Unit) (Wit := Unit) slackBits
    (pointsReading (Stmt := Unit) Geometry.keySwitch) (fun _ => 0) Unit
    (fun x i => Trace.tr 128 (dual i * x)) basis dual rho 1 (fun _ _ _ => false) 0 (fun _ => [])
    (fun _ _ => ⟨fun _ => 0, 0, fun _ _ _ _ => 0⟩) (fun _ => emptyCircuit) (fun _ _ _ => 0)
    (fun _ _ _ => 0) (fun _ _ => []) (fun _ _ => []) (fun _ => []) (fun _ => []) [] []
    (fun _ _ _ => []) (fun _ _ => []) (fun _ _ => []) (fun _ => []) (fun _ _ => True) () () c
    pre post

/-- The simulated game of the artificial instance at the profile of the key switch authorization:
`keySwitchKeyProfileSimGame` at the same choices. -/
noncomputable def keySwitchKeyInstanceSim (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  keySwitchKeyProfileSimGame (Stmt := Unit) (Wit := Unit) slackBits
    (pointsReading (Stmt := Unit) Geometry.keySwitch) (fun _ => 0) Unit
    (fun x i => Trace.tr 128 (dual i * x)) basis dual rho 1 (fun _ _ _ => false) 0 (fun _ => [])
    (fun _ _ => ⟨fun _ => 0, 0, fun _ _ _ _ => 0⟩) (fun _ => emptyCircuit) (fun _ _ _ => 0)
    (fun _ _ _ => 0) (fun _ _ => []) (fun _ _ => []) (fun _ => []) (fun _ => []) [] []
    (fun _ _ _ => []) (fun _ _ => []) (fun _ _ => []) (fun _ => []) () c pre post

/-- The two games of the artificial instance at the profile of the key switch authorization are
within `1 / 2 ^ 152`: `keySwitchKey_profile_rom_finite_security` with every hypothesis but the
trace-dual basis proved. The facts on the circuit hold because the circuit has no gate and the
Pallas gate is zero; nothing follows for a circuit that constrains its bits. -/
theorem keySwitchKey_instance_rom_finite_security
    (D : DualBasis 128 (fun x i => Trace.tr 128 (dual i * x)) basis dual rho) {c : ℕ}
    (hc : c ≤ 2 ^ 10) {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    EventClose (keySwitchKeyInstanceReal slackBits basis dual rho c pre post)
      (keySwitchKeyInstanceSim slackBits basis dual rho c pre post) (1 / 2 ^ 152) :=
  keySwitchKey_profile_rom_finite_security (Stmt := Unit) (Wit := Unit) slackBits
    (pointsReading (Stmt := Unit) Geometry.keySwitch) (fun _ => 0) Unit
    (fun x i => Trace.tr 128 (dual i * x)) basis dual rho 1 (fun _ _ _ => false) 0 (fun _ => [])
    (fun _ _ => ⟨fun _ => 0, 0, fun _ _ _ _ => 0⟩) (fun _ => emptyCircuit) (fun _ _ _ => 0)
    (fun _ _ _ => 0) (fun _ _ => []) (fun _ _ => []) (fun _ => []) (fun _ => []) [] []
    (fun _ _ _ => []) (fun _ _ => []) (fun _ _ => []) (fun _ => [])
    (Satisfies := fun _ _ => True) D
    (by simp) (by simp) (by simp) (by simp) (by simp)
    (fun _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit]⟩)
    (fun _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit], by simp [emptyCircuit],
      by simp [emptyCircuit]⟩)
    (fun _ _ _ _ _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit]⟩)
    (by
      intro cx w _ e
      simp [gateSum, Gate.table, Gate.linear])
    (pointsReading_hall Geometry.keySwitch) (by simp) (by simp)
    (show Geometry.keySwitch.pins + 614 ≤ 2 ^ 16 by decide)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (x := ()) (w := ()) trivial hc hpre
    hpost hQ₁ hQ₃

end Instances

/-- **The hypotheses of the two statements at the profile of IronwoodJoinSplit with two inputs hold
together.** There is a trace-dual basis for which, at the profile, the pad addresses and the step
sites of the key and for an empty circuit:

* the real game and the simulated game are within `1 / 2 ^ 149`, for every cap `c ≤ 2 ^ 10` and
  every observer that asks each oracle at most `2 ^ 64` times in each phase;
* the real game publishes no proof with probability at most `(101 / 10 ^ 6) ^ c + 1 / 2 ^ 149`.

A consistency check and nothing more: the statement and the witness are `Unit`, the circuit
constrains nothing, the Pallas gate is zero and there is no limb. The profile is the measured one;
the circuit is not the one of the key. The basis is that of `exists_dualBasis`. -/
theorem exists_joinSplit2_profile_instance (slackBits : ℕ) :
    ∃ (basis dual : Fin 128 → F128) (rho : F128),
      DualBasis 128 (fun x i => Trace.tr 128 (dual i * x)) basis dual rho ∧
        (∀ {Aux γ : Type} {c : ℕ}, c ≤ 2 ^ 10 → ∀ {q₁ q₃ : Blake2sOracle → ℕ}
          {pre : Blake2sComp Aux} {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ},
          pre.QueryBound q₁ → (∀ o aux, (post o aux).QueryBound q₃) → (∀ j, q₁ j ≤ 2 ^ 64) →
          (∀ j, q₃ j ≤ 2 ^ 64) →
          EventClose (joinSplit2InstanceReal slackBits basis dual rho c pre post)
            (joinSplit2InstanceSim slackBits basis dual rho c pre post) (1 / 2 ^ 149)) ∧
        (∀ {Aux : Type} {c : ℕ}, c ≤ 2 ^ 10 → ∀ {q₁ : Blake2sOracle → ℕ}
          {pre : Blake2sComp Aux}, pre.QueryBound q₁ → (∀ j, q₁ j ≤ 2 ^ 64) →
          (joinSplit2InstanceReal slackBits basis dual rho c pre
              fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
            (101 / 10 ^ 6) ^ c + 1 / 2 ^ 149) := by
  obtain ⟨basis, dual, rho, D, -⟩ := exists_dualBasis (B := F128) (n := 128) F128.card
  exact ⟨basis, dual, rho, D,
    fun hc _ _ _ _ hpre hpost hQ₁ hQ₃ =>
      joinSplit2_instance_rom_finite_security slackBits basis dual rho D hc hpre hpost hQ₁ hQ₃,
    fun hc _ _ hpre hQ₁ =>
      joinSplit2_instance_exhaustion_prob_le slackBits basis dual rho D hc hpre hQ₁⟩

/-- **The hypotheses of the two statements at the profile of OrchardRecovery hold together.** There
is a trace-dual basis for which, at the profile, the pad addresses and the step sites of the key and
for an empty circuit:

* the real game and the simulated game are within `1 / 2 ^ 149`, for every cap `c ≤ 2 ^ 10` and
  every observer that asks each oracle at most `2 ^ 64` times in each phase;
* the real game publishes no proof with probability at most `(115 / 10 ^ 6) ^ c + 1 / 2 ^ 149`.

A consistency check and nothing more: the statement and the witness are `Unit`, the circuit
constrains nothing, the Pallas gate is zero and there is no limb. The profile is the measured one;
the circuit is not the one of the key. The basis is that of `exists_dualBasis`. -/
theorem exists_orchardRecovery_profile_instance (slackBits : ℕ) :
    ∃ (basis dual : Fin 128 → F128) (rho : F128),
      DualBasis 128 (fun x i => Trace.tr 128 (dual i * x)) basis dual rho ∧
        (∀ {Aux γ : Type} {c : ℕ}, c ≤ 2 ^ 10 → ∀ {q₁ q₃ : Blake2sOracle → ℕ}
          {pre : Blake2sComp Aux} {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ},
          pre.QueryBound q₁ → (∀ o aux, (post o aux).QueryBound q₃) → (∀ j, q₁ j ≤ 2 ^ 64) →
          (∀ j, q₃ j ≤ 2 ^ 64) →
          EventClose (orchardRecoveryInstanceReal slackBits basis dual rho c pre post)
            (orchardRecoveryInstanceSim slackBits basis dual rho c pre post) (1 / 2 ^ 149)) ∧
        (∀ {Aux : Type} {c : ℕ}, c ≤ 2 ^ 10 → ∀ {q₁ : Blake2sOracle → ℕ}
          {pre : Blake2sComp Aux}, pre.QueryBound q₁ → (∀ j, q₁ j ≤ 2 ^ 64) →
          (orchardRecoveryInstanceReal slackBits basis dual rho c pre
              fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
            (115 / 10 ^ 6) ^ c + 1 / 2 ^ 149) := by
  obtain ⟨basis, dual, rho, D, -⟩ := exists_dualBasis (B := F128) (n := 128) F128.card
  exact ⟨basis, dual, rho, D,
    fun hc _ _ _ _ hpre hpost hQ₁ hQ₃ =>
      orchardRecovery_instance_rom_finite_security slackBits basis dual rho D hc hpre hpost hQ₁ hQ₃,
    fun hc _ _ hpre hQ₁ =>
      orchardRecovery_instance_exhaustion_prob_le slackBits basis dual rho D hc hpre hQ₁⟩

/-- **The hypotheses of the two statements at the profile of IronwoodJoinSplit with five inputs hold
together.** There is a trace-dual basis for which, at the profile, the pad addresses and the step
sites of the key and for an empty circuit:

* the real game and the simulated game are within `1 / 2 ^ 149`, for every cap `c ≤ 2 ^ 10` and
  every observer that asks each oracle at most `2 ^ 64` times in each phase;
* the real game publishes no proof with probability at most `(30 / 10 ^ 6) ^ c + 1 / 2 ^ 149`.

A consistency check and nothing more: the statement and the witness are `Unit`, the circuit
constrains nothing, the Pallas gate is zero and there is no limb. The profile is the measured one;
the circuit is not the one of the key. The basis is that of `exists_dualBasis`. -/
theorem exists_joinSplit5_profile_instance (slackBits : ℕ) :
    ∃ (basis dual : Fin 128 → F128) (rho : F128),
      DualBasis 128 (fun x i => Trace.tr 128 (dual i * x)) basis dual rho ∧
        (∀ {Aux γ : Type} {c : ℕ}, c ≤ 2 ^ 10 → ∀ {q₁ q₃ : Blake2sOracle → ℕ}
          {pre : Blake2sComp Aux} {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ},
          pre.QueryBound q₁ → (∀ o aux, (post o aux).QueryBound q₃) → (∀ j, q₁ j ≤ 2 ^ 64) →
          (∀ j, q₃ j ≤ 2 ^ 64) →
          EventClose (joinSplit5InstanceReal slackBits basis dual rho c pre post)
            (joinSplit5InstanceSim slackBits basis dual rho c pre post) (1 / 2 ^ 149)) ∧
        (∀ {Aux : Type} {c : ℕ}, c ≤ 2 ^ 10 → ∀ {q₁ : Blake2sOracle → ℕ}
          {pre : Blake2sComp Aux}, pre.QueryBound q₁ → (∀ j, q₁ j ≤ 2 ^ 64) →
          (joinSplit5InstanceReal slackBits basis dual rho c pre
              fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
            (30 / 10 ^ 6) ^ c + 1 / 2 ^ 149) := by
  obtain ⟨basis, dual, rho, D, -⟩ := exists_dualBasis (B := F128) (n := 128) F128.card
  exact ⟨basis, dual, rho, D,
    fun hc _ _ _ _ hpre hpost hQ₁ hQ₃ =>
      joinSplit5_instance_rom_finite_security slackBits basis dual rho D hc hpre hpost hQ₁ hQ₃,
    fun hc _ _ hpre hQ₁ =>
      joinSplit5_instance_exhaustion_prob_le slackBits basis dual rho D hc hpre hQ₁⟩

/-- **The hypotheses of the two statements at the profile of SaplingRecovery hold together.** There
is a trace-dual basis for which, at the profile, the pad addresses and the step sites of the key and
for an empty circuit:

* the real game and the simulated game are within `1 / 2 ^ 149`, for every cap `c ≤ 2 ^ 10` and
  every observer that asks each oracle at most `2 ^ 64` times in each phase;
* the real game publishes no proof with probability at most `(160 / 10 ^ 6) ^ c + 1 / 2 ^ 149`.

A consistency check and nothing more: the statement and the witness are `Unit`, the circuit
constrains nothing, the Pallas gate is zero and there is no limb. The profile is the measured one;
the circuit is not the one of the key. The basis is that of `exists_dualBasis`. -/
theorem exists_saplingRecovery_profile_instance (slackBits : ℕ) :
    ∃ (basis dual : Fin 128 → F128) (rho : F128),
      DualBasis 128 (fun x i => Trace.tr 128 (dual i * x)) basis dual rho ∧
        (∀ {Aux γ : Type} {c : ℕ}, c ≤ 2 ^ 10 → ∀ {q₁ q₃ : Blake2sOracle → ℕ}
          {pre : Blake2sComp Aux} {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ},
          pre.QueryBound q₁ → (∀ o aux, (post o aux).QueryBound q₃) → (∀ j, q₁ j ≤ 2 ^ 64) →
          (∀ j, q₃ j ≤ 2 ^ 64) →
          EventClose (saplingRecoveryInstanceReal slackBits basis dual rho c pre post)
            (saplingRecoveryInstanceSim slackBits basis dual rho c pre post) (1 / 2 ^ 149)) ∧
        (∀ {Aux : Type} {c : ℕ}, c ≤ 2 ^ 10 → ∀ {q₁ : Blake2sOracle → ℕ}
          {pre : Blake2sComp Aux}, pre.QueryBound q₁ → (∀ j, q₁ j ≤ 2 ^ 64) →
          (saplingRecoveryInstanceReal slackBits basis dual rho c pre
              fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
            (160 / 10 ^ 6) ^ c + 1 / 2 ^ 149) := by
  obtain ⟨basis, dual, rho, D, -⟩ := exists_dualBasis (B := F128) (n := 128) F128.card
  exact ⟨basis, dual, rho, D,
    fun hc _ _ _ _ hpre hpost hQ₁ hQ₃ =>
      saplingRecovery_instance_rom_finite_security slackBits basis dual rho D hc hpre hpost hQ₁ hQ₃,
    fun hc _ _ hpre hQ₁ =>
      saplingRecovery_instance_exhaustion_prob_le slackBits basis dual rho D hc hpre hQ₁⟩

/-- **The hypotheses of the statement at the profile of the key switch authorization hold
together.** There is a trace-dual basis for which, at the profile, the pad addresses and the step
sites of the key and for an empty circuit, the real game and the simulated game are within `1 / 2 ^
152`, for every cap `c ≤ 2 ^ 10` and every observer that asks each oracle at most `2 ^ 64` times in
each phase. **Nothing here says that the real game publishes a proof**: the instance with the
completeness statement at this key is `exists_keySwitchKey_profile_instance_complete`
(`KeyProfilesSwitchDegree.lean`).

A consistency check and nothing more: the statement and the witness are `Unit`, the circuit
constrains nothing, the Pallas gate is zero and there is no limb. The profile is the measured one;
the circuit is not the one of the key. The basis is that of `exists_dualBasis`. -/
theorem exists_keySwitchKey_profile_instance (slackBits : ℕ) :
    ∃ (basis dual : Fin 128 → F128) (rho : F128),
      DualBasis 128 (fun x i => Trace.tr 128 (dual i * x)) basis dual rho ∧
        (∀ {Aux γ : Type} {c : ℕ}, c ≤ 2 ^ 10 → ∀ {q₁ q₃ : Blake2sOracle → ℕ}
          {pre : Blake2sComp Aux} {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ},
          pre.QueryBound q₁ → (∀ o aux, (post o aux).QueryBound q₃) → (∀ j, q₁ j ≤ 2 ^ 64) →
          (∀ j, q₃ j ≤ 2 ^ 64) →
          EventClose (keySwitchKeyInstanceReal slackBits basis dual rho c pre post)
            (keySwitchKeyInstanceSim slackBits basis dual rho c pre post) (1 / 2 ^ 152)) := by
  obtain ⟨basis, dual, rho, D, -⟩ := exists_dualBasis (B := F128) (n := 128) F128.card
  exact ⟨basis, dual, rho, D,
    fun hc _ _ _ _ hpre hpost hQ₁ hQ₃ =>
      keySwitchKey_instance_rom_finite_security slackBits basis dual rho D hc hpre hpost hQ₁ hQ₃⟩

end Recovery

end PQZcash.Hinoki.ZK
