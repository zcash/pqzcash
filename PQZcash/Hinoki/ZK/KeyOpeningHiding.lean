module

public import PQZcash.Hinoki.ZK.PruneCompact
public import PQZcash.Hinoki.ZK.GoodCheckCompact
public import PQZcash.Hinoki.ZK.KeyOpening
public import PQZcash.Hinoki.ZK.StepListKeyOpening

@[expose] public section

/-!
# Hiding given the public check, for the opening of any key

`PruneCompact.lean` proves the hiding endpoints of the step list with the compact opening for
every geometry `G`, placement `S` and data layout `D`, and states them at one size, `2 ^ 15`
words. This file states them for every `LayoutS.KeyOpening`, at the four Recovery keys of
`KeyOpening.lean` with the fixed placement, and at the key switch.

Three statements are kept apart for the proof system. This file has the first only.

1. **Hiding given the check** (here): if the public check passes, what is published has the law
   of a simulator that takes no witness. Exact, no probability.
2. Completeness of the retry policy: how often the check rejects an honest attempt. Not here.
3. Zero knowledge of the hashed prover in the random-oracle model. Not here.

## The check

In `PruneCompact.lean` the check `good` is a parameter with the hypothesis `hgood`: it implies
the public predicate `Prune.GoodSPruned`. The names with `_checked` here fix the check instead:
`CompactS.checkOf D F R.query`, the computable test `Prune.goodCheckPruned` at the coins of the
frame and the extended weights of the query. `hgood` is then
`Prune.goodSPruned_of_goodCheckPruned` and is not a hypothesis.

`checkOf` is the pruned check without the zero-coin rule. The check of the designed prover,
`Decoder.good`, is `checkOf` together with the reject of a zero coin (`CompactS.zeroBad`). The
`_checked` theorems condition on `checkOf` alone; hiding for the check of the designed prover
is an instance of the `_pruned` forms, in which the check is a parameter that implies
`Prune.GoodSPruned`.

## Results

For every geometry, placement and data layout:

* `recovery_compact_lateChecked_checked_hvzk_capstone`: one attempt, coins first.
* `recovery_compact_successOnly_checked_hvzk_capstone`: the retrying prover, success only.
* `recovery_compact_sampled_successOnly_checked_hvzk_error_bound`: the same with the sampled
  Pallas pads, within `c * (pallasPadCount p * pallasError)`.

For every opening `O` and every number of committed words that fits
(`hfit : dataWords p P.witnessWords + O.region ≤ O.words`):

* `opening_successOnly_pruned_hvzk_capstone`, with the check a parameter.
* `opening_successOnly_checked_hvzk_capstone`. It is the theorem for any step list of
  `StepListKeyOpening.lean`, at the Recovery list.

At a key, with `hblocks` or `hwords` in place of `hfit`, three theorems each:
`…_successOnly_pruned_hvzk_capstone` with the check a parameter,
`…_successOnly_checked_hvzk_capstone` with the check `checkOf`, and
`…_sampled_successOnly_checked_hvzk_error_bound` with the sampled Pallas pads.

| Prefix | Opening | Hypothesis on the committed words |
| --- | --- | --- |
| `joinSplit2_` | 266 blocks, region 3072 | `hblocks`: they fill `242` blocks of 128 |
| `orchardRecovery_` | 294 blocks, region 3072 | `hblocks`: `270` blocks |
| `saplingRecovery_` | 430 blocks, region 3072 | `hblocks`: `406` blocks |
| `joinSplit5_` | 566 blocks, region 3072 | `hblocks`: `542` blocks |
| `keySwitch_` | 53 blocks, region 3072 | `hwords`: at most `3712` |

**Why `hblocks`.** The opening of a Recovery key models the occupied prefix of the message:
the region, then the data rounded up to blocks of 128 words (`KeyOpening.lean`). Its final
words, and through them its queries, were computed for one number of data blocks. `hblocks`
says that the committed words have that number of blocks. With it the data fit
(`KeyOpening.fit_of_occupied` and the occupancy theorems `KeyOpening.joinSplit2_occupied`, …),
and they end at the last word of the prefix, as in the zero-suffix layout. The measured data
words of the four keys, 30916, 34525, 51932 and 69332, satisfy it.

**Why `hwords` at the key switch.** The embedding needs only that the data fit
the fixed 53 blocks (`KeyOpening.keySwitch_fit`). The exact occupancy equation
additionally requires more than 3584 words. The measured 3692 satisfy both.

## The prefix model

The results at the four Recovery keys are about the prefix model: the openings model the
occupied prefix of the message, not the Rust's message of `2 ^ n` words. The message is opened
with the geometry `G.withFinal (2 ^ (n - 7))`, into which each key's model fits
(`Disclosures.finalWords_le_domain`). What links the two is proved:

* the pins and the later disclosures of the message, read on the model's words extended by
  zeros, are the model's at the coins read off the message's (`Disclosures.Coins.restrict`),
  with zero final rows after the model's (`Disclosures.laterRows_comp_extendMsg`);
* coverage in the message is coverage in the model (`Disclosures.covers_extendMsg_iff`), so
  `GoodSPruned` at those coins gives coverage in the message
  (`Disclosures.coversSPruned_extendMsg`);
* one attempt on the message is perfect HVZK
  (`CompactS.placementS_message_late_checked_hvzk_capstone`).

The per-key statements below are not restated on the message. What remains a reading: that the
Rust's prover commits to the zero extension of the model's words, with the data and the pads
where the model puts them (`compact_mask.rs`), and opens it with the lanes, DEEP counts and
queries of the model. Common `a71b2fe4` implements fixed placement.

At `2 ^ 15` words the general statement is the existing one:
`KeyOpening.recovery15.layout` is `recoveryLayout` (`recovery15_layout`, by definition), and
the `example` after it proves the statement of
`recovery_placementS_successOnly_pruned_hvzk_capstone` word for word from
`opening_successOnly_pruned_hvzk_capstone`.

## What is not covered

The profile `p`, the compiled relation `P`, the tables, the prover model and the facts `H` on
single steps are parameters and hypotheses: these are statements about the proof system, not
about one circuit. No hash layer. No probability that an attempt passes. No view that contains a
failed attempt. No per-key statement on the Rust's message of `2 ^ n` words, and the readings
that tie it to the prefix model (see above).
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Prune

/-! ## The layouts -/

/-- **The committed vector as data of an opening.** If the committed words and the region fit
in the words of the model (the occupied prefix of the message), the committed words are the last
words of the model and none is in the region. The committed word with flat index `i` is at the
word `O.words - dataWords p words + i` of the model. -/
def _root_.PQZcash.Hinoki.ZK.LayoutS.KeyOpening.layout (O : KeyOpening) (p : Profile) (words : ℕ)
    (h : dataWords p words + O.region ≤ O.words) : LayoutS.DataLayout O.S (DataIdx p words) :=
  O.dataOf (flatIdx p words) h

/-- At `2 ^ 15` words the layout of an opening is `recoveryLayout`. -/
theorem recovery15_layout (p : Profile) (words : ℕ) (h : dataWords p words ≤ 30720) :
    KeyOpening.recovery15.layout p words ((KeyOpening.recovery15_fit _).2 h) =
      recoveryLayout p words h :=
  rfl

/-- The committed vector as data of the fixed placement at IronwoodJoinSplit with two inputs, for
committed words that fill `242` blocks of 128 words: then the region of 3072 words and the data
occupy the 266 blocks of the opening (`KeyOpening.joinSplit2_occupied`), and the data end at its
last word. -/
def joinSplit2Layout (p : Profile) (words : ℕ) (h : (dataWords p words + 127) / 128 = 242) :
    LayoutS.DataLayout joinSplit2S (DataIdx p words) :=
  KeyOpening.joinSplit2.layout p words
    (KeyOpening.joinSplit2.fit_of_occupied
      ((KeyOpening.joinSplit2_occupied _).2 (by omega)))

/-- The committed vector as data of the fixed placement at OrchardRecovery, for committed words that
fill `270` blocks of 128 words: then the region of 3072 words and the data occupy the 294 blocks of
the opening (`KeyOpening.orchardRecovery_occupied`), and the data end at its last word. -/
def orchardRecoveryLayout (p : Profile) (words : ℕ) (h : (dataWords p words + 127) / 128 = 270) :
    LayoutS.DataLayout orchardRecoveryS (DataIdx p words) :=
  KeyOpening.orchardRecovery.layout p words
    (KeyOpening.orchardRecovery.fit_of_occupied
      ((KeyOpening.orchardRecovery_occupied _).2 (by omega)))

/-- The committed vector as data of the fixed placement at SaplingRecovery, for committed words that
fill `406` blocks of 128 words: then the region of 3072 words and the data occupy the 430 blocks of
the opening (`KeyOpening.saplingRecovery_occupied`), and the data end at its last word. -/
def saplingRecoveryLayout (p : Profile) (words : ℕ) (h : (dataWords p words + 127) / 128 = 406) :
    LayoutS.DataLayout saplingRecoveryS (DataIdx p words) :=
  KeyOpening.saplingRecovery.layout p words
    (KeyOpening.saplingRecovery.fit_of_occupied
      ((KeyOpening.saplingRecovery_occupied _).2 (by omega)))

/-- The committed vector as data of the fixed placement at IronwoodJoinSplit with five inputs, for
committed words that fill `542` blocks of 128 words: then the region of 3072 words and the data
occupy the 566 blocks of the opening (`KeyOpening.joinSplit5_occupied`), and the data end at its
last word. -/
def joinSplit5Layout (p : Profile) (words : ℕ) (h : (dataWords p words + 127) / 128 = 542) :
    LayoutS.DataLayout joinSplit5S (DataIdx p words) :=
  KeyOpening.joinSplit5.layout p words
    (KeyOpening.joinSplit5.fit_of_occupied
      ((KeyOpening.joinSplit5_occupied _).2 (by omega)))

/-- The committed vector as data of the fixed placement at the key switch, for at most `3712`
committed words. The data end at word 6783 and none is below word 3072. -/
def keySwitchLayout (p : Profile) (words : ℕ) (h : dataWords p words ≤ 3712) :
    LayoutS.DataLayout keySwitchS (DataIdx p words) :=
  KeyOpening.keySwitch.layout p words ((KeyOpening.keySwitch_fit _).2 h)

section Endpoints

open scoped ENNReal

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd Why : Type} {OC : Type*} {p : Profile} {G : Geometry}
  {S : Placement G} {P : Compiled p Fp Fq2 Stmt Hd (Fin G.pins → F128)}
  {T : Tables p Fp Fq2 Stmt Hd (Fin G.pins → F128)}
  {M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin G.pins → F128)
    (Data p P.witnessWords)}
  {C : Committed p P.witnessWords Fp Fq2 Stmt Wit} {ν : Laws (sorts Fp Fq2) HC}
  {Satisfies : Stmt → Wit → Prop} {header : Stmt → HC → Hd}

/-! ## Any geometry, placement and layout, with the public check -/

/-- **Hiding given the check, one attempt, coins first.** For every geometry, placement and
data layout, the whole view of one attempt with the pin solve and the late check
`checkOf D F _` has the law of `attemptSimulator`. Named assumptions: `H`, the facts on single
steps of the clear prover; `hall`, every header is possible. -/
theorem recovery_compact_lateChecked_checked_hvzk_capstone
    (D : LayoutS.DataLayout S (DataIdx p P.witnessWords)) (F : Frame F128 G Hd OC)
    (piv : Fin G.pins → S.PadIdx) (ν' : PMF OC)
    (H : StepFacts P T C M (replay (Why := Why) P header) ν Satisfies)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, header x hc = hd) :
    PerfectHVZK Satisfies
      (attemptLaw M (replay (Why := Why) P header) (tapes ν (schedule p)) D F piv ν'
        (lateCheck (checkOf D F (replay (Why := Why) P header).query)))
      (attemptSimulator (replay (Why := Why) P header) ν D F piv ν'
        (checkOf D F (replay (Why := Why) P header).query)) :=
  recovery_compact_lateChecked_pruned_hvzk_capstone D F piv ν' _ H hall
    fun _ _ _ _ _ _ _ hg => goodSPruned_of_goodCheckPruned _ _ _ hg

/-- **Hiding given the check, exact: the step list with the compact opening of a placement S,
success only.** For every geometry, placement and data layout, and for every satisfying
witness, what the retrying prover publishes has the law of `retrySimulator`, which takes no
witness. The check of an attempt is `checkOf D F _`: the test `Prune.goodCheckPruned` at the
coins of the frame and the extended weights of the query.

Named assumptions: `H`, the facts on single steps of the clear prover. `hall`, every header is
possible. The frame `F`, the law `ν'`, the pivots `piv`, `part` and `c` are parameters. It does
not cover the hash layer, the probability that an attempt fails, a view that contains a failed
attempt, or the steps of the list beyond `H`. -/
theorem recovery_compact_successOnly_checked_hvzk_capstone
    {Part : FinalPub p Fp Fq2 Stmt Hd G OC → Type*}
    (D : LayoutS.DataLayout S (DataIdx p P.witnessWords)) (F : Frame F128 G Hd OC)
    (piv : Fin G.pins → S.PadIdx) (ν' : PMF OC)
    (H : StepFacts P T C M (replay (Why := Why) P header) ν Satisfies)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, header x hc = hd)
    (part : ∀ (_ : Hd) (_ : Fin G.pins → F128) (pub : FinalPub p Fp Fq2 Stmt Hd G OC),
      (Fin G.laterCount → F128) → Part pub) (c : ℕ) :
    PerfectHVZK Satisfies
      (publishedLaw M (replay (Why := Why) P header) (tapes ν (schedule p)) D F piv ν'
        (checkOf D F (replay (Why := Why) P header).query) part c)
      (retrySimulator (replay (Why := Why) P header) ν D F piv ν'
        (checkOf D F (replay (Why := Why) P header).query) c) :=
  recovery_compact_successOnly_pruned_hvzk_capstone D F piv ν' _ H hall
    (fun _ _ _ _ _ _ _ hg => goodSPruned_of_goodCheckPruned _ _ _ hg) part c

end Endpoints

section KeyOpening

open scoped ENNReal

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd Why : Type} {OC : Type*} {p : Profile} (O : KeyOpening)
  {P : Compiled p Fp Fq2 Stmt Hd (Fin O.G.pins → F128)}
  {T : Tables p Fp Fq2 Stmt Hd (Fin O.G.pins → F128)}
  {M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin O.G.pins → F128)
    (Data p P.witnessWords)}
  {C : Committed p P.witnessWords Fp Fq2 Stmt Wit} {ν : Laws (sorts Fp Fq2) HC}
  {Satisfies : Stmt → Wit → Prop} {header : Stmt → HC → Hd}

/-! ## Any opening -/

/-- **Hiding for an opening, with the check a parameter.**
`recovery_compact_successOnly_pruned_hvzk_capstone` for the placement of the opening `O` and
the layout `O.layout`. Conditional on `hfit`: the committed words and the region of `O` fit in
its words, the occupied prefix of the message. The other assumptions are unchanged, with
`GoodSPruned` at `O.S`. -/
theorem opening_successOnly_pruned_hvzk_capstone
    {Part : FinalPub p Fp Fq2 Stmt Hd O.G OC → Type*}
    (hfit : dataWords p P.witnessWords + O.region ≤ O.words) (F : Frame F128 O.G Hd OC)
    (piv : Fin O.G.pins → O.S.PadIdx) (ν' : PMF OC)
    (good : Hd → (Fin O.G.pins → F128) → FinalPub p Fp Fq2 Stmt Hd O.G OC → Bool)
    (H : StepFacts P T C M (replay (Why := Why) P header) ν Satisfies)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, header x hc = hd)
    (hgood : ∀ x hd h pub oc,
      (publicGame (replay (Why := Why) P header) (schedule p)).SimReachable
        (tapes ν (schedule p)) x hd h pub →
      oc ∈ ν'.support → good hd h (hd, pub, oc) = true →
        GoodSPruned O.S (F.coins hd oc)
          ((O.layout p P.witnessWords hfit).extend ((replay (Why := Why) P header).query pub)))
    (part : ∀ (_ : Hd) (_ : Fin O.G.pins → F128) (pub : FinalPub p Fp Fq2 Stmt Hd O.G OC),
      (Fin O.G.laterCount → F128) → Part pub) (c : ℕ) :
    PerfectHVZK Satisfies
      (publishedLaw M (replay (Why := Why) P header) (tapes ν (schedule p))
        (O.layout p P.witnessWords hfit) F piv ν' good part c)
      (retrySimulator (replay (Why := Why) P header) ν (O.layout p P.witnessWords hfit) F piv ν'
        good c) :=
  recovery_compact_successOnly_pruned_hvzk_capstone _ F piv ν' good H hall hgood part c

/-- **Hiding given the check, for an opening.** For every opening `O` whose words, the occupied
prefix of the message, hold the committed words after its region (`hfit`), and for every
satisfying witness, what the retrying prover publishes has the law of `retrySimulator`. The
check of an attempt is the test `Prune.goodCheckPruned` (`checkOf`). Named assumptions: `hfit`;
`H`, the facts on single steps of the clear prover; `hall`, every header is possible. What it
does not cover is listed at `recovery_compact_successOnly_checked_hvzk_capstone`. -/
theorem opening_successOnly_checked_hvzk_capstone
    {Part : FinalPub p Fp Fq2 Stmt Hd O.G OC → Type*}
    (hfit : dataWords p P.witnessWords + O.region ≤ O.words) (F : Frame F128 O.G Hd OC)
    (piv : Fin O.G.pins → O.S.PadIdx) (ν' : PMF OC)
    (H : StepFacts P T C M (replay (Why := Why) P header) ν Satisfies)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, header x hc = hd)
    (part : ∀ (_ : Hd) (_ : Fin O.G.pins → F128) (pub : FinalPub p Fp Fq2 Stmt Hd O.G OC),
      (Fin O.G.laterCount → F128) → Part pub) (c : ℕ) :
    PerfectHVZK Satisfies
      (publishedLaw M (replay (Why := Why) P header) (tapes ν (schedule p))
        (O.layout p P.witnessWords hfit) F piv ν'
        (checkOf (O.layout p P.witnessWords hfit) F (replay (Why := Why) P header).query) part c)
      (retrySimulator (replay (Why := Why) P header) ν (O.layout p P.witnessWords hfit) F piv ν'
        (checkOf (O.layout p P.witnessWords hfit) F (replay (Why := Why) P header).query) c) :=
  StepList.opening_successOnly_checked_hvzk_capstone (𝔖 := sorts Fp Fq2) (kind := kind p) O
    (flatIdx p P.witnessWords) hfit F piv (blindSq p P.witnessWords) ν'
    H.localFacts.obligations.honest hall (fun _ _ _ _ hr => query_blindSq_of_simReachable hr)
    part c

end KeyOpening

section Sizes

open scoped ENNReal

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd Why : Type} {OC : Type*} {p : Profile}
  {ν : Laws (sorts Fp Fq2) HC} {Satisfies : Stmt → Wit → Prop} {header : Stmt → HC → Hd}

/-! ## The sizes -/

/-- At `2 ^ 15` words the statement for an opening is the statement of
`recovery_placementS_successOnly_pruned_hvzk_capstone`, word for word. -/
example
    {P : Compiled p Fp Fq2 Stmt Hd (Fin Geometry.recovery.pins → F128)}
    {T : Tables p Fp Fq2 Stmt Hd (Fin Geometry.recovery.pins → F128)}
    {M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin Geometry.recovery.pins → F128)
      (Data p P.witnessWords)}
    {C : Committed p P.witnessWords Fp Fq2 Stmt Wit}
    {Part : FinalPub p Fp Fq2 Stmt Hd Geometry.recovery OC → Type*}
    (hwords : dataWords p P.witnessWords ≤ 30720) (F : Frame F128 Geometry.recovery Hd OC)
    (piv : Fin Geometry.recovery.pins → recoveryS.PadIdx) (ν' : PMF OC)
    (good : Hd → (Fin Geometry.recovery.pins → F128) →
      FinalPub p Fp Fq2 Stmt Hd Geometry.recovery OC → Bool)
    (H : StepFacts P T C M (replay (Why := Why) P header) ν Satisfies)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, header x hc = hd)
    (hgood : ∀ x hd h pub oc,
      (publicGame (replay (Why := Why) P header) (schedule p)).SimReachable
        (tapes ν (schedule p)) x hd h pub →
      oc ∈ ν'.support → good hd h (hd, pub, oc) = true →
        GoodSPruned recoveryS (F.coins hd oc)
          ((recoveryLayout p P.witnessWords hwords).extend
            ((replay (Why := Why) P header).query pub)))
    (part : ∀ (_ : Hd) (_ : Fin Geometry.recovery.pins → F128)
      (pub : FinalPub p Fp Fq2 Stmt Hd Geometry.recovery OC),
      (Fin Geometry.recovery.laterCount → F128) → Part pub) (c : ℕ) :
    PerfectHVZK Satisfies
      (publishedLaw M (replay (Why := Why) P header) (tapes ν (schedule p))
        (recoveryLayout p P.witnessWords hwords) F piv ν' good part c)
      (retrySimulator (replay (Why := Why) P header) ν (recoveryLayout p P.witnessWords hwords)
        F piv ν' good c) :=
  opening_successOnly_pruned_hvzk_capstone KeyOpening.recovery15
    ((KeyOpening.recovery15_fit _).2 hwords) F piv ν' good H hall hgood part c

/-- **Hiding at IronwoodJoinSplit with two inputs, with the check a parameter.**
`recovery_compact_successOnly_pruned_hvzk_capstone` for the placement `joinSplit2S` and the layout
`joinSplit2Layout`. Conditional on `hblocks`: the committed words fill `242` blocks of 128 words,
the data lengths that the opening of the key serves. The other assumptions are unchanged, with
`GoodSPruned` at `joinSplit2S`.

The statement is about the prefix model. The disclosures of the Rust's message, read on the
model's words extended by zeros, are the model's (module docstring, "The prefix model"). -/
theorem joinSplit2_successOnly_pruned_hvzk_capstone
    {P : Compiled p Fp Fq2 Stmt Hd (Fin Geometry.joinSplit2.pins → F128)}
    {T : Tables p Fp Fq2 Stmt Hd (Fin Geometry.joinSplit2.pins → F128)}
    {M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin Geometry.joinSplit2.pins → F128)
      (Data p P.witnessWords)}
    {C : Committed p P.witnessWords Fp Fq2 Stmt Wit}
    {Part : FinalPub p Fp Fq2 Stmt Hd Geometry.joinSplit2 OC → Type*}
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 242)
    (F : Frame F128 Geometry.joinSplit2 Hd OC)
    (piv : Fin Geometry.joinSplit2.pins → joinSplit2S.PadIdx) (ν' : PMF OC)
    (good : Hd → (Fin Geometry.joinSplit2.pins → F128) →
      FinalPub p Fp Fq2 Stmt Hd Geometry.joinSplit2 OC → Bool)
    (H : StepFacts P T C M (replay (Why := Why) P header) ν Satisfies)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, header x hc = hd)
    (hgood : ∀ x hd h pub oc,
      (publicGame (replay (Why := Why) P header) (schedule p)).SimReachable
        (tapes ν (schedule p)) x hd h pub →
      oc ∈ ν'.support → good hd h (hd, pub, oc) = true →
        GoodSPruned joinSplit2S (F.coins hd oc)
          ((joinSplit2Layout p P.witnessWords hblocks).extend
            ((replay (Why := Why) P header).query pub)))
    (part : ∀ (_ : Hd) (_ : Fin Geometry.joinSplit2.pins → F128)
      (pub : FinalPub p Fp Fq2 Stmt Hd Geometry.joinSplit2 OC),
      (Fin Geometry.joinSplit2.laterCount → F128) → Part pub) (c : ℕ) :
    PerfectHVZK Satisfies
      (publishedLaw M (replay (Why := Why) P header) (tapes ν (schedule p))
        (joinSplit2Layout p P.witnessWords hblocks) F piv ν' good part c)
      (retrySimulator (replay (Why := Why) P header) ν
        (joinSplit2Layout p P.witnessWords hblocks) F piv ν' good c) :=
  recovery_compact_successOnly_pruned_hvzk_capstone _ F piv ν' good H hall hgood part c

/-- **Hiding given the check at IronwoodJoinSplit with two inputs.** For every profile and compiled
relation whose committed words fill `242` blocks of 128 words (`hblocks`), and for every satisfying
witness, what the retrying prover publishes has the law of `retrySimulator`, which takes no witness.
The placement is `joinSplit2S`, the layout `joinSplit2Layout`, and the check of an attempt is the
test `Prune.goodCheckPruned` (`checkOf`).

Named assumptions: `hblocks`. `H`, the facts on single steps of the clear prover. `hall`, every
header is possible. It does not cover the hash layer, the probability that an attempt fails, a view
that contains a failed attempt, or the steps of the list beyond `H`.

The statement is about the prefix model. The disclosures of the Rust's message, read on the
model's words extended by zeros, are the model's (module docstring, "The prefix model"). -/
theorem joinSplit2_successOnly_checked_hvzk_capstone
    {P : Compiled p Fp Fq2 Stmt Hd (Fin Geometry.joinSplit2.pins → F128)}
    {T : Tables p Fp Fq2 Stmt Hd (Fin Geometry.joinSplit2.pins → F128)}
    {M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin Geometry.joinSplit2.pins → F128)
      (Data p P.witnessWords)}
    {C : Committed p P.witnessWords Fp Fq2 Stmt Wit}
    {Part : FinalPub p Fp Fq2 Stmt Hd Geometry.joinSplit2 OC → Type*}
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 242)
    (F : Frame F128 Geometry.joinSplit2 Hd OC)
    (piv : Fin Geometry.joinSplit2.pins → joinSplit2S.PadIdx) (ν' : PMF OC)
    (H : StepFacts P T C M (replay (Why := Why) P header) ν Satisfies)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, header x hc = hd)
    (part : ∀ (_ : Hd) (_ : Fin Geometry.joinSplit2.pins → F128)
      (pub : FinalPub p Fp Fq2 Stmt Hd Geometry.joinSplit2 OC),
      (Fin Geometry.joinSplit2.laterCount → F128) → Part pub) (c : ℕ) :
    PerfectHVZK Satisfies
      (publishedLaw M (replay (Why := Why) P header) (tapes ν (schedule p))
        (joinSplit2Layout p P.witnessWords hblocks) F piv ν'
        (checkOf (joinSplit2Layout p P.witnessWords hblocks) F
          (replay (Why := Why) P header).query) part c)
      (retrySimulator (replay (Why := Why) P header) ν
        (joinSplit2Layout p P.witnessWords hblocks) F piv ν'
        (checkOf (joinSplit2Layout p P.witnessWords hblocks) F
          (replay (Why := Why) P header).query) c) :=
  recovery_compact_successOnly_checked_hvzk_capstone _ F piv ν' H hall part c

/-- **Hiding at OrchardRecovery, with the check a parameter.**
`recovery_compact_successOnly_pruned_hvzk_capstone` for the placement `orchardRecoveryS` and the
layout `orchardRecoveryLayout`. Conditional on `hblocks`: the committed words fill `270` blocks of
128 words, the data lengths that the opening of the key serves. The other assumptions are unchanged,
with `GoodSPruned` at `orchardRecoveryS`.

The statement is about the prefix model. The disclosures of the Rust's message, read on the
model's words extended by zeros, are the model's (module docstring, "The prefix model"). -/
theorem orchardRecovery_successOnly_pruned_hvzk_capstone
    {P : Compiled p Fp Fq2 Stmt Hd (Fin Geometry.orchardRecovery.pins → F128)}
    {T : Tables p Fp Fq2 Stmt Hd (Fin Geometry.orchardRecovery.pins → F128)}
    {M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin Geometry.orchardRecovery.pins → F128)
      (Data p P.witnessWords)}
    {C : Committed p P.witnessWords Fp Fq2 Stmt Wit}
    {Part : FinalPub p Fp Fq2 Stmt Hd Geometry.orchardRecovery OC → Type*}
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 270)
    (F : Frame F128 Geometry.orchardRecovery Hd OC)
    (piv : Fin Geometry.orchardRecovery.pins → orchardRecoveryS.PadIdx) (ν' : PMF OC)
    (good : Hd → (Fin Geometry.orchardRecovery.pins → F128) →
      FinalPub p Fp Fq2 Stmt Hd Geometry.orchardRecovery OC → Bool)
    (H : StepFacts P T C M (replay (Why := Why) P header) ν Satisfies)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, header x hc = hd)
    (hgood : ∀ x hd h pub oc,
      (publicGame (replay (Why := Why) P header) (schedule p)).SimReachable
        (tapes ν (schedule p)) x hd h pub →
      oc ∈ ν'.support → good hd h (hd, pub, oc) = true →
        GoodSPruned orchardRecoveryS (F.coins hd oc)
          ((orchardRecoveryLayout p P.witnessWords hblocks).extend
            ((replay (Why := Why) P header).query pub)))
    (part : ∀ (_ : Hd) (_ : Fin Geometry.orchardRecovery.pins → F128)
      (pub : FinalPub p Fp Fq2 Stmt Hd Geometry.orchardRecovery OC),
      (Fin Geometry.orchardRecovery.laterCount → F128) → Part pub) (c : ℕ) :
    PerfectHVZK Satisfies
      (publishedLaw M (replay (Why := Why) P header) (tapes ν (schedule p))
        (orchardRecoveryLayout p P.witnessWords hblocks) F piv ν' good part c)
      (retrySimulator (replay (Why := Why) P header) ν
        (orchardRecoveryLayout p P.witnessWords hblocks) F piv ν' good c) :=
  recovery_compact_successOnly_pruned_hvzk_capstone _ F piv ν' good H hall hgood part c

/-- **Hiding given the check at OrchardRecovery.** For every profile and compiled relation whose
committed words fill `270` blocks of 128 words (`hblocks`), and for every satisfying witness, what
the retrying prover publishes has the law of `retrySimulator`, which takes no witness. The placement
is `orchardRecoveryS`, the layout `orchardRecoveryLayout`, and the check of an attempt is the test
`Prune.goodCheckPruned` (`checkOf`).

Named assumptions: `hblocks`. `H`, the facts on single steps of the clear prover. `hall`, every
header is possible. It does not cover the hash layer, the probability that an attempt fails, a view
that contains a failed attempt, or the steps of the list beyond `H`.

The statement is about the prefix model. The disclosures of the Rust's message, read on the
model's words extended by zeros, are the model's (module docstring, "The prefix model"). -/
theorem orchardRecovery_successOnly_checked_hvzk_capstone
    {P : Compiled p Fp Fq2 Stmt Hd (Fin Geometry.orchardRecovery.pins → F128)}
    {T : Tables p Fp Fq2 Stmt Hd (Fin Geometry.orchardRecovery.pins → F128)}
    {M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin Geometry.orchardRecovery.pins → F128)
      (Data p P.witnessWords)}
    {C : Committed p P.witnessWords Fp Fq2 Stmt Wit}
    {Part : FinalPub p Fp Fq2 Stmt Hd Geometry.orchardRecovery OC → Type*}
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 270)
    (F : Frame F128 Geometry.orchardRecovery Hd OC)
    (piv : Fin Geometry.orchardRecovery.pins → orchardRecoveryS.PadIdx) (ν' : PMF OC)
    (H : StepFacts P T C M (replay (Why := Why) P header) ν Satisfies)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, header x hc = hd)
    (part : ∀ (_ : Hd) (_ : Fin Geometry.orchardRecovery.pins → F128)
      (pub : FinalPub p Fp Fq2 Stmt Hd Geometry.orchardRecovery OC),
      (Fin Geometry.orchardRecovery.laterCount → F128) → Part pub) (c : ℕ) :
    PerfectHVZK Satisfies
      (publishedLaw M (replay (Why := Why) P header) (tapes ν (schedule p))
        (orchardRecoveryLayout p P.witnessWords hblocks) F piv ν'
        (checkOf (orchardRecoveryLayout p P.witnessWords hblocks) F
          (replay (Why := Why) P header).query) part c)
      (retrySimulator (replay (Why := Why) P header) ν
        (orchardRecoveryLayout p P.witnessWords hblocks) F piv ν'
        (checkOf (orchardRecoveryLayout p P.witnessWords hblocks) F
          (replay (Why := Why) P header).query) c) :=
  recovery_compact_successOnly_checked_hvzk_capstone _ F piv ν' H hall part c

/-- **Hiding at SaplingRecovery, with the check a parameter.**
`recovery_compact_successOnly_pruned_hvzk_capstone` for the placement `saplingRecoveryS` and the
layout `saplingRecoveryLayout`. Conditional on `hblocks`: the committed words fill `406` blocks of
128 words, the data lengths that the opening of the key serves. The other assumptions are unchanged,
with `GoodSPruned` at `saplingRecoveryS`.

The statement is about the prefix model. The disclosures of the Rust's message, read on the
model's words extended by zeros, are the model's (module docstring, "The prefix model"). -/
theorem saplingRecovery_successOnly_pruned_hvzk_capstone
    {P : Compiled p Fp Fq2 Stmt Hd (Fin Geometry.saplingRecovery.pins → F128)}
    {T : Tables p Fp Fq2 Stmt Hd (Fin Geometry.saplingRecovery.pins → F128)}
    {M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin Geometry.saplingRecovery.pins → F128)
      (Data p P.witnessWords)}
    {C : Committed p P.witnessWords Fp Fq2 Stmt Wit}
    {Part : FinalPub p Fp Fq2 Stmt Hd Geometry.saplingRecovery OC → Type*}
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 406)
    (F : Frame F128 Geometry.saplingRecovery Hd OC)
    (piv : Fin Geometry.saplingRecovery.pins → saplingRecoveryS.PadIdx) (ν' : PMF OC)
    (good : Hd → (Fin Geometry.saplingRecovery.pins → F128) →
      FinalPub p Fp Fq2 Stmt Hd Geometry.saplingRecovery OC → Bool)
    (H : StepFacts P T C M (replay (Why := Why) P header) ν Satisfies)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, header x hc = hd)
    (hgood : ∀ x hd h pub oc,
      (publicGame (replay (Why := Why) P header) (schedule p)).SimReachable
        (tapes ν (schedule p)) x hd h pub →
      oc ∈ ν'.support → good hd h (hd, pub, oc) = true →
        GoodSPruned saplingRecoveryS (F.coins hd oc)
          ((saplingRecoveryLayout p P.witnessWords hblocks).extend
            ((replay (Why := Why) P header).query pub)))
    (part : ∀ (_ : Hd) (_ : Fin Geometry.saplingRecovery.pins → F128)
      (pub : FinalPub p Fp Fq2 Stmt Hd Geometry.saplingRecovery OC),
      (Fin Geometry.saplingRecovery.laterCount → F128) → Part pub) (c : ℕ) :
    PerfectHVZK Satisfies
      (publishedLaw M (replay (Why := Why) P header) (tapes ν (schedule p))
        (saplingRecoveryLayout p P.witnessWords hblocks) F piv ν' good part c)
      (retrySimulator (replay (Why := Why) P header) ν
        (saplingRecoveryLayout p P.witnessWords hblocks) F piv ν' good c) :=
  recovery_compact_successOnly_pruned_hvzk_capstone _ F piv ν' good H hall hgood part c

/-- **Hiding given the check at SaplingRecovery.** For every profile and compiled relation whose
committed words fill `406` blocks of 128 words (`hblocks`), and for every satisfying witness, what
the retrying prover publishes has the law of `retrySimulator`, which takes no witness. The placement
is `saplingRecoveryS`, the layout `saplingRecoveryLayout`, and the check of an attempt is the test
`Prune.goodCheckPruned` (`checkOf`).

Named assumptions: `hblocks`. `H`, the facts on single steps of the clear prover. `hall`, every
header is possible. It does not cover the hash layer, the probability that an attempt fails, a view
that contains a failed attempt, or the steps of the list beyond `H`.

The statement is about the prefix model. The disclosures of the Rust's message, read on the
model's words extended by zeros, are the model's (module docstring, "The prefix model"). -/
theorem saplingRecovery_successOnly_checked_hvzk_capstone
    {P : Compiled p Fp Fq2 Stmt Hd (Fin Geometry.saplingRecovery.pins → F128)}
    {T : Tables p Fp Fq2 Stmt Hd (Fin Geometry.saplingRecovery.pins → F128)}
    {M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin Geometry.saplingRecovery.pins → F128)
      (Data p P.witnessWords)}
    {C : Committed p P.witnessWords Fp Fq2 Stmt Wit}
    {Part : FinalPub p Fp Fq2 Stmt Hd Geometry.saplingRecovery OC → Type*}
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 406)
    (F : Frame F128 Geometry.saplingRecovery Hd OC)
    (piv : Fin Geometry.saplingRecovery.pins → saplingRecoveryS.PadIdx) (ν' : PMF OC)
    (H : StepFacts P T C M (replay (Why := Why) P header) ν Satisfies)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, header x hc = hd)
    (part : ∀ (_ : Hd) (_ : Fin Geometry.saplingRecovery.pins → F128)
      (pub : FinalPub p Fp Fq2 Stmt Hd Geometry.saplingRecovery OC),
      (Fin Geometry.saplingRecovery.laterCount → F128) → Part pub) (c : ℕ) :
    PerfectHVZK Satisfies
      (publishedLaw M (replay (Why := Why) P header) (tapes ν (schedule p))
        (saplingRecoveryLayout p P.witnessWords hblocks) F piv ν'
        (checkOf (saplingRecoveryLayout p P.witnessWords hblocks) F
          (replay (Why := Why) P header).query) part c)
      (retrySimulator (replay (Why := Why) P header) ν
        (saplingRecoveryLayout p P.witnessWords hblocks) F piv ν'
        (checkOf (saplingRecoveryLayout p P.witnessWords hblocks) F
          (replay (Why := Why) P header).query) c) :=
  recovery_compact_successOnly_checked_hvzk_capstone _ F piv ν' H hall part c

/-- **Hiding at IronwoodJoinSplit with five inputs, with the check a parameter.**
`recovery_compact_successOnly_pruned_hvzk_capstone` for the placement `joinSplit5S` and the layout
`joinSplit5Layout`. Conditional on `hblocks`: the committed words fill `542` blocks of 128 words,
the data lengths that the opening of the key serves. The other assumptions are unchanged, with
`GoodSPruned` at `joinSplit5S`.

The statement is about the prefix model. The disclosures of the Rust's message, read on the
model's words extended by zeros, are the model's (module docstring, "The prefix model"). -/
theorem joinSplit5_successOnly_pruned_hvzk_capstone
    {P : Compiled p Fp Fq2 Stmt Hd (Fin Geometry.joinSplit5.pins → F128)}
    {T : Tables p Fp Fq2 Stmt Hd (Fin Geometry.joinSplit5.pins → F128)}
    {M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin Geometry.joinSplit5.pins → F128)
      (Data p P.witnessWords)}
    {C : Committed p P.witnessWords Fp Fq2 Stmt Wit}
    {Part : FinalPub p Fp Fq2 Stmt Hd Geometry.joinSplit5 OC → Type*}
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 542)
    (F : Frame F128 Geometry.joinSplit5 Hd OC)
    (piv : Fin Geometry.joinSplit5.pins → joinSplit5S.PadIdx) (ν' : PMF OC)
    (good : Hd → (Fin Geometry.joinSplit5.pins → F128) →
      FinalPub p Fp Fq2 Stmt Hd Geometry.joinSplit5 OC → Bool)
    (H : StepFacts P T C M (replay (Why := Why) P header) ν Satisfies)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, header x hc = hd)
    (hgood : ∀ x hd h pub oc,
      (publicGame (replay (Why := Why) P header) (schedule p)).SimReachable
        (tapes ν (schedule p)) x hd h pub →
      oc ∈ ν'.support → good hd h (hd, pub, oc) = true →
        GoodSPruned joinSplit5S (F.coins hd oc)
          ((joinSplit5Layout p P.witnessWords hblocks).extend
            ((replay (Why := Why) P header).query pub)))
    (part : ∀ (_ : Hd) (_ : Fin Geometry.joinSplit5.pins → F128)
      (pub : FinalPub p Fp Fq2 Stmt Hd Geometry.joinSplit5 OC),
      (Fin Geometry.joinSplit5.laterCount → F128) → Part pub) (c : ℕ) :
    PerfectHVZK Satisfies
      (publishedLaw M (replay (Why := Why) P header) (tapes ν (schedule p))
        (joinSplit5Layout p P.witnessWords hblocks) F piv ν' good part c)
      (retrySimulator (replay (Why := Why) P header) ν
        (joinSplit5Layout p P.witnessWords hblocks) F piv ν' good c) :=
  recovery_compact_successOnly_pruned_hvzk_capstone _ F piv ν' good H hall hgood part c

/-- **Hiding given the check at IronwoodJoinSplit with five inputs.** For every profile and compiled
relation whose committed words fill `542` blocks of 128 words (`hblocks`), and for every satisfying
witness, what the retrying prover publishes has the law of `retrySimulator`, which takes no witness.
The placement is `joinSplit5S`, the layout `joinSplit5Layout`, and the check of an attempt is the
test `Prune.goodCheckPruned` (`checkOf`).

Named assumptions: `hblocks`. `H`, the facts on single steps of the clear prover. `hall`, every
header is possible. It does not cover the hash layer, the probability that an attempt fails, a view
that contains a failed attempt, or the steps of the list beyond `H`.

The statement is about the prefix model. The disclosures of the Rust's message, read on the
model's words extended by zeros, are the model's (module docstring, "The prefix model"). -/
theorem joinSplit5_successOnly_checked_hvzk_capstone
    {P : Compiled p Fp Fq2 Stmt Hd (Fin Geometry.joinSplit5.pins → F128)}
    {T : Tables p Fp Fq2 Stmt Hd (Fin Geometry.joinSplit5.pins → F128)}
    {M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin Geometry.joinSplit5.pins → F128)
      (Data p P.witnessWords)}
    {C : Committed p P.witnessWords Fp Fq2 Stmt Wit}
    {Part : FinalPub p Fp Fq2 Stmt Hd Geometry.joinSplit5 OC → Type*}
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 542)
    (F : Frame F128 Geometry.joinSplit5 Hd OC)
    (piv : Fin Geometry.joinSplit5.pins → joinSplit5S.PadIdx) (ν' : PMF OC)
    (H : StepFacts P T C M (replay (Why := Why) P header) ν Satisfies)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, header x hc = hd)
    (part : ∀ (_ : Hd) (_ : Fin Geometry.joinSplit5.pins → F128)
      (pub : FinalPub p Fp Fq2 Stmt Hd Geometry.joinSplit5 OC),
      (Fin Geometry.joinSplit5.laterCount → F128) → Part pub) (c : ℕ) :
    PerfectHVZK Satisfies
      (publishedLaw M (replay (Why := Why) P header) (tapes ν (schedule p))
        (joinSplit5Layout p P.witnessWords hblocks) F piv ν'
        (checkOf (joinSplit5Layout p P.witnessWords hblocks) F
          (replay (Why := Why) P header).query) part c)
      (retrySimulator (replay (Why := Why) P header) ν
        (joinSplit5Layout p P.witnessWords hblocks) F piv ν'
        (checkOf (joinSplit5Layout p P.witnessWords hblocks) F
          (replay (Why := Why) P header).query) c) :=
  recovery_compact_successOnly_checked_hvzk_capstone _ F piv ν' H hall part c

/-- **Hiding at the key switch, with the check a parameter.**
`recovery_compact_successOnly_pruned_hvzk_capstone` for the placement `keySwitchS` and the layout
`keySwitchLayout`. Conditional on `hwords`: there are at most `3712` committed words. The other
assumptions are unchanged, with `GoodSPruned` at `keySwitchS`. -/
theorem keySwitch_successOnly_pruned_hvzk_capstone
    {P : Compiled p Fp Fq2 Stmt Hd (Fin Geometry.keySwitch.pins → F128)}
    {T : Tables p Fp Fq2 Stmt Hd (Fin Geometry.keySwitch.pins → F128)}
    {M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin Geometry.keySwitch.pins → F128)
      (Data p P.witnessWords)}
    {C : Committed p P.witnessWords Fp Fq2 Stmt Wit}
    {Part : FinalPub p Fp Fq2 Stmt Hd Geometry.keySwitch OC → Type*}
    (hwords : dataWords p P.witnessWords ≤ 3712) (F : Frame F128 Geometry.keySwitch Hd OC)
    (piv : Fin Geometry.keySwitch.pins → keySwitchS.PadIdx) (ν' : PMF OC)
    (good : Hd → (Fin Geometry.keySwitch.pins → F128) →
      FinalPub p Fp Fq2 Stmt Hd Geometry.keySwitch OC → Bool)
    (H : StepFacts P T C M (replay (Why := Why) P header) ν Satisfies)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, header x hc = hd)
    (hgood : ∀ x hd h pub oc,
      (publicGame (replay (Why := Why) P header) (schedule p)).SimReachable
        (tapes ν (schedule p)) x hd h pub →
      oc ∈ ν'.support → good hd h (hd, pub, oc) = true →
        GoodSPruned keySwitchS (F.coins hd oc)
          ((keySwitchLayout p P.witnessWords hwords).extend
            ((replay (Why := Why) P header).query pub)))
    (part : ∀ (_ : Hd) (_ : Fin Geometry.keySwitch.pins → F128)
      (pub : FinalPub p Fp Fq2 Stmt Hd Geometry.keySwitch OC),
      (Fin Geometry.keySwitch.laterCount → F128) → Part pub) (c : ℕ) :
    PerfectHVZK Satisfies
      (publishedLaw M (replay (Why := Why) P header) (tapes ν (schedule p))
        (keySwitchLayout p P.witnessWords hwords) F piv ν' good part c)
      (retrySimulator (replay (Why := Why) P header) ν (keySwitchLayout p P.witnessWords hwords)
        F piv ν' good c) :=
  recovery_compact_successOnly_pruned_hvzk_capstone _ F piv ν' good H hall hgood part c

/-- **Hiding given the check at the key switch.** For every profile and compiled relation with at
most `3712` committed words (`hwords`), and for every satisfying witness, what the retrying
prover publishes has the law of `retrySimulator`, which takes no witness. The placement is
`keySwitchS`, the layout `keySwitchLayout`, and the check of an attempt is the test
`Prune.goodCheckPruned` (`checkOf`).

Named assumptions: `hwords`. `H`, the facts on single steps of the clear prover. `hall`, every
header is possible. It does not cover the hash layer, the probability that an attempt fails, a
view that contains a failed attempt, or the steps of the list beyond `H`. -/
theorem keySwitch_successOnly_checked_hvzk_capstone
    {P : Compiled p Fp Fq2 Stmt Hd (Fin Geometry.keySwitch.pins → F128)}
    {T : Tables p Fp Fq2 Stmt Hd (Fin Geometry.keySwitch.pins → F128)}
    {M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin Geometry.keySwitch.pins → F128)
      (Data p P.witnessWords)}
    {C : Committed p P.witnessWords Fp Fq2 Stmt Wit}
    {Part : FinalPub p Fp Fq2 Stmt Hd Geometry.keySwitch OC → Type*}
    (hwords : dataWords p P.witnessWords ≤ 3712) (F : Frame F128 Geometry.keySwitch Hd OC)
    (piv : Fin Geometry.keySwitch.pins → keySwitchS.PadIdx) (ν' : PMF OC)
    (H : StepFacts P T C M (replay (Why := Why) P header) ν Satisfies)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, header x hc = hd)
    (part : ∀ (_ : Hd) (_ : Fin Geometry.keySwitch.pins → F128)
      (pub : FinalPub p Fp Fq2 Stmt Hd Geometry.keySwitch OC),
      (Fin Geometry.keySwitch.laterCount → F128) → Part pub) (c : ℕ) :
    PerfectHVZK Satisfies
      (publishedLaw M (replay (Why := Why) P header) (tapes ν (schedule p))
        (keySwitchLayout p P.witnessWords hwords) F piv ν'
        (checkOf (keySwitchLayout p P.witnessWords hwords) F
          (replay (Why := Why) P header).query) part c)
      (retrySimulator (replay (Why := Why) P header) ν (keySwitchLayout p P.witnessWords hwords)
        F piv ν'
        (checkOf (keySwitchLayout p P.witnessWords hwords) F
          (replay (Why := Why) P header).query) c) :=
  recovery_compact_successOnly_checked_hvzk_capstone _ F piv ν' H hall part c

end Sizes

section Sampled

open scoped ENNReal

open Sampling CompElliptic.Fields.Pasta

variable {Fq2 : Type} [Field Fq2] [Fintype Fq2] [DecidableEq Fq2] {Stmt Wit HC Hd Why : Type}
  {OC : Type*} {p : Profile} {ν : Laws (sorts PallasBaseField Fq2) HC}
  {Satisfies : Stmt → Wit → Prop} {header : Stmt → HC → Hd}

/-! ## The sampled Pallas pads -/

/-- **Hiding given the check, with the sampled Pallas pads.** Under the assumptions of
`recovery_compact_successOnly_checked_hvzk_capstone`, with every Pallas pad of the step list 64
uniform bytes reduced modulo the field size, what the retrying prover publishes is within
`c * (pallasPadCount p * pallasError)` of the law of the same `retrySimulator`, for every
geometry, placement and data layout. -/
theorem recovery_compact_sampled_successOnly_checked_hvzk_error_bound {G : Geometry}
    {S : Placement G} {P : Compiled p PallasBaseField Fq2 Stmt Hd (Fin G.pins → F128)}
    {T : Tables p PallasBaseField Fq2 Stmt Hd (Fin G.pins → F128)}
    {M : ProverModel (sorts PallasBaseField Fq2) (kind p) Stmt Wit Hd (Fin G.pins → F128)
      (Data p P.witnessWords)}
    {C : Committed p P.witnessWords PallasBaseField Fq2 Stmt Wit}
    {Part : FinalPub p PallasBaseField Fq2 Stmt Hd G OC → Type*}
    (D : LayoutS.DataLayout S (DataIdx p P.witnessWords)) (F : Frame F128 G Hd OC)
    (piv : Fin G.pins → S.PadIdx) (ν' : PMF OC)
    (H : StepFacts P T C M (replay (Why := Why) P header) ν Satisfies)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, header x hc = hd)
    (part : ∀ (_ : Hd) (_ : Fin G.pins → F128)
      (pub : FinalPub p PallasBaseField Fq2 Stmt Hd G OC),
      (Fin G.laterCount → F128) → Part pub) (c : ℕ) :
    StatisticalHVZK Satisfies
      (publishedLaw M (replay (Why := Why) P header)
        (sampledTapes (kind p) ν (schedule p) (recoverySampler Fq2)) D F piv ν'
        (checkOf D F (replay (Why := Why) P header).query) part c)
      (retrySimulator (replay (Why := Why) P header) ν D F piv ν'
        (checkOf D F (replay (Why := Why) P header).query) c)
      (c * (pallasPadCount p * pallasError)) :=
  recovery_compact_sampled_successOnly_pruned_hvzk_error_bound D F piv ν' _ H hall
    (fun _ _ _ _ _ _ _ hg => goodSPruned_of_goodCheckPruned _ _ _ hg) part c

/-- **Hiding given the check at IronwoodJoinSplit with two inputs, with the sampled Pallas pads.**
Under the assumptions of `joinSplit2_successOnly_checked_hvzk_capstone`, with every Pallas pad of
the step list 64 uniform bytes reduced modulo the field size, what the retrying prover publishes is
within `c * (pallasPadCount p * pallasError)` of the law of the same `retrySimulator`. The bound
says nothing about how often an attempt fails, and the XOF that gives the bytes is taken as uniform.

The statement is about the prefix model. The disclosures of the Rust's message, read on the
model's words extended by zeros, are the model's (module docstring, "The prefix model").
-/
theorem joinSplit2_sampled_successOnly_checked_hvzk_error_bound
    {P : Compiled p PallasBaseField Fq2 Stmt Hd (Fin Geometry.joinSplit2.pins → F128)}
    {T : Tables p PallasBaseField Fq2 Stmt Hd (Fin Geometry.joinSplit2.pins → F128)}
    {M : ProverModel (sorts PallasBaseField Fq2) (kind p) Stmt Wit Hd
      (Fin Geometry.joinSplit2.pins → F128) (Data p P.witnessWords)}
    {C : Committed p P.witnessWords PallasBaseField Fq2 Stmt Wit}
    {Part : FinalPub p PallasBaseField Fq2 Stmt Hd Geometry.joinSplit2 OC → Type*}
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 242)
    (F : Frame F128 Geometry.joinSplit2 Hd OC)
    (piv : Fin Geometry.joinSplit2.pins → joinSplit2S.PadIdx) (ν' : PMF OC)
    (H : StepFacts P T C M (replay (Why := Why) P header) ν Satisfies)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, header x hc = hd)
    (part : ∀ (_ : Hd) (_ : Fin Geometry.joinSplit2.pins → F128)
      (pub : FinalPub p PallasBaseField Fq2 Stmt Hd Geometry.joinSplit2 OC),
      (Fin Geometry.joinSplit2.laterCount → F128) → Part pub) (c : ℕ) :
    StatisticalHVZK Satisfies
      (publishedLaw M (replay (Why := Why) P header)
        (sampledTapes (kind p) ν (schedule p) (recoverySampler Fq2))
        (joinSplit2Layout p P.witnessWords hblocks) F piv ν'
        (checkOf (joinSplit2Layout p P.witnessWords hblocks) F
          (replay (Why := Why) P header).query) part c)
      (retrySimulator (replay (Why := Why) P header) ν
        (joinSplit2Layout p P.witnessWords hblocks) F piv ν'
        (checkOf (joinSplit2Layout p P.witnessWords hblocks) F
          (replay (Why := Why) P header).query) c)
      (c * (pallasPadCount p * pallasError)) :=
  recovery_compact_sampled_successOnly_checked_hvzk_error_bound _ F piv ν' H hall part c

/-- **Hiding given the check at OrchardRecovery, with the sampled Pallas pads.** Under the
assumptions of `orchardRecovery_successOnly_checked_hvzk_capstone`, with every Pallas pad of the
step list 64 uniform bytes reduced modulo the field size, what the retrying prover publishes is
within `c * (pallasPadCount p * pallasError)` of the law of the same `retrySimulator`. The bound
says nothing about how often an attempt fails, and the XOF that gives the bytes is taken as uniform.

The statement is about the prefix model. The disclosures of the Rust's message, read on the
model's words extended by zeros, are the model's (module docstring, "The prefix model").
-/
theorem orchardRecovery_sampled_successOnly_checked_hvzk_error_bound
    {P : Compiled p PallasBaseField Fq2 Stmt Hd (Fin Geometry.orchardRecovery.pins → F128)}
    {T : Tables p PallasBaseField Fq2 Stmt Hd (Fin Geometry.orchardRecovery.pins → F128)}
    {M : ProverModel (sorts PallasBaseField Fq2) (kind p) Stmt Wit Hd
      (Fin Geometry.orchardRecovery.pins → F128) (Data p P.witnessWords)}
    {C : Committed p P.witnessWords PallasBaseField Fq2 Stmt Wit}
    {Part : FinalPub p PallasBaseField Fq2 Stmt Hd Geometry.orchardRecovery OC → Type*}
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 270)
    (F : Frame F128 Geometry.orchardRecovery Hd OC)
    (piv : Fin Geometry.orchardRecovery.pins → orchardRecoveryS.PadIdx) (ν' : PMF OC)
    (H : StepFacts P T C M (replay (Why := Why) P header) ν Satisfies)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, header x hc = hd)
    (part : ∀ (_ : Hd) (_ : Fin Geometry.orchardRecovery.pins → F128)
      (pub : FinalPub p PallasBaseField Fq2 Stmt Hd Geometry.orchardRecovery OC),
      (Fin Geometry.orchardRecovery.laterCount → F128) → Part pub) (c : ℕ) :
    StatisticalHVZK Satisfies
      (publishedLaw M (replay (Why := Why) P header)
        (sampledTapes (kind p) ν (schedule p) (recoverySampler Fq2))
        (orchardRecoveryLayout p P.witnessWords hblocks) F piv ν'
        (checkOf (orchardRecoveryLayout p P.witnessWords hblocks) F
          (replay (Why := Why) P header).query) part c)
      (retrySimulator (replay (Why := Why) P header) ν
        (orchardRecoveryLayout p P.witnessWords hblocks) F piv ν'
        (checkOf (orchardRecoveryLayout p P.witnessWords hblocks) F
          (replay (Why := Why) P header).query) c)
      (c * (pallasPadCount p * pallasError)) :=
  recovery_compact_sampled_successOnly_checked_hvzk_error_bound _ F piv ν' H hall part c

/-- **Hiding given the check at SaplingRecovery, with the sampled Pallas pads.** Under the
assumptions of `saplingRecovery_successOnly_checked_hvzk_capstone`, with every Pallas pad of the
step list 64 uniform bytes reduced modulo the field size, what the retrying prover publishes is
within `c * (pallasPadCount p * pallasError)` of the law of the same `retrySimulator`. The bound
says nothing about how often an attempt fails, and the XOF that gives the bytes is taken as uniform.

The statement is about the prefix model. The disclosures of the Rust's message, read on the
model's words extended by zeros, are the model's (module docstring, "The prefix model").
-/
theorem saplingRecovery_sampled_successOnly_checked_hvzk_error_bound
    {P : Compiled p PallasBaseField Fq2 Stmt Hd (Fin Geometry.saplingRecovery.pins → F128)}
    {T : Tables p PallasBaseField Fq2 Stmt Hd (Fin Geometry.saplingRecovery.pins → F128)}
    {M : ProverModel (sorts PallasBaseField Fq2) (kind p) Stmt Wit Hd
      (Fin Geometry.saplingRecovery.pins → F128) (Data p P.witnessWords)}
    {C : Committed p P.witnessWords PallasBaseField Fq2 Stmt Wit}
    {Part : FinalPub p PallasBaseField Fq2 Stmt Hd Geometry.saplingRecovery OC → Type*}
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 406)
    (F : Frame F128 Geometry.saplingRecovery Hd OC)
    (piv : Fin Geometry.saplingRecovery.pins → saplingRecoveryS.PadIdx) (ν' : PMF OC)
    (H : StepFacts P T C M (replay (Why := Why) P header) ν Satisfies)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, header x hc = hd)
    (part : ∀ (_ : Hd) (_ : Fin Geometry.saplingRecovery.pins → F128)
      (pub : FinalPub p PallasBaseField Fq2 Stmt Hd Geometry.saplingRecovery OC),
      (Fin Geometry.saplingRecovery.laterCount → F128) → Part pub) (c : ℕ) :
    StatisticalHVZK Satisfies
      (publishedLaw M (replay (Why := Why) P header)
        (sampledTapes (kind p) ν (schedule p) (recoverySampler Fq2))
        (saplingRecoveryLayout p P.witnessWords hblocks) F piv ν'
        (checkOf (saplingRecoveryLayout p P.witnessWords hblocks) F
          (replay (Why := Why) P header).query) part c)
      (retrySimulator (replay (Why := Why) P header) ν
        (saplingRecoveryLayout p P.witnessWords hblocks) F piv ν'
        (checkOf (saplingRecoveryLayout p P.witnessWords hblocks) F
          (replay (Why := Why) P header).query) c)
      (c * (pallasPadCount p * pallasError)) :=
  recovery_compact_sampled_successOnly_checked_hvzk_error_bound _ F piv ν' H hall part c

/-- **Hiding given the check at IronwoodJoinSplit with five inputs, with the sampled Pallas pads.**
Under the assumptions of `joinSplit5_successOnly_checked_hvzk_capstone`, with every Pallas pad of
the step list 64 uniform bytes reduced modulo the field size, what the retrying prover publishes is
within `c * (pallasPadCount p * pallasError)` of the law of the same `retrySimulator`. The bound
says nothing about how often an attempt fails, and the XOF that gives the bytes is taken as uniform.

The statement is about the prefix model. The disclosures of the Rust's message, read on the
model's words extended by zeros, are the model's (module docstring, "The prefix model").
-/
theorem joinSplit5_sampled_successOnly_checked_hvzk_error_bound
    {P : Compiled p PallasBaseField Fq2 Stmt Hd (Fin Geometry.joinSplit5.pins → F128)}
    {T : Tables p PallasBaseField Fq2 Stmt Hd (Fin Geometry.joinSplit5.pins → F128)}
    {M : ProverModel (sorts PallasBaseField Fq2) (kind p) Stmt Wit Hd
      (Fin Geometry.joinSplit5.pins → F128) (Data p P.witnessWords)}
    {C : Committed p P.witnessWords PallasBaseField Fq2 Stmt Wit}
    {Part : FinalPub p PallasBaseField Fq2 Stmt Hd Geometry.joinSplit5 OC → Type*}
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 542)
    (F : Frame F128 Geometry.joinSplit5 Hd OC)
    (piv : Fin Geometry.joinSplit5.pins → joinSplit5S.PadIdx) (ν' : PMF OC)
    (H : StepFacts P T C M (replay (Why := Why) P header) ν Satisfies)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, header x hc = hd)
    (part : ∀ (_ : Hd) (_ : Fin Geometry.joinSplit5.pins → F128)
      (pub : FinalPub p PallasBaseField Fq2 Stmt Hd Geometry.joinSplit5 OC),
      (Fin Geometry.joinSplit5.laterCount → F128) → Part pub) (c : ℕ) :
    StatisticalHVZK Satisfies
      (publishedLaw M (replay (Why := Why) P header)
        (sampledTapes (kind p) ν (schedule p) (recoverySampler Fq2))
        (joinSplit5Layout p P.witnessWords hblocks) F piv ν'
        (checkOf (joinSplit5Layout p P.witnessWords hblocks) F
          (replay (Why := Why) P header).query) part c)
      (retrySimulator (replay (Why := Why) P header) ν
        (joinSplit5Layout p P.witnessWords hblocks) F piv ν'
        (checkOf (joinSplit5Layout p P.witnessWords hblocks) F
          (replay (Why := Why) P header).query) c)
      (c * (pallasPadCount p * pallasError)) :=
  recovery_compact_sampled_successOnly_checked_hvzk_error_bound _ F piv ν' H hall part c

/-- **Hiding given the check at the key switch, with the sampled Pallas pads.** Under the
assumptions of `keySwitch_successOnly_checked_hvzk_capstone`, with every Pallas pad of the step
list 64 uniform bytes reduced modulo the field size, what the retrying prover publishes is
within `c * (pallasPadCount p * pallasError)` of the law of the same `retrySimulator`. The
bound says nothing about how often an attempt fails, and the XOF that gives the bytes is taken
as uniform. -/
theorem keySwitch_sampled_successOnly_checked_hvzk_error_bound
    {P : Compiled p PallasBaseField Fq2 Stmt Hd (Fin Geometry.keySwitch.pins → F128)}
    {T : Tables p PallasBaseField Fq2 Stmt Hd (Fin Geometry.keySwitch.pins → F128)}
    {M : ProverModel (sorts PallasBaseField Fq2) (kind p) Stmt Wit Hd
      (Fin Geometry.keySwitch.pins → F128) (Data p P.witnessWords)}
    {C : Committed p P.witnessWords PallasBaseField Fq2 Stmt Wit}
    {Part : FinalPub p PallasBaseField Fq2 Stmt Hd Geometry.keySwitch OC → Type*}
    (hwords : dataWords p P.witnessWords ≤ 3712) (F : Frame F128 Geometry.keySwitch Hd OC)
    (piv : Fin Geometry.keySwitch.pins → keySwitchS.PadIdx) (ν' : PMF OC)
    (H : StepFacts P T C M (replay (Why := Why) P header) ν Satisfies)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, header x hc = hd)
    (part : ∀ (_ : Hd) (_ : Fin Geometry.keySwitch.pins → F128)
      (pub : FinalPub p PallasBaseField Fq2 Stmt Hd Geometry.keySwitch OC),
      (Fin Geometry.keySwitch.laterCount → F128) → Part pub) (c : ℕ) :
    StatisticalHVZK Satisfies
      (publishedLaw M (replay (Why := Why) P header)
        (sampledTapes (kind p) ν (schedule p) (recoverySampler Fq2))
        (keySwitchLayout p P.witnessWords hwords) F piv ν'
        (checkOf (keySwitchLayout p P.witnessWords hwords) F
          (replay (Why := Why) P header).query) part c)
      (retrySimulator (replay (Why := Why) P header) ν (keySwitchLayout p P.witnessWords hwords)
        F piv ν'
        (checkOf (keySwitchLayout p P.witnessWords hwords) F
          (replay (Why := Why) P header).query) c)
      (c * (pallasPadCount p * pallasError)) :=
  recovery_compact_sampled_successOnly_checked_hvzk_error_bound _ F piv ν' H hall part c

end Sampled

end Recovery

end PQZcash.Hinoki.ZK
