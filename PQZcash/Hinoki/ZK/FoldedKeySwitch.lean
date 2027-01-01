module

public import PQZcash.Hinoki.ZK.Check.FoldedCover
public import PQZcash.Hinoki.ZK.FoldedHiding
public import PQZcash.Hinoki.ZK.KeyOpeningHiding

@[expose] public section

/-!
# The key switch with a second tree in the clear: hiding in the interactive model

The fixed placement at the key switch authorization has no block-pad block
(`Release.keySwitchS_blockBlocks`): its lane-pad blocks run up to the last of the 53 final
words, so every one of the `8 * 53` cells of the message of level 1 has its own pad. This file
states the theorems of `FoldedHiding.lean` at that placement, for the Recovery step list and
the layout `keySwitchLayout`, as `KeyOpeningHiding.lean` states the theorems of
`StepListOpening.lean`.

## Results

For every profile and compiled relation with at most `3712` committed words, every frame, every
column code `K` and every satisfying witness:

* `keySwitch_folded_successOnly_hvzk_capstone`: what the retrying prover publishes, with the
  later rows **and the whole folded message** of its first attempt that passes the test of
  level 0, has the law of a simulator without witness.
* `keySwitch_bare_lateChecked_hvzk_capstone`: the whole view of one attempt, which shows the
  later rows and the columns of the second tree at **all** positions when the test passes, has
  the law of the simulator.
* `keySwitch_bare_successOnly_hvzk_capstone`: the same for what the retrying prover publishes.
* `keySwitch_folded_successOnly_checked_hvzk_capstone`,
  `keySwitch_bare_lateChecked_checked_hvzk_capstone`,
  `keySwitch_bare_successOnly_checked_hvzk_capstone`: the same three for the pruned check.

No statement mentions a salt of the second tree.

## Which check an attempt runs

The first three statements are for the check `CompactS.level₀CheckOf`, the test
`LanePads.level₀Check` of the coins of level 0. That is **not** the check of the existing
theorem `keySwitch_successOnly_checked_hvzk_capstone` (`KeyOpeningHiding.lean`), which retries
on `CompactS.checkOf`, the pruned test `Prune.goodCheckPruned`. They describe a prover that
retries on the test of level 0. For uniform field coins that test fails with probability at
most `57 / 2 ^ 128 + 30 * 6784 / 2 ^ 128`, and this bound excepts no pattern of opened positions
(`Release.keySwitch_foldedCoverageRare`, `Release.keySwitch_level₀_checkFailsRare`).

The three statements named `checked` are for `checkOf`, the check of the existing theorem, with
the same layout and the same named assumptions. The pruned test implies the test of level 0, so
they follow from the same coverage. The numeral above is not a bound for the pruned check: the
bound that the library has for it at the key switch has the term `13 / 50` for the positions
(`Prune.keySwitch_goodCheckPruned_fail_pins_struct_prob_le`, as `keySwitch_exact_checkFailsRare`
records).

## What is not claimed

* **No hash and no random-oracle game.** The coins of the opening are drawn from `ν'`, not
  hashed from the transcript, and the view has the columns of the second tree, not hashes of
  them. A hash of a column is a public function of the column only if the hash is a fixed
  function; for a random oracle that the adversary queries, a proof needs a game, and the
  library has none without salts on the second tree. `KeyPlainRom.lean` and the files around it
  salt both trees. The steps that remain are listed in `notes/second-tree-salt.md` §8.1.
* **The first tree is not in the view.** `FoldedLeaf.lean` has the bound on a guess of one
  closed column of the first tree given this view.
* **The other profiles are not covered.** IronwoodJoinSplit 2×2 and 5×5, OrchardRecovery,
  SaplingRecovery, the Orchard key switch and the key switch validity have block-pad blocks, and
  there the folded message is not hidden as a whole.
* The Rust at common `a71b2fe4` salts the second tree (`salted(level) = level > 0`). Nothing
  here is a statement about it. The named assumptions `hwords`, `H` (the facts on single steps
  of the clear prover) and `hall` are those of `keySwitch_successOnly_checked_hvzk_capstone`.
  Its check is the one of the statements named `checked` only.
-/

namespace PQZcash.Hinoki.ZK.Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS

section KeySwitch

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd Why : Type} {OC : Type*} {p : Profile}
  {ν : Laws (sorts Fp Fq2) HC} {Satisfies : Stmt → Wit → Prop} {header : Stmt → HC → Hd}
  {m₁ m₂ : ℕ}

/-- **Hiding at the key switch with the whole folded message in the view.** For every profile
and compiled relation with at most `3712` committed words (`hwords`), and for every satisfying
witness, what the retrying prover publishes has the law of `StepList.foldedRetrySimulator`,
which takes no witness. A published attempt shows the later rows and all `8 * 53` cells of the
message of level 1. The check of an attempt is the test of level 0 (`level₀CheckOf`), not the
pruned check of `keySwitch_successOnly_checked_hvzk_capstone`; for that one see
`keySwitch_folded_successOnly_checked_hvzk_capstone`.

Named assumptions: `hwords`. `H`, the facts on single steps of the clear prover. `hall`, every
header is possible. Interactive model: no hash. The other profiles are not covered. -/
theorem keySwitch_folded_successOnly_hvzk_capstone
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
      StepList.FoldedRows (sorts Fp Fq2) Geometry.keySwitch → Part pub) (c : ℕ) :
    PerfectHVZK Satisfies
      (StepList.foldedPublishedLaw (schedule p) M (replay (Why := Why) P header)
        (tapes ν (schedule p)) (keySwitchLayout p P.witnessWords hwords) F piv
        (blindSq p P.witnessWords) ν' (level₀CheckOf keySwitchS F) part c)
      (StepList.foldedRetrySimulator (schedule p) (replay (Why := Why) P header) ν
        (keySwitchLayout p P.witnessWords hwords) F piv (blindSq p P.witnessWords) ν'
        (lateCheck (level₀CheckOf keySwitchS F)) c) :=
  StepList.lanePads_folded_successOnly_hvzk_capstone (𝔖 := sorts Fp Fq2) (kind := kind p)
    (keySwitchLayout p P.witnessWords hwords) F piv (blindSq p P.witnessWords) ν'
    Release.keySwitchS_blockBlocks H.localFacts.obligations.honest hall
    (fun _ _ _ _ hr => query_blindSq_of_simReachable hr) part c

/-- **One attempt at the key switch with a second tree in the clear.** For every profile and
compiled relation with at most `3712` committed words (`hwords`), every column code `K` and
every satisfying witness, the whole view of one attempt has the law of
`StepList.foldedAttemptSimulator`: the header, the pins, the log of the step list, the coins of
the opening, and, when the test of level 0 passes, the later rows and the columns `K.column₁`
of the second tree at all positions. The check is the test of level 0 (`level₀CheckOf`), not
the pruned check; for that one see `keySwitch_bare_lateChecked_checked_hvzk_capstone`. Named
assumptions: `hwords`, `H`, `hall`. Interactive model: no hash. -/
theorem keySwitch_bare_lateChecked_hvzk_capstone
    {P : Compiled p Fp Fq2 Stmt Hd (Fin Geometry.keySwitch.pins → F128)}
    {T : Tables p Fp Fq2 Stmt Hd (Fin Geometry.keySwitch.pins → F128)}
    {M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin Geometry.keySwitch.pins → F128)
      (Data p P.witnessWords)}
    {C : Committed p P.witnessWords Fp Fq2 Stmt Wit}
    (hwords : dataWords p P.witnessWords ≤ 3712) (F : Frame F128 Geometry.keySwitch Hd OC)
    (piv : Fin Geometry.keySwitch.pins → keySwitchS.PadIdx) (ν' : PMF OC)
    (K : ColumnCode F128 Geometry.keySwitch Hd OC m₁ m₂)
    (H : StepFacts P T C M (replay (Why := Why) P header) ν Satisfies)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, header x hc = hd) :
    PerfectHVZK Satisfies
      (StepList.foldedAttemptLaw (schedule p) M (replay (Why := Why) P header)
        (tapes ν (schedule p)) (keySwitchLayout p P.witnessWords hwords) F piv
        (blindSq p P.witnessWords) ν' (bareCheck K (level₀CheckOf keySwitchS F)))
      (StepList.foldedAttemptSimulator (schedule p) (replay (Why := Why) P header) ν
        (keySwitchLayout p P.witnessWords hwords) F piv (blindSq p P.witnessWords) ν'
        (bareCheck K (level₀CheckOf keySwitchS F))) :=
  StepList.lanePads_bare_lateChecked_hvzk_capstone (𝔖 := sorts Fp Fq2) (kind := kind p)
    (keySwitchLayout p P.witnessWords hwords) F piv (blindSq p P.witnessWords) ν'
    Release.keySwitchS_blockBlocks K H.localFacts.obligations.honest hall
    (fun _ _ _ _ hr => query_blindSq_of_simReachable hr)

/-- **Hiding at the key switch with a second tree in the clear.** For every profile and
compiled relation with at most `3712` committed words (`hwords`), every column code `K` and
every satisfying witness, what the retrying prover publishes has the law of
`StepList.foldedRetrySimulator`, which takes no witness. A published attempt shows the later
rows and the columns `K.column₁` of the second tree at **all** positions, opened or not: the
leaf inputs of a second tree that is hashed without salts. The simulator computes them from the
folded message of a dummy word. The check of an attempt is the test of level 0
(`level₀CheckOf`), whose failure bound excepts no pattern of opened positions: for uniform
field coins it fails with probability at most `57 / 2 ^ 128 + 30 * 6784 / 2 ^ 128`
(`Release.keySwitch_foldedCoverageRare`). It is not the pruned check of
`keySwitch_successOnly_checked_hvzk_capstone`; for that one see
`keySwitch_bare_successOnly_checked_hvzk_capstone`.

Named assumptions: `hwords`. `H`, the facts on single steps of the clear prover. `hall`, every
header is possible. No salt of the second tree occurs. It is the interactive model: it does
not cover the hash layer, a random oracle, the first tree, the probability that an attempt
fails, or a view that contains a failed attempt. The other profiles have block-pad blocks and
are not covered. The Rust at common `a71b2fe4` salts the second tree. -/
theorem keySwitch_bare_successOnly_hvzk_capstone
    {P : Compiled p Fp Fq2 Stmt Hd (Fin Geometry.keySwitch.pins → F128)}
    {T : Tables p Fp Fq2 Stmt Hd (Fin Geometry.keySwitch.pins → F128)}
    {M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin Geometry.keySwitch.pins → F128)
      (Data p P.witnessWords)}
    {C : Committed p P.witnessWords Fp Fq2 Stmt Wit}
    {Part : FinalPub p Fp Fq2 Stmt Hd Geometry.keySwitch OC → Type*}
    (hwords : dataWords p P.witnessWords ≤ 3712) (F : Frame F128 Geometry.keySwitch Hd OC)
    (piv : Fin Geometry.keySwitch.pins → keySwitchS.PadIdx) (ν' : PMF OC)
    (K : ColumnCode F128 Geometry.keySwitch Hd OC m₁ m₂)
    (H : StepFacts P T C M (replay (Why := Why) P header) ν Satisfies)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, header x hc = hd)
    (part : ∀ (_ : Hd) (_ : Fin Geometry.keySwitch.pins → F128)
      (pub : FinalPub p Fp Fq2 Stmt Hd Geometry.keySwitch OC),
      StepList.FoldedRows (sorts Fp Fq2) Geometry.keySwitch → Part pub) (c : ℕ) :
    PerfectHVZK Satisfies
      (StepList.barePublishedLaw (schedule p) M (replay (Why := Why) P header)
        (tapes ν (schedule p)) (keySwitchLayout p P.witnessWords hwords) F piv
        (blindSq p P.witnessWords) ν' K (level₀CheckOf keySwitchS F) part c)
      (StepList.foldedRetrySimulator (schedule p) (replay (Why := Why) P header) ν
        (keySwitchLayout p P.witnessWords hwords) F piv (blindSq p P.witnessWords) ν'
        (bareCheck K (level₀CheckOf keySwitchS F)) c) :=
  StepList.lanePads_bare_successOnly_hvzk_capstone (𝔖 := sorts Fp Fq2) (kind := kind p)
    (keySwitchLayout p P.witnessWords hwords) F piv (blindSq p P.witnessWords) ν'
    Release.keySwitchS_blockBlocks K H.localFacts.obligations.honest hall
    (fun _ _ _ _ hr => query_blindSq_of_simReachable hr) part c

/-! ## The same statements for the pruned check of the existing theorem -/

/-- **Hiding at the key switch with the whole folded message in the view, with the pruned
check.** `keySwitch_folded_successOnly_hvzk_capstone` for the check `checkOf`, the test
`Prune.goodCheckPruned`: the check, the layout and the named assumptions (`hwords`, `H`,
`hall`) of `keySwitch_successOnly_checked_hvzk_capstone`. What the retrying prover of that
theorem publishes, with the whole folded message of the passing attempt added, has the law of
`StepList.foldedRetrySimulator`. Interactive model: no hash. -/
theorem keySwitch_folded_successOnly_checked_hvzk_capstone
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
      StepList.FoldedRows (sorts Fp Fq2) Geometry.keySwitch → Part pub) (c : ℕ) :
    PerfectHVZK Satisfies
      (StepList.foldedPublishedLaw (schedule p) M (replay (Why := Why) P header)
        (tapes ν (schedule p)) (keySwitchLayout p P.witnessWords hwords) F piv
        (blindSq p P.witnessWords) ν'
        (checkOf (keySwitchLayout p P.witnessWords hwords) F
          (replay (Why := Why) P header).query) part c)
      (StepList.foldedRetrySimulator (schedule p) (replay (Why := Why) P header) ν
        (keySwitchLayout p P.witnessWords hwords) F piv (blindSq p P.witnessWords) ν'
        (lateCheck (checkOf (keySwitchLayout p P.witnessWords hwords) F
          (replay (Why := Why) P header).query)) c) :=
  StepList.lanePads_folded_successOnly_checked_hvzk_capstone (𝔖 := sorts Fp Fq2)
    (kind := kind p) (keySwitchLayout p P.witnessWords hwords) F piv (blindSq p P.witnessWords)
    ν' Release.keySwitchS_blockBlocks H.localFacts.obligations.honest hall
    (fun _ _ _ _ hr => query_blindSq_of_simReachable hr) part c

/-- **One attempt at the key switch with a second tree in the clear, with the pruned check.**
`keySwitch_bare_lateChecked_hvzk_capstone` for the check `checkOf`, the check of
`keySwitch_successOnly_checked_hvzk_capstone`. The whole view of one attempt has the law of
`StepList.foldedAttemptSimulator`; when the pruned test passes it shows the later rows and the
columns `K.column₁` of the second tree at all positions. Named assumptions: `hwords`, `H`,
`hall`. Interactive model: no hash. -/
theorem keySwitch_bare_lateChecked_checked_hvzk_capstone
    {P : Compiled p Fp Fq2 Stmt Hd (Fin Geometry.keySwitch.pins → F128)}
    {T : Tables p Fp Fq2 Stmt Hd (Fin Geometry.keySwitch.pins → F128)}
    {M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin Geometry.keySwitch.pins → F128)
      (Data p P.witnessWords)}
    {C : Committed p P.witnessWords Fp Fq2 Stmt Wit}
    (hwords : dataWords p P.witnessWords ≤ 3712) (F : Frame F128 Geometry.keySwitch Hd OC)
    (piv : Fin Geometry.keySwitch.pins → keySwitchS.PadIdx) (ν' : PMF OC)
    (K : ColumnCode F128 Geometry.keySwitch Hd OC m₁ m₂)
    (H : StepFacts P T C M (replay (Why := Why) P header) ν Satisfies)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, header x hc = hd) :
    PerfectHVZK Satisfies
      (StepList.foldedAttemptLaw (schedule p) M (replay (Why := Why) P header)
        (tapes ν (schedule p)) (keySwitchLayout p P.witnessWords hwords) F piv
        (blindSq p P.witnessWords) ν'
        (bareCheck K (checkOf (keySwitchLayout p P.witnessWords hwords) F
          (replay (Why := Why) P header).query)))
      (StepList.foldedAttemptSimulator (schedule p) (replay (Why := Why) P header) ν
        (keySwitchLayout p P.witnessWords hwords) F piv (blindSq p P.witnessWords) ν'
        (bareCheck K (checkOf (keySwitchLayout p P.witnessWords hwords) F
          (replay (Why := Why) P header).query))) :=
  StepList.lanePads_bare_lateChecked_checked_hvzk_capstone (𝔖 := sorts Fp Fq2) (kind := kind p)
    (keySwitchLayout p P.witnessWords hwords) F piv (blindSq p P.witnessWords) ν'
    Release.keySwitchS_blockBlocks K H.localFacts.obligations.honest hall
    (fun _ _ _ _ hr => query_blindSq_of_simReachable hr)

/-- **Hiding at the key switch with a second tree in the clear, with the pruned check.**
`keySwitch_bare_successOnly_hvzk_capstone` for the check `checkOf`: the check, the layout and
the named assumptions (`hwords`, `H`, `hall`) of `keySwitch_successOnly_checked_hvzk_capstone`.
For every column code `K` and every satisfying witness, what the retrying prover of that
theorem publishes, with the columns `K.column₁` of the second tree at **all** positions of the
passing attempt added, has the law of `StepList.foldedRetrySimulator`, which takes no witness.

No salt of the second tree occurs. It is the interactive model: it does not cover the hash
layer, a random oracle, the first tree, the probability that an attempt fails, or a view that
contains a failed attempt. The other profiles are not covered. The Rust at common `a71b2fe4`
salts the second tree. -/
theorem keySwitch_bare_successOnly_checked_hvzk_capstone
    {P : Compiled p Fp Fq2 Stmt Hd (Fin Geometry.keySwitch.pins → F128)}
    {T : Tables p Fp Fq2 Stmt Hd (Fin Geometry.keySwitch.pins → F128)}
    {M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin Geometry.keySwitch.pins → F128)
      (Data p P.witnessWords)}
    {C : Committed p P.witnessWords Fp Fq2 Stmt Wit}
    {Part : FinalPub p Fp Fq2 Stmt Hd Geometry.keySwitch OC → Type*}
    (hwords : dataWords p P.witnessWords ≤ 3712) (F : Frame F128 Geometry.keySwitch Hd OC)
    (piv : Fin Geometry.keySwitch.pins → keySwitchS.PadIdx) (ν' : PMF OC)
    (K : ColumnCode F128 Geometry.keySwitch Hd OC m₁ m₂)
    (H : StepFacts P T C M (replay (Why := Why) P header) ν Satisfies)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, header x hc = hd)
    (part : ∀ (_ : Hd) (_ : Fin Geometry.keySwitch.pins → F128)
      (pub : FinalPub p Fp Fq2 Stmt Hd Geometry.keySwitch OC),
      StepList.FoldedRows (sorts Fp Fq2) Geometry.keySwitch → Part pub) (c : ℕ) :
    PerfectHVZK Satisfies
      (StepList.barePublishedLaw (schedule p) M (replay (Why := Why) P header)
        (tapes ν (schedule p)) (keySwitchLayout p P.witnessWords hwords) F piv
        (blindSq p P.witnessWords) ν' K
        (checkOf (keySwitchLayout p P.witnessWords hwords) F
          (replay (Why := Why) P header).query) part c)
      (StepList.foldedRetrySimulator (schedule p) (replay (Why := Why) P header) ν
        (keySwitchLayout p P.witnessWords hwords) F piv (blindSq p P.witnessWords) ν'
        (bareCheck K (checkOf (keySwitchLayout p P.witnessWords hwords) F
          (replay (Why := Why) P header).query)) c) :=
  StepList.lanePads_bare_successOnly_checked_hvzk_capstone (𝔖 := sorts Fp Fq2) (kind := kind p)
    (keySwitchLayout p P.witnessWords hwords) F piv (blindSq p P.witnessWords) ν'
    Release.keySwitchS_blockBlocks K H.localFacts.obligations.honest hall
    (fun _ _ _ _ hr => query_blindSq_of_simReachable hr) part c

end KeySwitch

end PQZcash.Hinoki.ZK.Recovery
