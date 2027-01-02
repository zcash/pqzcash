module

public import PQZcash.Hinoki.ZK.RecoveryCompact
public import PQZcash.Hinoki.ZK.PlacementSRounds
public import PQZcash.Hinoki.ZK.FiatShamirTreesBridge
public import PQZcash.Hinoki.ZK.RecoverySource
public import PQZcash.Hinoki.ZK.GoodCheckCompact
public import PQZcash.Hinoki.ZK.PrefixRoundsS
public import PQZcash.Hinoki.ZK.RoundsMap
public import PQZcash.Hinoki.ZK.PlacementSColumns
public import PQZcash.Hinoki.ZK.Blake2sTreesBridge

@[expose] public section

/-!
# The Recovery protocol as a game in rounds, for the random-oracle endpoints

This file gives the pieces with which the random-oracle endpoints read the interactive game of the
Recovery protocol as designed.

## The model

* The prover is `tableModel` of a witness side, for the step list `schedule p` and the replay of the
  compiled constants `P` (`RecoverySource.lean`).
* A `Decoder` says how the verifier's coins are read from challenges: the header coins from `nh`
  challenges, a coin of code `c` from `cnt c` challenges, and the coins of group `i` of the opening
  from challenge `i` after the prefix (`rd`). The laws of the verifier's coins are defined as those
  of the decoded challenges (`Decoder.laws`), so the decoding has no cost.
* The game in rounds (`romLayout`) is `Decoder.rounds` followed by the opening of the
  placement S (`CompactS.roundsProver`). `Decoder.rounds` is `Schedule.prefixRounds` with one
  message sent in another form at a profile with the layers of the product trees checked at
  one point: the two evaluations at the point are sent as the weight of the last node times
  their record, the pair that the Rust sends (`Decoder.sendMap`; `PointEvalsRounds.lean` says
  which values these are). At a profile without the flag it sends the messages of
  `prefixRounds`. It stops, in public, when the pin solve fails, when a
  challenge of the opening is rejected by `zeroBad`, or when a rule of the step list stops the run
  (`Chunk.halted`). The check at the end is `Decoder.good`: the pruned public check
  `Prune.goodCheckPruned` and the reject `zeroBad` of a zero fold challenge or batching scalar
  of the opening. It implies the public predicate `Prune.GoodSPruned`
  (`Decoder.goodSPruned_of_good`).

## The check as a parameter

The pruned test is sufficient for hiding and not necessary. Hiding uses one consequence of it:
the pads cover the data at the coins of the opening (`Covers`, `Covers.lean`). `PublicCheck S`
is a test of the coins of the opening and the weights of the query that implies coverage for the
placement `S`, and `Decoder.goodChk` is the check of an attempt with this test in place of the
pruned test. It keeps the reject `zeroBad`, so the lemmas on the stops of the prover in rounds
hold for it as they are.

* `PublicCheck.pruned`: the pruned test. `Decoder.goodChk` is then `Decoder.good`
  (`Decoder.goodChk_pruned`).
* `PublicCheck.exact`: coverage itself, decided classically. No program runs it. It is the
  weakest `PublicCheck` (`PublicCheck.chk_le_exact`), so it rejects least often.

Neither is a global instance: a statement names the check it is about.

In this file and the files that build on it, a declaration with `Chk` or `_chk` in its name is
stated for `Decoder.goodChk` of any `PublicCheck`. The declaration without the suffix is its
case `PublicCheck.pruned`. A few definitions are written out instead and come with an equation
named `…Chk_pruned`: `Decoder.good`, `wideLayout` (`RecoveryRomSqueeze.lean`), and the real games
from `keyPlainRealGame` (`KeyPlainRom.lean`) up to the profiles, which the proofs of `Release.lean`
unfold. The statements of completeness that bound the test are under `Check/`.

## The prover is the designed one

The model is the designed prover. It uses the placement S, the public check `goodCheckPruned`
with a reject of zero coins (`zeroBad`), a pin solve on the pivots `piv`, and a retry loop with a
cap `c`. The Rust at `aebabca8` is the earlier prover, which mixes the pads from a seed
(`pcs/beep/compact_mask.rs:26-93`). It has no public check and no pin solve, rejects only a zero
first fold challenge (`pcs/beep/mod.rs:839-841`), and makes one attempt. The theorems are not
statements about that Rust. The Rust at common `a71b2fe4` uses the fixed placement S, but it too
has no public check, makes one attempt, and among the coins of the opening rejects a zero only at
the four fold challenges of level 0 (`:1446`).

`zeroBad` rejects a zero among every fold challenge and every batching scalar of the opening:
the coins of `LayoutS.H0`, `94` at Recovery (`GoodProb.recovery_h0Count`). A local branch of
the Rust, not published, rejects the same coins; neither revision above does. The development has
no statement about the decision of a verifier.

## Why the interactive error is zero

In the endpoints that use this game the interactive error is zero by the choice of the model. The
coin laws are those of decoded uniform challenges, and the private tape and the pads are exactly
uniform. Error terms for sampling and for the pins are absent from the model. They are not proved to
be zero.

## What is not covered

* The Rust returns an error when a rule of the step list stops the run (`proof/prover.rs:68-76`).
  The prover here stops the attempt in public and retries. A stop of trace packing at its first rule
  is reported after the second coin of the step.
* A prover that is stuck (`Stop.stuck`) does not stop in public. For a pair of the relation this has
  probability zero.
* The flag `Chunk.halted` is computed by the prover from the public log. It is not shown to be a
  function of the transcript in rounds.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS
open scoped ENNReal

deriving instance DecidableEq for Label

/-- A public check for the placement `S`: a test `chk` of the coins of an opening and the weights
of the query, for every data layout, that implies coverage (`covers`). The test reads public
values only. It need not be computable. -/
class PublicCheck {G : Geometry} (S : Placement G) where
  /-- The test, at a data layout, the coins of the opening and the weights of the query. -/
  chk : ∀ {ι : Type} [Fintype ι] [DecidableEq ι], LayoutS.DataLayout S ι → Coins F128 G →
    Module.Dual F128 (ι → F128) → Bool
  /-- When the test passes, the pads cover the data against the pins and the later
  disclosures. -/
  covers : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (D : LayoutS.DataLayout S ι)
    (κ : Coins F128 G) (ℓ : Module.Dual F128 (ι → F128)), chk D κ ℓ = true →
      Covers ℓ D.E (P S) ((J κ).prod (Lmap κ (D.extend ℓ)))

/-- The pruned test `Prune.goodCheckPruned` as a public check. It implies coverage by
`Prune.coversSPruned`. -/
@[instance_reducible]
def PublicCheck.pruned {G : Geometry} (S : Placement G) : PublicCheck S where
  chk D κ ℓ := Prune.goodCheckPruned S κ (D.extend ℓ)
  covers D κ ℓ h := Prune.coversSPruned D κ ℓ (Prune.goodSPruned_of_goodCheckPruned S κ _ h)

open Classical in
/-- Exact coverage as a public check: the test passes exactly when the pads cover the data at
these coins and weights. It is decided classically and is for reference games only. -/
@[instance_reducible]
noncomputable def PublicCheck.exact {G : Geometry} (S : Placement G) : PublicCheck S where
  chk D κ ℓ := decide (Covers ℓ D.E (P S) ((J κ).prod (Lmap κ (D.extend ℓ))))
  covers _ _ _ h := of_decide_eq_true h

/-- The exact check passes exactly when the pads cover the data. -/
theorem PublicCheck.exact_chk_iff {G : Geometry} (S : Placement G) {ι : Type} [Fintype ι]
    [DecidableEq ι] (D : LayoutS.DataLayout S ι) (κ : Coins F128 G)
    (ℓ : Module.Dual F128 (ι → F128)) :
    (PublicCheck.exact S).chk D κ ℓ = true ↔
      Covers ℓ D.E (P S) ((J κ).prod (Lmap κ (D.extend ℓ))) := by
  classical exact decide_eq_true_iff

/-- **The exact check is the weakest public check.** Whenever the test of a `PublicCheck`
passes, the exact check passes. In particular it passes whenever the pruned test does. -/
theorem PublicCheck.chk_le_exact {G : Geometry} {S : Placement G} (K : PublicCheck S) {ι : Type}
    [Fintype ι] [DecidableEq ι] (D : LayoutS.DataLayout S ι) (κ : Coins F128 G)
    (ℓ : Module.Dual F128 (ι → F128)) (h : K.chk D κ ℓ = true) :
    (PublicCheck.exact S).chk D κ ℓ = true :=
  (PublicCheck.exact_chk_iff S D κ ℓ).mpr (K.covers D κ ℓ h)

section Rom

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd : Type} {p : Profile} {G : Geometry} {S : Placement G}
  {C : Type} [Fintype C] [Inhabited C]

/-- How the verifier's coins are read from challenges of type `C`. All of it is public. -/
structure Decoder (p : Profile) (Fp Fq2 : Type) [Field Fp] [DecidableEq Fp] [Field Fq2]
    [DecidableEq Fq2] (Stmt HC Hd : Type) (header : Stmt → HC → Hd) (G : Geometry)
    (C : Type) where
  /-- The number of challenges of the header coins. -/
  nh : ℕ
  /-- The header coins, from their challenges. -/
  decH : (Fin nh → C) → HC
  /-- The header coins, from the header. -/
  recH : Stmt → Hd → HC
  recH_header : ∀ x hc, recH x (header x hc) = hc
  /-- The number of challenges of a coin of each code. -/
  cnt : CoinCode → ℕ
  /-- A coin of each code, from its challenges. -/
  dec : (c : CoinCode) → (Fin (cnt c) → C) → (sorts Fp Fq2).Coin c
  /-- A default for the coins of each step. It is not read on a completed run. -/
  dflt : (l : Label) → (kind p l).VCoin (sorts Fp Fq2)
  /-- The directions of the binding points, from the header. -/
  pinDir : Hd → Fin G.pins → Fin G.lanes₀ → F128
  /-- The binding points on the message of level 1, from the header. -/
  pinMid : Hd → Fin G.pins → Level.Point F128 (Final F128 G) G.lanes₁
  /-- The coins of a group of the opening, from its challenge. -/
  rd : Hd → C → Coins F128 G

variable {header : Stmt → HC → Hd} (E : Decoder p Fp Fq2 Stmt HC Hd header G C)

/-- The laws of the verifier's coins: those of the decoded challenges. -/
noncomputable def Decoder.laws : Laws (sorts Fp Fq2) HC := blockLaws E.cnt E.dec E.decH

/-- The number of challenges of the step list. -/
def Decoder.np : ℕ := nRounds (kind p) E.cnt (schedule p)

/-- The frame of the opening: one challenge for each group. -/
def Decoder.frame : Frame F128 G Hd (Fin G.groups → C) := groupFrame E.pinDir E.pinMid E.rd

variable {Why : Type} {P : Compiled p Fp Fq2 Stmt Hd (Fin G.pins → F128)}
  (D : LayoutS.DataLayout S (DataIdx p P.witnessWords))

/-- The public check at the end of an attempt: the pruned check `Prune.goodCheckPruned` of the
placement S at the coins of the opening (`CompactS.checkOf`), and no challenge of the opening
rejected by `zeroBad`, so that no fold challenge and no batching scalar of the opening is zero
(`Decoder.good_eq_checkOf`, `GoodProbRom.lean`). -/
def Decoder.good :
    Hd → (Fin G.pins → F128) → FinalPub p Fp Fq2 Stmt Hd G (Fin G.groups → C) → Bool :=
  goodWith (zeroBad E.rd) (checkOf D E.frame (replay (Why := Why) P header).query)

variable [chk : PublicCheck S] in
/-- The check at the end of an attempt, for a `PublicCheck`: its test at the coins that the frame
reads and the weights of the query, and no challenge of the opening rejected by `zeroBad`. It is
`Decoder.good` with the test in place of the pruned check. -/
def Decoder.goodChk :
    Hd → (Fin G.pins → F128) → FinalPub p Fp Fq2 Stmt Hd G (Fin G.groups → C) → Bool :=
  goodWith (zeroBad E.rd) fun hd _ v =>
    PublicCheck.chk D (E.frame.coins hd v.2.2) ((replay (Why := Why) P header).query v.2.1)

variable [chk : PublicCheck S] in
variable {D} in
omit [Fintype Fp] [Fintype Fq2] [Fintype C] in
/-- A view that passes `Decoder.goodChk` has coins at which the pads cover the data. Hiding uses
the check through this lemma only. -/
theorem Decoder.covers_of_goodChk {hd : Hd} {h : Fin G.pins → F128}
    {pub : Pub (sorts Fp Fq2) (kind p) Stmt Hd (Fin G.pins → F128)} {oc : Fin G.groups → C}
    (hg : E.goodChk (Why := Why) D hd h (hd, pub, oc) = true) :
    Covers ((replay (Why := Why) P header).query pub) D.E (LayoutS.P S)
      ((J (E.frame.coins hd oc)).prod
        (Lmap (E.frame.coins hd oc) (D.extend ((replay (Why := Why) P header).query pub)))) :=
  PublicCheck.covers D _ _ ((Bool.and_eq_true _ _).mp hg).1

omit [Fintype Fp] [Fintype Fq2] [Fintype C] in
/-- At the pruned test, `Decoder.goodChk` is the check `Decoder.good` of the designed prover. -/
theorem Decoder.goodChk_pruned :
    letI := PublicCheck.pruned S
    E.goodChk (Why := Why) D = E.good (Why := Why) D :=
  rfl

variable (M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin G.pins → F128)
  (Data p P.witnessWords))

omit [Fintype Fp] [Fintype Fq2] [Fintype C] in
/-- The point of the product trees on a verifier's tape: the coin of the step `gkrPoint`. -/
def Decoder.pointAt (tv : VerifierTape (sorts Fp Fq2) (kind p) (schedule p)) : F128 :=
  (tapeAt (kind := kind p) Label.gkrPoint (E.dflt .gkrPoint) (schedule p) tv : Fin 1 → F128) 0

omit [Fintype Fp] [Fintype Fq2] [Fintype C] in
/-- The round before whose challenge the two evaluations at the point are sent: the number of
challenges up to the last of the step `gkrPoint`. -/
def Decoder.evalsRound : ℕ := roundsTo (kind p) E.cnt Label.gkrPoint (schedule p)

/-- The first two values of a chunk times `c`, when they are elements of `F128`; any other
chunk is unchanged. The flag of the chunk is kept. -/
def scaleTwo (c : F128) (m : Chunk (sorts Fp Fq2)) : Chunk (sorts Fp Fq2) :=
  match m.vals with
  | .el .f128 a :: .el .f128 b :: r => ⟨.el .f128 (c * a) :: .el .f128 (c * b) :: r, m.halted⟩
  | _ => m

omit [Fintype Fp] [Fintype Fq2] in
/-- `scaleTwo` keeps the flag. -/
theorem scaleTwo_halted (c : F128) (m : Chunk (sorts Fp Fq2)) :
    (scaleTwo c m).halted = m.halted := by
  unfold scaleTwo
  split <;> rfl

omit [Fintype Fp] [Fintype Fq2] [Fintype C] in
/-- **The message of a round, with the two evaluations at the point as the Rust sends them.**
At a profile with the layers of the product trees checked at one point (`Profile.pointTrees`),
in the round `Decoder.evalsRound`, the first two values of the chunk are multiplied by the
weight of the last node at the point `Decoder.pointAt` of the tape. Every other message, and
every message at a profile without the flag (`Decoder.sendMap_of_not_pointTrees`), is
unchanged.

The record of the step `gkrEvals` is the pair of evaluations divided by that weight
(`Interpolated.normal` plus the pad, `ClaimChain.StepOk`), and the verifier of the model
multiplies by the weight (`Replay.evalsStep`). The Rust sends the pair of evaluations
(`pcs/gkr/transcript_masks.rs`, `finish`), which is the weight times the record
(`Interpolated.weight_mul_normal_add`, past the point rule, where the weight is not zero:
`weight_last_ne_zero_of_pointRule`). That the two values of that round are the record of
`gkrEvals`, and the point that of the log, is `Decoder.shown_evals` (`PointEvalsRounds.lean`),
for a decoder that reads the point from at least one challenge. The map is a public function
of the round and of the verifier's coins, applied to the messages of the prover and to those
of the simulator alike, so no statement asks that the weight is not zero. -/
def Decoder.sendMap (i : ℕ) (tv : VerifierTape (sorts Fp Fq2) (kind p) (schedule p))
    (m : Chunk (sorts Fp Fq2)) : Chunk (sorts Fp Fq2) :=
  if p.pointTrees = true ∧ i = E.evalsRound then
    scaleTwo (Interpolated.weight (Interpolated.low p.treeNodes) (E.pointAt tv)
      (Fin.last (p.rowsLog + 1))) m
  else m

omit [Fintype Fp] [Fintype Fq2] [Fintype C] [Inhabited C] in
/-- **Without the flag every message is unchanged**: `Decoder.sendMap` is the identity at a
profile whose layers are not checked at one point. -/
theorem Decoder.sendMap_of_not_pointTrees (hp : p.pointTrees = false) (i : ℕ)
    (tv : VerifierTape (sorts Fp Fq2) (kind p) (schedule p)) (m : Chunk (sorts Fp Fq2)) :
    E.sendMap i tv m = m := by
  simp only [Decoder.sendMap, hp, Bool.false_eq_true, false_and, ↓reduceIte]

omit [Fintype Fp] [Fintype Fq2] [Fintype C] in
/-- `Decoder.sendMap` reads of the tape only what the challenges before the round decide. -/
theorem Decoder.sendMap_local (cs : Fin E.np → C) (i : ℕ) (hi : i ≤ E.np)
    (m : Chunk (sorts Fp Fq2)) :
    E.sendMap i (decTape E.cnt E.dec (schedule p)
        (List.ofFn fun j : Fin E.np => ((List.ofFn cs).take i).getD j default)) m =
      E.sendMap i (decTape E.cnt E.dec (schedule p) (List.ofFn cs)) m := by
  unfold Decoder.sendMap
  split
  next h =>
    have hp : E.pointAt (decTape E.cnt E.dec (schedule p)
        (List.ofFn fun j : Fin E.np => ((List.ofFn cs).take i).getD j default)) =
        E.pointAt (decTape E.cnt E.dec (schedule p) (List.ofFn cs)) := by
      unfold Decoder.pointAt
      refine congrFun (tapeAt_decTape_congr Label.gkrPoint (E.dflt .gkrPoint) (schedule p)
        fun j hj => ?_) 0
      have hj' : j < i := by rw [h.2]; exact hj
      rw [PQZcash.Hinoki.ZK.getD_ofFn _ default (lt_of_lt_of_le hj' hi),
        getD_take_of_lt _ _ hj']
    rw [hp]
  next => rfl

/-- The step list in rounds, for the laws of the decoded challenges. Its errors are zero.
The messages are those of `Schedule.prefixRounds` under `Decoder.sendMap`: at a profile with
the layers of the product trees checked at one point, the two evaluations at the point are
sent as the Rust sends them, the record of `gkrEvals` times the weight of the last node. At a
profile without the flag the messages are those of `prefixRounds`
(`Decoder.rounds_msg_of_not_pointTrees`, `Decoder.rounds_shown_of_not_pointTrees`); the coins
and their decoding are those of `prefixRounds` at every profile, by definition. -/
noncomputable def Decoder.rounds :
    PrefixRounds (game M (replay (Why := Why) P header) (schedule p))
      (tapes E.laws (schedule p)) E.nh E.np C (Chunk (sorts Fp Fq2)) 0
      (tapeErr (kind p) (fun _ => 0) (schedule p)) :=
  (prefixRounds M (replay (Why := Why) P header) E.laws (schedule p) E.cnt E.dec E.dflt E.decH
    (blockLaws_header_close E.cnt E.dec E.decH) E.recH E.recH_header (fun _ => 0)
    (blockLaws_coin_close E.cnt E.dec E.decH)).mapMsg E.sendMap E.sendMap_local

/-- **Without the flag the messages of the prover in rounds are those of `prefixRounds`**,
the body of `Decoder.rounds` before `Decoder.sendMap`. -/
theorem Decoder.rounds_msg_of_not_pointTrees (hp : p.pointTrees = false) :
    (E.rounds (Why := Why) M).msg =
      (prefixRounds M (replay (Why := Why) P header) E.laws (schedule p) E.cnt E.dec E.dflt
        E.decH (blockLaws_header_close E.cnt E.dec E.decH) E.recH E.recH_header (fun _ => 0)
        (blockLaws_coin_close E.cnt E.dec E.decH)).msg := by
  funext x w hd h s cs
  exact E.sendMap_of_not_pointTrees hp _ _ _

/-- **Without the flag the messages that the final public state shows are those of
`prefixRounds`.** -/
theorem Decoder.rounds_shown_of_not_pointTrees (hp : p.pointTrees = false) :
    (E.rounds (Why := Why) M).shown =
      (prefixRounds M (replay (Why := Why) P header) E.laws (schedule p) E.cnt E.dec E.dflt
        E.decH (blockLaws_header_close E.cnt E.dec E.decH) E.recH E.recH_header (fun _ => 0)
        (blockLaws_coin_close E.cnt E.dec E.decH)).shown := by
  funext x hd h pub i
  exact E.sendMap_of_not_pointTrees hp _ _ _

/-- The messages that `Decoder.rounds` shows of a completed prefix are not flagged. -/
theorem Decoder.rounds_shown_halted (x : Stmt) (hd : Hd) (h : Fin G.pins → F128)
    (pub : Pub (sorts Fp Fq2) (kind p) Stmt Hd (Fin G.pins → F128)) (i : ℕ) :
    ((E.rounds (Why := Why) M).shown x hd h pub i).halted = false := by
  change (E.sendMap i _ (evChunk (kind p) E.cnt pub.events i)).halted = false
  unfold Decoder.sendMap
  split
  · rw [scaleTwo_halted]
    exact evChunk_halted E.cnt pub.events i
  · exact evChunk_halted E.cnt pub.events i

variable (piv : Fin G.pins → S.PadIdx) (Satisfies : Stmt → Wit → Prop)

variable [chk : PublicCheck S] in
/-- `romLayout` with `Decoder.goodChk`, the check of a `PublicCheck`, in place of `Decoder.good`.
`romLayout` is the case `PublicCheck.pruned`. -/
noncomputable def romLayoutChk :
    DecodedLayout
      ((game M (replay (Why := Why) P header) (schedule p)).withCoins (Fin G.groups → C))
      (layout D E.frame piv (blindSq p P.witnessWords) (replay (Why := Why) P header).query)
      ((tapes E.laws (schedule p)).withCoins (uniform (Fin G.groups → C))) Satisfies
      (E.goodChk (Why := Why) D) (E.nh + E.np + G.groups) C
      (RoundMsg (Fin G.pins → F128) (Chunk (sorts Fp Fq2)) F128)
      (Option (StagedView F128 G Hd
        (Schedule.Halt (sorts Fp Fq2) (kind p) Stmt Hd (Fin G.pins → F128) Why)
        (Pub (sorts Fp Fq2) (kind p) Stmt Hd (Fin G.pins → F128)) C))
      (0 + tapeErr (kind p) (fun _ => 0) (schedule p)) :=
  (placementSLayout (game M (replay (Why := Why) P header) (schedule p)) (E.rounds M) D piv
    (blindSq p P.witnessWords) E.frame (E.goodChk (Why := Why) D) (stopOn G (zeroBad E.rd))
    (groupFrame_inRounds E.pinDir E.pinMid E.rd) Satisfies
    (fun hd h pub oc l hl hs => goodWith_eq_false_of_stopOn _ _ hd h pub oc l hl hs)).withHalt
    (fun _ => flagHalt Chunk.halted)
    (fun x w ω cs hg i _ => placementS_flagHalt (E.rounds M) Chunk.halted rfl
      (fun x hd h pub i => Decoder.rounds_shown_halted (Why := Why) E M x hd h pub i)
      (groupFrame_inRounds E.pinDir E.pinMid E.rd) x w ω cs hg i)

/-- The layout of the Recovery proof in rounds: `placementSLayout` for `Decoder.rounds`, with
the stop on a rejected challenge of the opening and the stop on a flagged message of the step
list. -/
noncomputable def romLayout :
    DecodedLayout
      ((game M (replay (Why := Why) P header) (schedule p)).withCoins (Fin G.groups → C))
      (layout D E.frame piv (blindSq p P.witnessWords) (replay (Why := Why) P header).query)
      ((tapes E.laws (schedule p)).withCoins (uniform (Fin G.groups → C))) Satisfies
      (E.good (Why := Why) D) (E.nh + E.np + G.groups) C
      (RoundMsg (Fin G.pins → F128) (Chunk (sorts Fp Fq2)) F128)
      (Option (StagedView F128 G Hd
        (Schedule.Halt (sorts Fp Fq2) (kind p) Stmt Hd (Fin G.pins → F128) Why)
        (Pub (sorts Fp Fq2) (kind p) Stmt Hd (Fin G.pins → F128)) C))
      (0 + tapeErr (kind p) (fun _ => 0) (schedule p)) :=
  romLayoutChk (chk := PublicCheck.pruned S) E D M piv Satisfies

variable {D piv} in
omit [Fintype Fp] [Fintype Fq2] [Fintype C] in
/-- The check of a `Decoder` implies the public predicate with pruned singles,
`Prune.GoodSPruned`, at the coins of the opening. Only the pruned check is used. Of the zero
coins that `zeroBad` rejects, the coverage argument needs those of `H0'` and, through
`Level.Good`, the fold challenges and the weight scalars of level 1. The pruned check tests
them itself. -/
theorem Decoder.goodSPruned_of_good {hd : Hd} {h : Fin G.pins → F128}
    {pub : Pub (sorts Fp Fq2) (kind p) Stmt Hd (Fin G.pins → F128)} {oc : Fin G.groups → C}
    (hg : E.good (Why := Why) D hd h (hd, pub, oc) = true) :
    Prune.GoodSPruned S (E.frame.coins hd oc)
      (D.extend ((replay (Why := Why) P header).query pub)) := by
  have h' := (Bool.and_eq_true _ _).mp hg
  exact Prune.goodSPruned_of_goodCheckPruned S _ _ h'.1

variable [chk : PublicCheck S] in
variable {D piv M Satisfies} in
/-- `romLayout_halt_eq_false` for the check of a `PublicCheck`: the same statement with
`Decoder.goodChk` in place of `Decoder.good`. `romLayout_halt_eq_false` is the case
`PublicCheck.pruned`. -/
theorem romLayout_halt_eq_false_chk (x : Stmt) (w : Wit)
    (ω : ProverTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128)) (cs : List C)
    (hg : (romLayoutChk (Why := Why) E D M piv Satisfies).goodR x
      (((romLayoutChk (Why := Why) E D M piv Satisfies).prover x w).view ω cs) = true)
    (i : ℕ) (hi : i ≤ cs.length) :
    (romLayoutChk (Why := Why) E D M piv Satisfies).halt x
      (((romLayoutChk (Why := Why) E D M piv Satisfies).prover x w).rounds ω [] (cs.take i)) =
        false := by
  have h₁ := placementS_hgood (E.rounds (Why := Why) M) (stopOn G (zeroBad E.rd))
    (fun hd h pub oc l hl hs => goodWith_eq_false_of_stopOn _ _ hd h pub oc l hl hs) x w ω cs hg
    i hi
  have h₂ := placementS_flagHalt (E.rounds (Why := Why) M) Chunk.halted rfl
    (fun x hd h pub i => Decoder.rounds_shown_halted (Why := Why) E M x hd h pub i)
    (groupFrame_inRounds E.pinDir E.pinMid E.rd) x w ω cs hg i
  change (roundsHalt _ _ _ _ _ _ _ _ _ || flagHalt _ _) = false
  rw [Bool.or_eq_false_iff]
  exact ⟨h₁, h₂⟩

variable {D piv M Satisfies} in
/-- A view of the layout that passes belongs to a run that no public stop ended, the stop
after the last round included. -/
theorem romLayout_halt_eq_false (x : Stmt) (w : Wit)
    (ω : ProverTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128)) (cs : List C)
    (hg : (romLayout (Why := Why) E D M piv Satisfies).goodR x
      (((romLayout (Why := Why) E D M piv Satisfies).prover x w).view ω cs) = true)
    (i : ℕ) (hi : i ≤ cs.length) :
    (romLayout (Why := Why) E D M piv Satisfies).halt x
      (((romLayout (Why := Why) E D M piv Satisfies).prover x w).rounds ω [] (cs.take i)) =
        false :=
  romLayout_halt_eq_false_chk (chk := PublicCheck.pruned S) E x w ω cs hg i hi

end Rom

/-! ## The hashed protocol over BLAKE2s -/

section Blake2s

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd : Type} {p : Profile} {G : Geometry} {S : Placement G}
  {header : Stmt → HC → Hd} (E : Decoder p Fp Fq2 Stmt HC Hd header G Block) (Why : Type)
  {P : Compiled p Fp Fq2 Stmt Hd (Fin G.pins → F128)}
  (D : LayoutS.DataLayout S (DataIdx p P.witnessWords)) (piv : Fin G.pins → S.PadIdx)
  (Src : Source p Fp Fq2 Stmt Hd (Fin G.pins → F128))
  (B : Base p P.witnessWords Fp Fq2 Stmt Wit Hd (Fin G.pins → F128))
  {h₁ h₂ : ℕ} (ctx : Context)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
  (ser : RoundMsg (Fin G.pins → F128) (Chunk (sorts Fp Fq2)) F128 → List UInt8)
  {Kc : ColumnCode F128 G Hd (Fin G.groups → Block) (2 ^ h₁) (2 ^ h₂)}
  (Rd : ColumnReader Kc E.frame fun pub => D.extend ((replay (Why := Why) P header).query pub))

/-- The first position of the two trees. A response that is not a view opens it
(`CompactS.openedOf`). -/
def firstLeaf (h₁ h₂ : ℕ) : Fin (2 ^ h₁ + 2 ^ h₂) := ⟨0, by positivity⟩

end Blake2s

end Recovery

end PQZcash.Hinoki.ZK
