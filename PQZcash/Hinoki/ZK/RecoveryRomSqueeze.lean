module

public import PQZcash.Hinoki.ZK.RecoveryRomOpen
public import PQZcash.Hinoki.ZK.PositionsLoopSqueeze

@[expose] public section

/-!
# A hashed prover of the Recovery proof with one hash call for each squeeze

The Rust draws every field coin of a group of the opening with its own hash call
(`transcript/mod.rs:75-83`) and draws the positions of a level by a loop
(`pcs/beep/mod.rs:687-693`). This file has a hashed prover with that round structure, its
interactive statement and the simulator of one attempt.

## The model

* The challenge of a round of the layout `romLayout` is a wide challenge of `k` blocks: the
  decoder `E : Decoder … (Fin k → Block)` reads the coins of a group from the blocks of its
  wide challenge. The layout, its simulator `simAttempt` and its interactive statement are
  those of `RecoveryRom.lean`, which are for any type of challenge.
* `ws₁`, `ws₂`, `ws₃` are the numbers of squeezes of the rounds of the three stages. A round of
  the step list squeezes as many blocks as the decoder of its coin reads. A group of field
  coins squeezes one block for each coin. The group of the positions of a level is the last
  round of its stage, and its width is the cap of the loop.
* The hashed prover is `loopProver₃` of the game of the squeezes (`PositionsLoopSqueeze.lean`):
  one hash call for each squeeze, with an empty message between the squeezes of one round. The
  chains of the second and third stage stop when `d₂` and `d₃` hold of their blocks: the rule
  of the loop of the positions.

## Result

`recovery_wide_rounds_successOnly_hvzk_error_bound`: the interactive statement for the game in
rounds with wide challenges. The error is `0`, for the laws of the coins that the decoder gives on
uniform blocks. `sqSimView₃` is the simulator of one attempt.

The decoder `E`, the code `Kc`, the widths and the rules `d₂`, `d₃` are parameters. The decoder
that reads the coins as the Rust does is not built here: it is `RustDecoder.rustDecoder`
(`RustDecoder.lean`), and `RecoveryAtInstance.lean` has an instance in which the hypotheses
hold together for wide challenges. `PositionsLoopLaw.lean` has the rule of the loop
(`stageStop`) and the law of its positions.

## What is still not the transcript of the Rust

* The state of the hashed prover has uniform blocks that it does not squeeze: the unread
  blocks of every wide challenge and of the two loops. That the prover does not read them is a
  property of the decoder `E` and of the code `Kc`. It is assumed for the positions of the
  first opening only (`SqueezePos`), and not proved for the messages.
* A loop has a cap, the width of its round. The Rust has none.
* A message of the game of the squeezes carries a flag, which says that the prover stops.
  `optSer` does not encode it, so the hashed transcript does not hold it.
* An empty message is absorbed between two squeezes of one round, and a squeeze gives 64
  bytes. The Rust absorbs nothing there and squeezes 16 bytes for a field element.
* The rejection loops of the step list (`Fq2::sample`, the fingerprint primes) are rounds of a
  fixed number of squeezes.
* The items of `RecoveryRomOpen.lean` that do not concern the rounds: one context, salts that
  are uniform, no proof of work, the last opening not absorbed.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks
open scoped ENNReal

/-! ## The layout with wide challenges -/

section Wide

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd : Type} {p : Profile} {G : Geometry} {S : Placement G}
  {header : Stmt → HC → Hd} {k : ℕ}
  (E : Decoder p Fp Fq2 Stmt HC Hd header G (Fin k → Block)) (Why : Type)
  {P : Compiled p Fp Fq2 Stmt Hd (Fin G.pins → F128)}
  (D : LayoutS.DataLayout S (DataIdx p P.witnessWords)) (piv : Fin G.pins → S.PadIdx)
  (Src : Source p Fp Fq2 Stmt Hd (Fin G.pins → F128))
  (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
  (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin G.pins → F128)
    (Data p P.witnessWords))
  (Sat : Stmt → Wit → Prop) {h₁ h₂ : ℕ}

variable [chk : PublicCheck S] in
/-- `wideLayout` with `Decoder.goodChk`, the check of a `PublicCheck`, in place of `Decoder.good`.
`wideLayout` is the case `PublicCheck.pruned` (`wideLayoutChk_pruned`). -/
noncomputable abbrev wideLayoutChk :=
  romLayoutChk (Why := Why) E D (tableModel P Cm Src M₀) piv Sat

/-- The layout in rounds of a table model whose challenge is a wide challenge of `k` blocks. -/
noncomputable abbrev wideLayout :=
  romLayout (Why := Why) E D (tableModel P Cm Src M₀) piv Sat

/-- At the pruned check, `wideLayoutChk` is `wideLayout`. -/
theorem wideLayoutChk_pruned :
    wideLayoutChk (chk := PublicCheck.pruned S) E Why D piv Src Cm M₀ Sat =
      wideLayout E Why D piv Src Cm M₀ Sat :=
  rfl

variable [chk : PublicCheck S] in
/-- `recovery_wide_rounds_successOnly_hvzk_error_bound` for the check of a `PublicCheck`: the same
statement with `Decoder.goodChk` in place of `Decoder.good`. This is the one proof of the hiding
chain that uses what the check tests: the coverage that the hiding step needs comes from
`Decoder.covers_of_goodChk`. `recovery_wide_rounds_successOnly_hvzk_error_bound` is the case
`PublicCheck.pruned`. -/
theorem recovery_wide_rounds_successOnly_hvzk_chk_error_bound
    (TF : TableFacts P Cm Src M₀ (replay (Why := Why) P header) E.laws Sat)
    (hall : ∀ x hd, ∃ f : Fin E.nh → Fin k → Block, header x (E.decH f) = hd) {x : Stmt}
    {w : Wit} (hw : Sat x w) :
    EventClose
      ((((wideLayoutChk E Why D piv Src Cm M₀ Sat).prover x w).interleaved
          ((wideLayoutChk E Why D piv Src Cm M₀ Sat).halt x) (E.nh + E.np + G.groups)
          (prodLaw (tapes E.laws (schedule p)).prover (uniform (S.PadIdx → F128)))).map
        (Rounds.passed fun v => v.2.isSome))
      ((wideLayoutChk E Why D piv Src Cm M₀ Sat).simLaw x) 0 := by
  have hall' : ∀ x hd, ∃ hc ∈ E.laws.header.support, header x hc = hd := fun x hd => by
    obtain ⟨f, hf⟩ := hall x hd
    exact ⟨E.decH f, (PMF.mem_support_map_iff _ _ _).mpr ⟨f, mem_support_uniform f, rfl⟩, hf⟩
  have h := staged_decoded_successOnly_hvzk_error_bound
    ((simulated_of_stepFacts TF.stepFacts hall').withCoins _)
    (layout_sound D E.frame piv (blindSq p P.witnessWords) _)
    (layout_unit D E.frame piv (blindSq p P.witnessWords)
      fun _ _ _ _ hr => query_blindSq_of_simReachable hr)
    (layout_covers D E.frame piv (blindSq p P.witnessWords) fun x hd h pub oc hr _ _ hg =>
      E.covers_of_goodChk hg)
    (wideLayoutChk E Why D piv Src Cm M₀ Sat) hw
  exact h.mono (by rw [tapeErr_zero, add_zero])

/-- **Hiding given the public check, for the game in rounds with wide challenges.** Conditional on
`TF : TableFacts` for the laws of the decoded challenges, and on `hall`: every header is the header
of some challenges. -/
theorem recovery_wide_rounds_successOnly_hvzk_error_bound
    (TF : TableFacts P Cm Src M₀ (replay (Why := Why) P header) E.laws Sat)
    (hall : ∀ x hd, ∃ f : Fin E.nh → Fin k → Block, header x (E.decH f) = hd) {x : Stmt}
    {w : Wit} (hw : Sat x w) :
    EventClose
      ((((wideLayout E Why D piv Src Cm M₀ Sat).prover x w).interleaved
          ((wideLayout E Why D piv Src Cm M₀ Sat).halt x) (E.nh + E.np + G.groups)
          (prodLaw (tapes E.laws (schedule p)).prover (uniform (S.PadIdx → F128)))).map
        (Rounds.passed fun v => v.2.isSome))
      ((wideLayout E Why D piv Src Cm M₀ Sat).simLaw x) 0 :=
  recovery_wide_rounds_successOnly_hvzk_chk_error_bound (chk := PublicCheck.pruned S) E Why D piv
    Src Cm M₀ Sat TF hall hw

variable (Kc : ColumnCode F128 G Hd (Fin G.groups → Fin k → Block) (2 ^ h₁) (2 ^ h₂))

/-- The columns of the first tree: the encoded table of level 0. -/
def wideRows₁ (x : Stmt) (w : Wit) :
    ProverTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128) → Fin (2 ^ h₁) →
      List F128 :=
  rows₁ (game (tableModel P Cm Src M₀) (replay (Why := Why) P header) (schedule p)) D Kc x w

/-- The columns of the second tree: the encoded table of level 1, after the wide challenges
`b₁`. -/
noncomputable def wideRows₂ (x : Stmt) (w : Wit) :
    ProverTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128) →
      List (Fin k → Block) → Fin (2 ^ h₂) → List F128 :=
  rows₂ (game (tableModel P Cm Src M₀) (replay (Why := Why) P header) (schedule p))
    (E.rounds (Why := Why) (tableModel P Cm Src M₀)) D E.frame Kc x w

/-- The positions of the first opening, from the statement and the wide challenges of the
first two stages: the positions of level 0 of the code. -/
def wideOpened₁ (x : Stmt) (cs : List (Fin k → Block)) : Finset (Fin (2 ^ h₁ + 2 ^ h₂)) :=
  Kc.opened₀ (header x (E.decH fun i : Fin E.nh => cs.getD i default))
    (groupsOf G (E.nh + E.np) cs)

variable {Kc}
  (Rd : ColumnReader Kc E.frame fun pub => D.extend ((replay (Why := Why) P header).query pub))

variable [chk : PublicCheck S] in
/-- `wideLayout_open_rows` for the check of a `PublicCheck`: the same statement with
`Decoder.goodChk` in place of `Decoder.good`. `wideLayout_open_rows` is the case
`PublicCheck.pruned`. -/
theorem wideLayout_open_rows_chk (hpos : Kc.EarlyPos) (x : Stmt) (w : Wit)
    (ω : ProverTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128))
    (b₁ b₂ b₃ : List (Fin k → Block)) (hb₁ : b₁.length = E.nh + E.np + (G.lanes₀ + 1))
    (hb₂ : b₂.length = 2)
    (hz : (((wideLayoutChk E Why D piv Src Cm M₀ Sat).prover x w).last ω
      (b₁ ++ b₂ ++ b₃)).isSome = true)
    (j : Fin (2 ^ h₁ + 2 ^ h₂))
    (hj : j ∈ wideOpened₁ E Kc x (b₁ ++ b₂) ∨
      j ∈ lastOpenedOf Kc (firstLeaf h₁ h₂)
        (((wideLayoutChk E Why D piv Src Cm M₀ Sat).prover x w).last ω (b₁ ++ b₂ ++ b₃))) :
    columnOfView Rd (((wideLayoutChk E Why D piv Src Cm M₀ Sat).prover x w).last ω
        (b₁ ++ b₂ ++ b₃)) j =
      Fin.append (wideRows₁ (header := header) Why D Src Cm M₀ Kc x w ω)
        (wideRows₂ E Why D Src Cm M₀ Kc x w ω b₁) j := by
  have hmem : j ∈ openedOf Kc (firstLeaf h₁ h₂)
      (decide (b₁.length = E.nh + E.np + (G.lanes₀ + 1)))
      (((wideLayoutChk E Why D piv Src Cm M₀ Sat).prover x w).last ω (b₁ ++ (b₂ ++ b₃))) := by
    rw [← List.append_assoc, hb₁, decide_eq_true rfl]
    rcases hj with hj | hj
    · exact placementS_opened₀_subset (C := Fin k → Block)
        (Γ := game (tableModel P Cm Src M₀) (replay (Why := Why) P header) (schedule p))
        (Pr := E.rounds (Why := Why) (tableModel P Cm Src M₀)) (D := D) (piv := piv)
        (u := blindSq p P.witnessWords) (F := E.frame) (good := E.goodChk (Why := Why) D) Kc hpos
        (firstLeaf h₁ h₂) true x w ω b₁ b₂ b₃
        (by rw [List.length_append, hb₁, hb₂]; omega) hz hj
    · exact lastOpenedOf_subset Kc _ _ hj
  have h := placementS_rows (C := Fin k → Block)
    (Γ := game (tableModel P Cm Src M₀) (replay (Why := Why) P header) (schedule p))
    (Pr := E.rounds (Why := Why) (tableModel P Cm Src M₀)) (D := D) (piv := piv)
    (u := blindSq p P.witnessWords) (F := E.frame) (good := E.goodChk (Why := Why) D) Kc
    (groupFrame_inRounds E.pinDir E.pinMid E.rd) Rd (firstLeaf h₁ h₂) x w ω b₁ (b₂ ++ b₃) j hmem
  rwa [← List.append_assoc] at h

/-- **On a run that passes, the reader finds the committed columns at the positions of both
openings**, for wide challenges. -/
theorem wideLayout_open_rows (hpos : Kc.EarlyPos) (x : Stmt) (w : Wit)
    (ω : ProverTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128))
    (b₁ b₂ b₃ : List (Fin k → Block)) (hb₁ : b₁.length = E.nh + E.np + (G.lanes₀ + 1))
    (hb₂ : b₂.length = 2)
    (hz : (((wideLayout E Why D piv Src Cm M₀ Sat).prover x w).last ω
      (b₁ ++ b₂ ++ b₃)).isSome = true)
    (j : Fin (2 ^ h₁ + 2 ^ h₂))
    (hj : j ∈ wideOpened₁ E Kc x (b₁ ++ b₂) ∨
      j ∈ lastOpenedOf Kc (firstLeaf h₁ h₂)
        (((wideLayout E Why D piv Src Cm M₀ Sat).prover x w).last ω (b₁ ++ b₂ ++ b₃))) :
    columnOfView Rd (((wideLayout E Why D piv Src Cm M₀ Sat).prover x w).last ω
        (b₁ ++ b₂ ++ b₃)) j =
      Fin.append (wideRows₁ (header := header) Why D Src Cm M₀ Kc x w ω)
        (wideRows₂ E Why D Src Cm M₀ Kc x w ω b₁) j :=
  wideLayout_open_rows_chk (chk := PublicCheck.pruned S) E Why D piv Src Cm M₀ Sat Rd hpos x w ω b₁
    b₂ b₃ hb₁ hb₂ hz j hj

end Wide

/-! ## The hashed prover with one round for each squeeze -/

/-- The encoding of a message of the game of the squeezes: the encoding of the message of the
round, and nothing between two squeezes. The flag is not encoded. -/
def optSer {M : Type} (ser : M → List UInt8) (m : Option M × Bool) : List UInt8 :=
  m.1.elim [] ser

/-- An encoded message of the game of the squeezes is shorter than `2 ^ 64` bytes when every
encoded message of the round is: a squeeze encodes to nothing. The length hypothesis of the
hash chains in `RecoveryRomFullWork.lean`. -/
theorem length_optSer_lt {M : Type} {ser : M → List UInt8} (h : ∀ m, (ser m).length < 2 ^ 64)
    (m : Option M × Bool) : (optSer ser m).length < 2 ^ 64 := by
  obtain ⟨_ | m, f⟩ := m
  · exact Nat.pos_of_ne_zero (by positivity)
  · exact h m

section Squeeze

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd : Type} {p : Profile} {G : Geometry} {S : Placement G}
  {header : Stmt → HC → Hd} {k : ℕ}
  (E : Decoder p Fp Fq2 Stmt HC Hd header G (Fin k → Block)) (Why : Type)
  {P : Compiled p Fp Fq2 Stmt Hd (Fin G.pins → F128)}
  (D : LayoutS.DataLayout S (DataIdx p P.witnessWords)) (piv : Fin G.pins → S.PadIdx)
  (Src : Source p Fp Fq2 Stmt Hd (Fin G.pins → F128))
  (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
  (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin G.pins → F128)
    (Data p P.witnessWords))
  (Sat : Stmt → Wit → Prop) {h₁ h₂ : ℕ} (ctx : Context)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
  (ser serO : RoundMsg (Fin G.pins → F128) (Chunk (sorts Fp Fq2)) F128 → List UInt8)
  (Kc : ColumnCode F128 G Hd (Fin G.groups → Fin k → Block) (2 ^ h₁) (2 ^ h₂))
  (ws₁ ws₂ ws₃ : List ℕ)

/-- The positions of level 0 are read from the squeezed blocks: the positions of the first
opening do not change when the blocks that the rounds of the first two stages do not squeeze
are changed. -/
def SqueezePos : Prop :=
  ∀ (x : Stmt) (sh sh' : List (Fin k → Block)) (bs : List Block),
    sh.length = (ws₁ ++ ws₂).length → sh'.length = (ws₁ ++ ws₂).length →
    (ws₁ ++ ws₂).sum = bs.length →
    wideOpened₁ E Kc x (Rounds.regroup (ws₁ ++ ws₂) sh bs) =
      wideOpened₁ E Kc x (Rounds.regroup (ws₁ ++ ws₂) sh' bs)

/-- The positions of the first opening, read in public from the rounds of the squeezes of the
first two stages: the positions of level 0 at the wide challenges whose squeezed blocks are
those of the rounds and whose other blocks are a default. -/
def sqOpened₁ (x : Stmt)
    (t₁ t₂ : List ((Option (RoundMsg (Fin G.pins → F128) (Chunk (sorts Fp Fq2)) F128) × Bool) ×
      Block)) : Finset (Fin (2 ^ h₁ + 2 ^ h₂)) :=
  wideOpened₁ E Kc x (Rounds.regroup (ws₁ ++ ws₂)
    (List.replicate (ws₁ ++ ws₂).length default) ((t₁ ++ t₂).map Prod.snd))

variable {Kc}
  (Rd : ColumnReader Kc E.frame fun pub => D.extend ((replay (Why := Why) P header).query pub))

/-- The view of the format of BLAKE2s with an early opening that is read from the three stages
of a view of the game of the squeezes and its response. -/
def sqStageView (x : Stmt)
    (t₁ t₂ t₃ : List ((Option (RoundMsg (Fin G.pins → F128) (Chunk (sorts Fp Fq2)) F128) ×
      Bool) × Block))
    (z : Option (StagedView F128 G Hd
      (Schedule.Halt (sorts Fp Fq2) (kind p) Stmt Hd (Fin G.pins → F128) Why)
      (Pub (sorts Fp Fq2) (kind p) Stmt Hd (Fin G.pins → F128)) (Fin k → Block))) :
    Blake2sView₃ h₁ h₂ :=
  blake2sStageView (optSer ser) (optSer serO) (sqOpened₁ E Kc ws₁ ws₂ x)
    (fun _ _ _ z => lastOpenedOf Kc (firstLeaf h₁ h₂) z) (fun _ _ _ z => columnOfView Rd z)
    t₁ t₂ t₃ z

/-- The reader of the opened columns by slices, for a code whose positions the frame of the
decoder reads (`hK`). It is `ColumnReader.ofSlices`. -/
def wideSlices (hK : Kc.Reads E.frame) :
    ColumnReader Kc E.frame fun pub => D.extend ((replay (Why := Why) P header).query pub) :=
  ColumnReader.ofSlices Kc E.frame _ hK

omit [Fintype Fp] [Fintype Fq2] in
/-- The view that is read from rounds of the squeezes does not read their flags. -/
theorem sqStageView_map_unflag (x : Stmt)
    (t₁ t₂ t₃ : List ((Option (RoundMsg (Fin G.pins → F128) (Chunk (sorts Fp Fq2)) F128) ×
      Bool) × Block))
    (z : Option (StagedView F128 G Hd
      (Schedule.Halt (sorts Fp Fq2) (kind p) Stmt Hd (Fin G.pins → F128) Why)
      (Pub (sorts Fp Fq2) (kind p) Stmt Hd (Fin G.pins → F128)) (Fin k → Block))) :
    sqStageView E Why D ser serO ws₁ ws₂ Rd x (t₁.map Rounds.unflag) (t₂.map Rounds.unflag)
        (t₃.map Rounds.unflag) z =
      sqStageView E Why D ser serO ws₁ ws₂ Rd x t₁ t₂ t₃ z := by
  have h₁ : sqOpened₁ E Kc ws₁ ws₂ x (t₁.map Rounds.unflag) (t₂.map Rounds.unflag) =
      sqOpened₁ E Kc ws₁ ws₂ x t₁ t₂ := by
    unfold sqOpened₁
    rw [← List.map_append, List.map_map]
    rfl
  have hh : headMap (optSer serO) (optSer ser) (t₃.map Rounds.unflag) =
      headMap (optSer serO) (optSer ser) t₃ := by
    cases t₃ with
    | nil => rfl
    | cons e t =>
      simp only [List.map_cons, headMap, List.map_map]
      rfl
  unfold sqStageView blake2sStageView
  rw [h₁]
  exact Blake2sView₃.mk_congr (by rw [List.map_map]; rfl) (by rw [List.map_map]; rfl)
    (by rw [List.map_map]; rfl) (by rw [List.map_map]; rfl) hh (by rw [List.map_map]; rfl)
    rfl rfl

variable [chk : PublicCheck S] in
/-- `sqSimView₃` with `Decoder.goodChk`, the check of a `PublicCheck`, in place of `Decoder.good`.
`sqSimView₃` is the case `PublicCheck.pruned`. -/
def sqSimViewChk₃ (d₂ d₃ : List Block → Bool) (x : Stmt) (ρ : SimRand S E) :
    Option (Blake2sView₃ h₁ h₂) :=
  ((simAttemptChk E Why D piv x ρ).map
    (Rounds.splitView (fun _ => false) (ws₁ ++ ws₂ ++ ws₃))).map
      (compressView d₂ d₃ ∘
        stageView (sqStageView E Why D ser serO ws₁ ws₂ Rd x) ws₁.sum ws₂.sum)

/-- The simulator of one attempt in the format with an early opening and one round for each
squeeze, as a function of the statement and the randomness: `simAttempt`, the view of the
groups that it keeps read as a view of the squeezes by `Rounds.splitView` with no flag, cut in
the three stages, read by `sqStageView` and cut by `compressView`. It does not read the witness
or the model. -/
def sqSimView₃ (d₂ d₃ : List Block → Bool) (x : Stmt) (ρ : SimRand S E) :
    Option (Blake2sView₃ h₁ h₂) :=
  sqSimViewChk₃ (chk := PublicCheck.pruned S) E Why D piv ser serO ws₁ ws₂ ws₃ Rd d₂ d₃ x ρ

variable [chk : PublicCheck S] in
omit [Fintype Fp] [Fintype Fq2] in
/-- `sqSimView₃_eq` for the check of a `PublicCheck`: the same statement with `Decoder.goodChk` in
place of `Decoder.good`. `sqSimView₃_eq` is the case `PublicCheck.pruned`. -/
theorem sqSimView₃_eq_chk
    (halt : List (RoundMsg (Fin G.pins → F128) (Chunk (sorts Fp Fq2)) F128 × (Fin k → Block)) →
      Bool) (d₂ d₃ : List Block → Bool) (x : Stmt) (ρ : SimRand S E) :
    sqSimViewChk₃ E Why D piv ser serO ws₁ ws₂ ws₃ Rd d₂ d₃ x ρ =
      ((simAttemptChk E Why D piv x ρ).map (Rounds.splitView halt (ws₁ ++ ws₂ ++ ws₃))).map
        (compressView d₂ d₃ ∘
          stageView (sqStageView E Why D ser serO ws₁ ws₂ Rd x) ws₁.sum ws₂.sum) := by
  unfold sqSimViewChk₃
  cases simAttemptChk E Why D piv x ρ with
  | none => rfl
  | some v =>
    exact congrArg (fun y => some (compressView d₂ d₃ y))
      (stageView_splitView_unflag _
        (sqStageView_map_unflag E Why D ser serO ws₁ ws₂ Rd x) halt _ _ _ v)

omit [Fintype Fp] [Fintype Fq2] in
/-- The simulator gives the view that is read with the flags of any stop: the flags are not
read. -/
theorem sqSimView₃_eq
    (halt : List (RoundMsg (Fin G.pins → F128) (Chunk (sorts Fp Fq2)) F128 × (Fin k → Block)) →
      Bool) (d₂ d₃ : List Block → Bool) (x : Stmt) (ρ : SimRand S E) :
    sqSimView₃ E Why D piv ser serO ws₁ ws₂ ws₃ Rd d₂ d₃ x ρ =
      ((simAttempt E Why D piv x ρ).map (Rounds.splitView halt (ws₁ ++ ws₂ ++ ws₃))).map
        (compressView d₂ d₃ ∘
          stageView (sqStageView E Why D ser serO ws₁ ws₂ Rd x) ws₁.sum ws₂.sum) :=
  sqSimView₃_eq_chk (chk := PublicCheck.pruned S) E Why D piv ser serO ws₁ ws₂ ws₃ Rd halt d₂ d₃ x ρ

variable (Kc)

/-- The columns of the second tree, after the squeezes `b₁` of the first stage. -/
noncomputable def sqRows₂ (x : Stmt) (w : Wit)
    (ω : (ProverTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128)) ×
      (Fin (ws₁ ++ ws₂ ++ ws₃).length → Fin k → Block)) (b₁ : List Block) :
    Fin (2 ^ h₂) → List F128 :=
  wideRows₂ E Why D Src Cm M₀ Kc x w ω.1
    (Rounds.regroup ws₁ ((List.ofFn ω.2).take ws₁.length) b₁)

/-- **The hashed prover of a table model with one hash call for each squeeze.** `loopProver₃`
for the game of the squeezes of `wideLayout`, with the widths `ws₁`, `ws₂`, `ws₃`. -/
noncomputable def sqProver₃ (x : Stmt) (w : Wit) :
    FSProver₃ (blake2sFormat₃ ctx h₁ h₂ paths₁ paths₂)
      (((ProverTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128)) ×
        (Fin (ws₁ ++ ws₂ ++ ws₃).length → Fin k → Block)) ×
          (Fin ws₂.sum → Block) × (Fin ws₃.sum → Block)) :=
  loopProver₃ (optSer ser) (optSer serO) (sqOpened₁ E Kc ws₁ ws₂ x)
    (fun _ _ _ z => lastOpenedOf Kc (firstLeaf h₁ h₂) z) ctx paths₁ paths₂
    (((wideLayout E Why D piv Src Cm M₀ Sat).prover x w).squeeze
      ((wideLayout E Why D piv Src Cm M₀ Sat).halt x) (ws₁ ++ ws₂ ++ ws₃))
    (fun ω => wideRows₁ (header := header) Why D Src Cm M₀ Kc x w ω.1)
    (sqRows₂ E Why D Src Cm M₀ Kc ws₁ ws₂ ws₃ x w) ws₂.sum ws₃.sum

variable [chk : PublicCheck S] in
/-- `sqRules₃` with `Decoder.goodChk`, the check of a `PublicCheck`, in place of `Decoder.good`.
`sqRules₃` is the case `PublicCheck.pruned`. -/
noncomputable def sqRulesChk₃ (x : Stmt) (w : Wit) (d₂ d₃ : List Block → Bool) :
    OpenRules (((ProverTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128)) ×
      (Fin (ws₁ ++ ws₂ ++ ws₃).length → Fin k → Block)) ×
        (Fin ws₂.sum → Block) × (Fin ws₃.sum → Block)) Block :=
  loopRules (((wideLayoutChk E Why D piv Src Cm M₀ Sat).prover x w).squeeze
      ((wideLayoutChk E Why D piv Src Cm M₀ Sat).halt x) (ws₁ ++ ws₂ ++ ws₃))
    ws₁.sum ws₂.sum ws₃.sum Rounds.flagStop d₂ d₃

/-- The stop rules of `sqProver₃`: an attempt stops on a flagged message, and the chains of
the second and third stage also stop when `d₂` and `d₃` hold of their blocks. -/
noncomputable def sqRules₃ (x : Stmt) (w : Wit) (d₂ d₃ : List Block → Bool) :
    OpenRules (((ProverTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128)) ×
      (Fin (ws₁ ++ ws₂ ++ ws₃).length → Fin k → Block)) ×
        (Fin ws₂.sum → Block) × (Fin ws₃.sum → Block)) Block :=
  sqRulesChk₃ (chk := PublicCheck.pruned S) E Why D piv Src Cm M₀ Sat ws₁ ws₂ ws₃ x w d₂ d₃

end Squeeze

end Recovery

end PQZcash.Hinoki.ZK
