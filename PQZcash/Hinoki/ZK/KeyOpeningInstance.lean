module

public import PQZcash.Hinoki.ZK.KeyOpeningRomPallas
public import PQZcash.Hinoki.ZK.RecoveryAtInstance

@[expose] public section

/-!
# The hypotheses at each Recovery key hold together

`KeyOpeningRomPallas.lean` states zero knowledge and completeness at a key opening from facts
on the compiled circuit, integers of the key and sizes of the step list. This file gives, at the
opening of each of the four Recovery keys of `KeyOpening.lean`, one choice of all of them for
which every hypothesis of both statements is proved. So the hypotheses do not contradict each
other at these openings, the real game publishes, and the simulator returns a view.

## What is of the opening, what is a miniature, what is artificial

* Of the opening: the geometry (`Geometry.joinSplit2` and its siblings), the fixed placement, the
  data layout, the pivots, the trees, the bits of the 18 searches of the opening, the caps of the
  model.
* **A miniature: the relation.** The profile is `Profile.recovery [2, 3, 4, 5, 3] 0`, that of the
  single relation of the Rust at `aebabca8`, with its `715` samples, its sites `recoverySteps`
  (`356` searches of the compact proof and `40` of the circuit transcript) and the pad addresses of
  its fixture. **It is not the profile of a production relation**: the instances at the measured
  profiles of the production keys are in `KeyProfilesRom.lean` (`exists_joinSplit2_profile_instance`
  and its siblings), at the same openings. Its witness words are chosen so that its committed
  words are those of the key at `9e958c4c`: `30916`, `34525`, `51931` and `69332` (`30049`,
  `33658`, `51064` and `68465` witness words), which fill the `242`, `270`, `406` and `542`
  blocks of `hblocks` (`KeyInstance.joinSplit2_instance_blocks` and its siblings). The witness
  is zero-padded beyond the fixture, whose pads end at word `29364` (`BridgeRunRecovery.lean`),
  to reach those blocks. The counts `356` and `40` are below the bounds of the statements, which
  are the counts of the key (`357` and `40` at the least).
* Artificial, as in `RecoveryAtInstance.lean`: the statement and the witness are `Unit`, the
  relation is `True`, the binary circuit has no gate, the Pallas gate is zero, there is no
  limb, the header is the binding points alone, and every encoding is empty. The head is empty
  too, the order of upstream `main`. The other order needs nothing new: `hhead` is the only
  hypothesis on the head ("Both orders of the transcript", `KeyOpeningRom.lean`).

It is a consistency check only. With one witness there is nothing to hide. `hread`, `hcirc`
and `hrel` hold because the circuit constrains nothing; nothing follows for a circuit that
does. `hT : T.Sized …` holds with actual counts because the sites are the table of the old
key, which is a site-by-site reading at `aebabca8` and not at the revision of the production
keys.

## Results

For every profile and compiled relation:

* `keySimView`, `keyPlainSimGame_eq_run`: one attempt of the simulator at a key opening, and the
  simulated game as its runs.
* `joinSplit2_sim_attempt_fail_tier2_prob_le` and its siblings: one attempt of the simulator
  returns no view with probability at most `101`, `115`, `160` and `30` over `10 ^ 6`, with no
  hypothesis on the positions, on a witness or on a circuit.
* `joinSplit2_sim_view_exists` and its siblings: so it returns a view for some randomness.

At the instance (`KeyInstance`), for `joinSplit2` and the same for `orchardRecovery`,
`saplingRecovery` and `joinSplit5`:

* `joinSplit2_instance_rom_numeric_successOnly_finite_security`: the two games are within
  `1 / 2 ^ 149`; every hypothesis of
  `joinSplit2_pallas_rom_numeric_successOnly_finite_security_of_le` is proved.
* `joinSplit2_instance_exhaustion_tier2_prob_le`: the real game publishes no proof with
  probability at most `(101 / 10 ^ 6) ^ c + 1 / 2 ^ 149`; every hypothesis of
  `joinSplit2_pallas_rom_exhaustion_tier2_prob_le` is proved.
* `joinSplit2_instance_sim_view_exists`: the simulator returns a view for some randomness.
* `exists_joinSplit2_instance`: the three together, for some trace-dual basis.

The sections of the four keys are written out in full and differ only in the numerals of each
key.

## What is not shown

* An instance with a circuit that constrains anything. The instances at the measured profiles of the
  production keys (`KeyProfilesRom.lean`) have an empty circuit too.
* An instance at the key switch in this file. `exists_keySwitchKey_profile_instance`
  (`KeyProfilesRom.lean`) is an instance of the zero-knowledge statement alone, and
  `exists_keySwitchKey_profile_instance_complete` (`KeyProfilesSwitchDegree.lean`) one of both
  statements.
* The conditional forms (`_indep_`): `Prune.CoinFreeIndepPruned` is not proved, so no instance
  discharges it.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder
  GoodProb Prune PositionsLoop
open scoped ENNReal

/-! ## The attempt of the simulator -/

/-- A function to `Option` that is `none` with probability below `1` under the uniform law
returns a value at some point. -/
theorem exists_ne_none_of_prob_lt_one {α β : Type} [Fintype α] [Nonempty α] (f : α → Option β)
    (h : ((uniform α).map f).toOuterMeasure {none} < 1) : ∃ a, f a ≠ none := by
  by_contra hne
  have hf : f = Function.const α none :=
    funext fun a => not_not.mp fun ha => hne ⟨a, ha⟩
  rw [hf, PMF.map_const, PMF.toOuterMeasure_pure_apply] at h
  simp at h

section Generic

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt HC Hd : Type} {p : Profile} {G : Geometry} {S : Placement G}
  {header : Stmt → HC → Hd} (R₀ : HeaderReading Stmt HC Hd header G) (fq2 : Block → Fq2)
  (k : ℕ) [NeZero k] (h₁ h₂ K₀ K₁ : ℕ) (hq₀ : G.queries₀ ≤ 2 ^ h₁)
  (hq₁ : G.queries₁ ≤ 2 ^ h₂) (Why : Type)
  {P : Compiled p Fp Fq2 Stmt (Hd × (Fin G.pins → F128)) (Fin G.pins → F128)}
  (D : LayoutS.DataLayout S (DataIdx p P.witnessWords)) (piv : Fin G.pins → S.PadIdx)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
  (ser serO : RoundMsg (Fin G.pins → F128) (Chunk (sorts Fp Fq2)) F128 → List UInt8)
  {Aux γ : Type} (T : StepSites) (cap : ℕ) (bb : ℕ → ℕ) (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))

/-- **One attempt of the simulator at a key opening**: the function `workSimView₃` of the
statement `x` and of the randomness of the simulator, at the parameters of `keyPlainSimGame`. It
returns a view or `none`. It reads no witness. -/
noncomputable def keySimView (x : Stmt) :=
  workSimView₃ (P := P)
    (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ p) Why D piv
    ser serO
    (stage₁ G K₀ K₁ (R₀.withPoints.nh +
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ p).np))
    (stage₂ G K₀) (stage₃ G K₀ K₁)
    (keyWorkChains G K₀ K₁ T cap bb R₀.nh stmt head hdr hdrO₁ hdrO₂ frame).st₁.steps
    (keyWorkChains G K₀ K₁ T cap bb R₀.nh stmt head hdr hdrO₁ hdrO₂ frame).st₂.steps
    (keyWorkChains G K₀ K₁ T cap bb R₀.nh stmt head hdr hdrO₁ hdrO₂ frame).st₃.steps
    (wideSlices (P := P)
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ p) Why D
      (rustCode_reads R₀.withPoints fq2 Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ p))
    (stop₂ G h₁) (stop₃ G K₀ K₁ h₂)
    (searchBlocks (keyWorkChains G K₀ K₁ T cap bb R₀.nh stmt head hdr hdrO₁ hdrO₂ frame).st₁.steps)
    (searchBlocks (keyWorkChains G K₀ K₁ T cap bb R₀.nh stmt head hdr hdrO₁ hdrO₂ frame).st₂.steps)
    (searchBlocks (keyWorkChains G K₀ K₁ T cap bb R₀.nh stmt head hdr hdrO₁ hdrO₂ frame).st₃.steps)
    x

/-- The simulated game runs `keySimView` at most `c` times. -/
theorem keyPlainSimGame_eq_run (x : Stmt) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    keyPlainSimGame R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO T cap bb stmt
        head hdr hdrO₁ hdrO₂ frame x c pre post =
      fsPlainSimGame
        (blake2sPlainLayoutFormat₃
          ((keyWorkChains G K₀ K₁ T cap bb R₀.nh stmt head hdr hdrO₁ hdrO₂ frame).plainRules.layout
            h₁ h₂) paths₁ paths₂) plainLeafBytes c
        ((uniform _).map (keySimView R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv ser serO T cap bb stmt
          head hdr hdrO₁ hdrO₂ frame x)) pre post :=
  rfl

end Generic

/-! ## The attempt of the simulator at IronwoodJoinSplit with two inputs -/

section JoinSplit2Sim

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt HC Hd : Type} {p : Profile} {header : Stmt → HC → Hd}
  (fq2 : Block → Fq2) (Why : Type) (T : StepSites) (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))
  (R₀ : HeaderReading Stmt HC Hd header Geometry.joinSplit2)
  {P : Compiled p Fp Fq2 Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
    (Fin Geometry.joinSplit2.pins → F128)}
  (ser serO : RoundMsg (Fin Geometry.joinSplit2.pins → F128) (Chunk (sorts Fp Fq2)) F128 →
    List UInt8)

/-- **One attempt of the simulator at IronwoodJoinSplit with two inputs**: `keySimView` at the
parameters of `joinSplit2SimGame`. -/
noncomputable def joinSplit2SimView (hblocks : (dataWords p P.witnessWords + 127) / 128 = 242) (x :
    Stmt) :=
  keySimView R₀ fq2 64 18 17 64 64 joinSplit2_queries₀_le joinSplit2_queries₁_le Why
    (joinSplit2Layout p P.witnessWords hblocks) joinSplit2Piv ser serO T 128 joinSplit2Bits stmt
    head hdr hdrO₁ hdrO₂ frame x

/-- **One attempt of the simulator at IronwoodJoinSplit with two inputs returns no view with
probability at most `101 / 10 ^ 6`, with no hypothesis on the positions.** The probability is over
the uniform randomness of the simulator. `101 / 10 ^ 6` is the proved bound `100 / 10 ^ 6` on the
positions (`Prune.joinSplit2_coinFreeBadPruned_tier2_prob_le`) and less than `10 ^ -29` for the
other terms of an attempt and for the searches at their caps. The statement mentions no witness, no
relation and no fact on a circuit: the simulator reads the statement and its own randomness.

Conditional on `hT`, the sizes of the sites of the step list, with at most `357` searches of the
compact proof of at most 9 bits each and at most `40` of the circuit transcript; on `hsp`, `hsf`, at
most `2 ^ 16` sacrifices of each kind; and on the base field. The 9 bits hold for the measured keys
and are not a rule of the Rust (`KeyOpeningRomComplete.lean`, "The 9 bits of a search"). This is
completeness of an attempt of the simulator, not hiding. -/
theorem joinSplit2_sim_attempt_fail_tier2_prob_le
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 242) {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 357) (hnc : nc ≤ 40) (hcbits : ∀ b ∈ cbits, b ≤ 9)
    (hsp : pallasStopCount p ≤ 2 ^ 16) (hsf : f128StopCount p ≤ 2 ^ 16) (x : Stmt)
    (q : ℕ) [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256) :
    ((uniform _).map
      (joinSplit2SimView fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ ser serO hblocks
        x)).toOuterMeasure {none} ≤
      101 / 10 ^ 6 := by
  have hatt := joinSplit2_attempt_fail_tier2_prob_le (P := P) R₀.withPoints fq2 Why
    (joinSplit2Layout p P.witnessWords hblocks) x (withPoints_hz R₀ x) q hK hlo hhi
  have hsim := key_sim_attempt_fail_prob_le R₀ fq2 64 18 17 64 64 joinSplit2_queries₀_le
    joinSplit2_queries₁_le Why (joinSplit2Layout p P.witnessWords hblocks) joinSplit2Piv ser serO T
    128 joinSplit2Bits stmt head hdr hdrO₁ hdrO₂ frame x joinSplit2_openSized hT hcbits (fun i =>
    (joinSplit2Bits_le i).trans (by norm_num)) hatt
  refine (hsim.trans ?_).trans joinSplit2_tier2_round_le
  rw [add_assoc]
  refine add_le_add le_rfl (attempt_tail_le (joinSplit2AttemptRest_le hsp hsf)
    (hcb.trans (by norm_num)) (by
      have h4 : Geometry.joinSplit2.lanes₀ = 4 := rfl
      have h3 : Geometry.joinSplit2.lanes₁ = 3 := rfl
      omega))

/-- **The simulator at IronwoodJoinSplit with two inputs returns a view for some randomness**, under
the hypotheses of `joinSplit2_sim_attempt_fail_tier2_prob_le`: an attempt fails with probability at
most `101 / 10 ^ 6`, which is below `1`. -/
theorem joinSplit2_sim_view_exists
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 242) {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 357) (hnc : nc ≤ 40) (hcbits : ∀ b ∈ cbits, b ≤ 9)
    (hsp : pallasStopCount p ≤ 2 ^ 16) (hsf : f128StopCount p ≤ 2 ^ 16) (x : Stmt)
    (q : ℕ) [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256) :
    ∃ ρ, joinSplit2SimView fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ ser serO hblocks x ρ ≠
      none :=
  exists_ne_none_of_prob_lt_one _
    ((joinSplit2_sim_attempt_fail_tier2_prob_le fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ ser
      serO hblocks hT hcb hnc hcbits hsp hsf x q hK hlo hhi).trans_lt
      (by
        refine ENNReal.div_lt_of_lt_mul' ?_
        norm_num))

end JoinSplit2Sim

/-! ## The attempt of the simulator at OrchardRecovery -/

section OrchardRecoverySim

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt HC Hd : Type} {p : Profile} {header : Stmt → HC → Hd}
  (fq2 : Block → Fq2) (Why : Type) (T : StepSites) (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))
  (R₀ : HeaderReading Stmt HC Hd header Geometry.orchardRecovery)
  {P : Compiled p Fp Fq2 Stmt (Hd × (Fin Geometry.orchardRecovery.pins → F128))
    (Fin Geometry.orchardRecovery.pins → F128)}
  (ser serO : RoundMsg (Fin Geometry.orchardRecovery.pins → F128) (Chunk (sorts Fp Fq2)) F128 →
    List UInt8)

/-- **One attempt of the simulator at OrchardRecovery**: `keySimView` at the parameters of
`orchardRecoverySimGame`. -/
noncomputable def orchardRecoverySimView (hblocks : (dataWords p P.witnessWords + 127) / 128 = 270)
    (x : Stmt) :=
  keySimView R₀ fq2 64 18 17 64 64 orchardRecovery_queries₀_le orchardRecovery_queries₁_le Why
    (orchardRecoveryLayout p P.witnessWords hblocks) orchardRecoveryPiv ser serO T 128
      recovery16Bits stmt head hdr
    hdrO₁ hdrO₂ frame x

/-- **One attempt of the simulator at OrchardRecovery returns no view with probability at most
`115 / 10 ^ 6`, with no hypothesis on the positions.** The probability is over the uniform
randomness of the simulator. `115 / 10 ^ 6` is the proved bound `114 / 10 ^ 6` on the positions
(`Prune.orchardRecovery_coinFreeBadPruned_tier2_prob_le`) and less than `10 ^ -29` for the other
terms of an attempt and for the searches at their caps. The statement mentions no witness, no
relation and no fact on a circuit: the simulator reads the statement and its own randomness.

Conditional on `hT`, the sizes of the sites of the step list, with at most `369` searches of the
compact proof of at most 9 bits each and at most `41` of the circuit transcript; on `hsp`,
`hsf`, at most `2 ^ 16` sacrifices of each kind; and on the base field. The 9 bits hold for the
measured keys and are not a rule of the Rust (`KeyOpeningRomComplete.lean`, "The 9 bits of a
search"). This is completeness of an attempt of the simulator, not hiding. -/
theorem orchardRecovery_sim_attempt_fail_tier2_prob_le
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 270) {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 369) (hnc : nc ≤ 41) (hcbits : ∀ b ∈ cbits, b ≤ 9)
    (hsp : pallasStopCount p ≤ 2 ^ 16) (hsf : f128StopCount p ≤ 2 ^ 16) (x : Stmt)
    (q : ℕ) [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256) :
    ((uniform _).map
      (orchardRecoverySimView fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ ser serO hblocks
        x)).toOuterMeasure
        {none} ≤
      115 / 10 ^ 6 := by
  have hatt := orchardRecovery_attempt_fail_tier2_prob_le (P := P) R₀.withPoints fq2 Why
    (orchardRecoveryLayout p P.witnessWords hblocks) x (withPoints_hz R₀ x) q hK hlo hhi
  have hsim := key_sim_attempt_fail_prob_le R₀ fq2 64 18 17 64 64 orchardRecovery_queries₀_le
    orchardRecovery_queries₁_le Why (orchardRecoveryLayout p P.witnessWords hblocks)
      orchardRecoveryPiv ser serO T
    128 recovery16Bits stmt head hdr hdrO₁ hdrO₂ frame x orchardRecovery_openSized hT hcbits
    (fun i => (recovery16Bits_le i).trans (by norm_num)) hatt
  refine (hsim.trans ?_).trans orchardRecovery_tier2_round_le
  rw [add_assoc]
  refine add_le_add le_rfl (attempt_tail_le (orchardRecoveryAttemptRest_le hsp hsf)
    (hcb.trans (by norm_num)) (by
      have h4 : Geometry.orchardRecovery.lanes₀ = 4 := rfl
      have h3 : Geometry.orchardRecovery.lanes₁ = 3 := rfl
      omega))

/-- **The simulator at OrchardRecovery returns a view for some randomness**, under the hypotheses of
`orchardRecovery_sim_attempt_fail_tier2_prob_le`: an attempt fails with probability at most
`115 / 10 ^ 6`, which is below `1`. -/
theorem orchardRecovery_sim_view_exists
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 270) {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 369) (hnc : nc ≤ 41) (hcbits : ∀ b ∈ cbits, b ≤ 9)
    (hsp : pallasStopCount p ≤ 2 ^ 16) (hsf : f128StopCount p ≤ 2 ^ 16) (x : Stmt)
    (q : ℕ) [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256) :
    ∃ ρ, orchardRecoverySimView fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ ser serO hblocks x ρ ≠
      none :=
  exists_ne_none_of_prob_lt_one _
    ((orchardRecovery_sim_attempt_fail_tier2_prob_le fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀
      ser serO
      hblocks hT hcb hnc hcbits hsp hsf x q hK hlo hhi).trans_lt
      (by
        refine ENNReal.div_lt_of_lt_mul' ?_
        norm_num))

end OrchardRecoverySim

/-! ## The attempt of the simulator at SaplingRecovery -/

section SaplingRecoverySim

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt HC Hd : Type} {p : Profile} {header : Stmt → HC → Hd}
  (fq2 : Block → Fq2) (Why : Type) (T : StepSites) (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))
  (R₀ : HeaderReading Stmt HC Hd header Geometry.saplingRecovery)
  {P : Compiled p Fp Fq2 Stmt (Hd × (Fin Geometry.saplingRecovery.pins → F128))
    (Fin Geometry.saplingRecovery.pins → F128)}
  (ser serO : RoundMsg (Fin Geometry.saplingRecovery.pins → F128) (Chunk (sorts Fp Fq2)) F128 →
    List UInt8)

/-- **One attempt of the simulator at SaplingRecovery**: `keySimView` at the parameters of
`saplingRecoverySimGame`. -/
noncomputable def saplingRecoverySimView (hblocks : (dataWords p P.witnessWords + 127) / 128 = 406)
    (x : Stmt) :=
  keySimView R₀ fq2 64 18 17 64 64 saplingRecovery_queries₀_le saplingRecovery_queries₁_le Why
    (saplingRecoveryLayout p P.witnessWords hblocks) saplingRecoveryPiv ser serO T 128
      recovery16Bits stmt head hdr
    hdrO₁ hdrO₂ frame x

/-- **One attempt of the simulator at SaplingRecovery returns no view with probability at most
`160 / 10 ^ 6`, with no hypothesis on the positions.** The probability is over the uniform
randomness of the simulator. `160 / 10 ^ 6` is the proved bound `159 / 10 ^ 6` on the positions
(`Prune.saplingRecovery_coinFreeBadPruned_tier2_prob_le`) and less than `10 ^ -29` for the other
terms of an attempt and for the searches at their caps. The statement mentions no witness, no
relation and no fact on a circuit: the simulator reads the statement and its own randomness.

Conditional on `hT`, the sizes of the sites of the step list, with at most `370` searches of the
compact proof of at most 9 bits each and at most `43` of the circuit transcript; on `hsp`,
`hsf`, at most `2 ^ 16` sacrifices of each kind; and on the base field. The 9 bits hold for the
measured keys and are not a rule of the Rust (`KeyOpeningRomComplete.lean`, "The 9 bits of a
search"). This is completeness of an attempt of the simulator, not hiding. -/
theorem saplingRecovery_sim_attempt_fail_tier2_prob_le
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 406) {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 370) (hnc : nc ≤ 43) (hcbits : ∀ b ∈ cbits, b ≤ 9)
    (hsp : pallasStopCount p ≤ 2 ^ 16) (hsf : f128StopCount p ≤ 2 ^ 16) (x : Stmt)
    (q : ℕ) [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256) :
    ((uniform _).map
      (saplingRecoverySimView fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ ser serO hblocks
        x)).toOuterMeasure
        {none} ≤
      160 / 10 ^ 6 := by
  have hatt := saplingRecovery_attempt_fail_tier2_prob_le (P := P) R₀.withPoints fq2 Why
    (saplingRecoveryLayout p P.witnessWords hblocks) x (withPoints_hz R₀ x) q hK hlo hhi
  have hsim := key_sim_attempt_fail_prob_le R₀ fq2 64 18 17 64 64 saplingRecovery_queries₀_le
    saplingRecovery_queries₁_le Why (saplingRecoveryLayout p P.witnessWords hblocks)
      saplingRecoveryPiv ser serO T
    128 recovery16Bits stmt head hdr hdrO₁ hdrO₂ frame x saplingRecovery_openSized hT hcbits
    (fun i => (recovery16Bits_le i).trans (by norm_num)) hatt
  refine (hsim.trans ?_).trans saplingRecovery_tier2_round_le
  rw [add_assoc]
  refine add_le_add le_rfl (attempt_tail_le (saplingRecoveryAttemptRest_le hsp hsf)
    (hcb.trans (by norm_num)) (by
      have h4 : Geometry.saplingRecovery.lanes₀ = 4 := rfl
      have h3 : Geometry.saplingRecovery.lanes₁ = 3 := rfl
      omega))

/-- **The simulator at SaplingRecovery returns a view for some randomness**, under the hypotheses of
`saplingRecovery_sim_attempt_fail_tier2_prob_le`: an attempt fails with probability at most
`160 / 10 ^ 6`, which is below `1`. -/
theorem saplingRecovery_sim_view_exists
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 406) {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 370) (hnc : nc ≤ 43) (hcbits : ∀ b ∈ cbits, b ≤ 9)
    (hsp : pallasStopCount p ≤ 2 ^ 16) (hsf : f128StopCount p ≤ 2 ^ 16) (x : Stmt)
    (q : ℕ) [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256) :
    ∃ ρ, saplingRecoverySimView fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ ser serO hblocks x ρ ≠
      none :=
  exists_ne_none_of_prob_lt_one _
    ((saplingRecovery_sim_attempt_fail_tier2_prob_le fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀
      ser serO
      hblocks hT hcb hnc hcbits hsp hsf x q hK hlo hhi).trans_lt
      (by
        refine ENNReal.div_lt_of_lt_mul' ?_
        norm_num))

end SaplingRecoverySim

/-! ## The attempt of the simulator at IronwoodJoinSplit with five inputs -/

section JoinSplit5Sim

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt HC Hd : Type} {p : Profile} {header : Stmt → HC → Hd}
  (fq2 : Block → Fq2) (Why : Type) (T : StepSites) (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))
  (R₀ : HeaderReading Stmt HC Hd header Geometry.joinSplit5)
  {P : Compiled p Fp Fq2 Stmt (Hd × (Fin Geometry.joinSplit5.pins → F128))
    (Fin Geometry.joinSplit5.pins → F128)}
  (ser serO : RoundMsg (Fin Geometry.joinSplit5.pins → F128) (Chunk (sorts Fp Fq2)) F128 →
    List UInt8)

/-- **One attempt of the simulator at IronwoodJoinSplit with five inputs**: `keySimView` at the
parameters of `joinSplit5SimGame`. -/
noncomputable def joinSplit5SimView (hblocks : (dataWords p P.witnessWords + 127) / 128 = 542) (x :
    Stmt) :=
  keySimView R₀ fq2 64 19 18 64 64 joinSplit5_queries₀_le joinSplit5_queries₁_le Why
    (joinSplit5Layout p P.witnessWords hblocks) joinSplit5Piv ser serO T 128 recovery17Bits stmt
    head hdr hdrO₁ hdrO₂ frame x

/-- **One attempt of the simulator at IronwoodJoinSplit with five inputs returns no view with
probability at most `30 / 10 ^ 6`, with no hypothesis on the positions.** The probability is over
the uniform randomness of the simulator. `30 / 10 ^ 6` is the proved bound `29 / 10 ^ 6` on the
positions (`Prune.joinSplit5_coinFreeBadPruned_tier2_prob_le`) and less than `10 ^ -29` for the
other terms of an attempt and for the searches at their caps. The statement mentions no witness, no
relation and no fact on a circuit: the simulator reads the statement and its own randomness.

Conditional on `hT`, the sizes of the sites of the step list, with at most `394` searches of the
compact proof of at most 9 bits each and at most `44` of the circuit transcript; on `hsp`, `hsf`, at
most `2 ^ 16` sacrifices of each kind; and on the base field. The 9 bits hold for the measured keys
and are not a rule of the Rust (`KeyOpeningRomComplete.lean`, "The 9 bits of a search"). This is
completeness of an attempt of the simulator, not hiding. -/
theorem joinSplit5_sim_attempt_fail_tier2_prob_le
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 542) {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 394) (hnc : nc ≤ 44) (hcbits : ∀ b ∈ cbits, b ≤ 9)
    (hsp : pallasStopCount p ≤ 2 ^ 16) (hsf : f128StopCount p ≤ 2 ^ 16) (x : Stmt)
    (q : ℕ) [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256) :
    ((uniform _).map
      (joinSplit5SimView fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ ser serO hblocks
        x)).toOuterMeasure {none} ≤
      30 / 10 ^ 6 := by
  have hatt := joinSplit5_attempt_fail_tier2_prob_le (P := P) R₀.withPoints fq2 Why
    (joinSplit5Layout p P.witnessWords hblocks) x (withPoints_hz R₀ x) q hK hlo hhi
  have hsim := key_sim_attempt_fail_prob_le R₀ fq2 64 19 18 64 64 joinSplit5_queries₀_le
    joinSplit5_queries₁_le Why (joinSplit5Layout p P.witnessWords hblocks) joinSplit5Piv ser serO T
    128 recovery17Bits stmt head hdr hdrO₁ hdrO₂ frame x joinSplit5_openSized hT hcbits (fun i =>
    (recovery17Bits_le i).trans (by norm_num)) hatt
  refine (hsim.trans ?_).trans joinSplit5_tier2_round_le
  rw [add_assoc]
  refine add_le_add le_rfl (attempt_tail_le (joinSplit5AttemptRest_le hsp hsf)
    (hcb.trans (by norm_num)) (by
      have h4 : Geometry.joinSplit5.lanes₀ = 4 := rfl
      have h3 : Geometry.joinSplit5.lanes₁ = 3 := rfl
      omega))

/-- **The simulator at IronwoodJoinSplit with five inputs returns a view for some randomness**,
under the hypotheses of `joinSplit5_sim_attempt_fail_tier2_prob_le`: an attempt fails with
probability at most `30 / 10 ^ 6`, which is below `1`. -/
theorem joinSplit5_sim_view_exists
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 542) {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 394) (hnc : nc ≤ 44) (hcbits : ∀ b ∈ cbits, b ≤ 9)
    (hsp : pallasStopCount p ≤ 2 ^ 16) (hsf : f128StopCount p ≤ 2 ^ 16) (x : Stmt)
    (q : ℕ) [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256) :
    ∃ ρ, joinSplit5SimView fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ ser serO hblocks x ρ ≠
      none :=
  exists_ne_none_of_prob_lt_one _
    ((joinSplit5_sim_attempt_fail_tier2_prob_le fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ ser
      serO hblocks hT hcb hnc hcbits hsp hsf x q hK hlo hhi).trans_lt
      (by
        refine ENNReal.div_lt_of_lt_mul' ?_
        norm_num))

end JoinSplit5Sim

/-! ## Facts of the old profile that the instances use -/

/-- The sites `recoverySteps` have the sizes that the step list of the profile with the groups
`[2, 3, 4, 5, 3]` asks: its `715` samples, the `356` searches of the compact proof and `40`
searches of the circuit transcript. `recoverySteps_sized` with `recovery_nRounds`. -/
theorem recoverySteps_sized_profile (slackBits : ℕ) :
    recoverySteps.Sized
      (nRounds (kind (Profile.recovery [2, 3, 4, 5, 3] slackBits)) rustCnt
        (schedule (Profile.recovery [2, 3, 4, 5, 3] slackBits))) hinokiCompactBits 40 := by
  rw [recovery_nRounds]
  exact recoverySteps_sized

/-- A search of the compact proof of the old key has at most 9 bits. -/
theorem hinokiCompactBits_le : ∀ b ∈ hinokiCompactBits, b ≤ 9 := by
  intro b hb
  simp only [hinokiCompactBits, List.mem_append, List.mem_replicate, List.mem_cons,
    List.not_mem_nil, or_false] at hb
  omega

/-- The old key has `356` searches of the compact proof, at most the `357` of the Recovery key with
the fewest, IronwoodJoinSplit with two inputs. -/
theorem hinokiCompactBits_length_le : hinokiCompactBits.length ≤ 357 := by
  rw [hinokiCompactBits_length]
  norm_num

namespace KeyInstance

/-- The header reading of the binding points alone and the step list of the old profile have `2
+ 715` samples, at most `2 ^ 16`, at a geometry with two binding points. -/
theorem instance_samples_le {G : Geometry} (hG : G.pins = 2 := by rfl) :
    (pointsReading (Stmt := Unit) G).nh +
        nRounds (kind (Profile.recovery [2, 3, 4, 5, 3] 0)) rustCnt
          (schedule (Profile.recovery [2, 3, 4, 5, 3] 0)) ≤ 2 ^ 16 := by
  rw [recovery_nRounds]
  change G.pins + 715 ≤ 2 ^ 16
  rw [hG]
  norm_num

/-- The old profile has at most `2 ^ 16` sacrifices of each kind: one and 18. -/
theorem instance_stops :
    pallasStopCount (Profile.recovery [2, 3, 4, 5, 3] 0) ≤ 2 ^ 16 ∧
      f128StopCount (Profile.recovery [2, 3, 4, 5, 3] 0) ≤ 2 ^ 16 := by
  rw [(recovery_stopCounts 0).1, (recovery_stopCounts 0).2]
  norm_num

end KeyInstance

/-! ## The artificial instance at IronwoodJoinSplit with two inputs -/

namespace KeyInstance

open FinalInstance CompElliptic.Fields.Pasta

/-- The committed words of the artificial instance at IronwoodJoinSplit with two inputs fill the
`242` blocks of the opening: `30049` witness words of the profile of the old key are `30916`
committed words, the data words of the key at `9e958c4c`. -/
theorem joinSplit2_instance_blocks :
    (dataWords (Profile.recovery [2, 3, 4, 5, 3] 0) 30049 + 127) / 128 = 242 := by
  have h := recovery_dataWords [2, 3, 4, 5, 3] 0 30049
  omega

section JoinSplit2Instance

variable (basis dual : Fin 128 → F128) (rho : F128) {Aux γ : Type}

/-- The compiled relation of the artificial instance at IronwoodJoinSplit with two inputs: the model
of the Pallas side at the pad addresses of the fixture of the old key, for the empty circuit, the
zero gate and no limb. -/
noncomputable def joinSplit2InstanceCompiled :
    Compiled (Profile.recovery [2, 3, 4, 5, 3] 0) PallasBaseField Fp64.Fq2 Unit
      ((Fin Geometry.joinSplit2.pins → F128) × (Fin Geometry.joinSplit2.pins → F128))
      (Fin Geometry.joinSplit2.pins → F128) :=
  PadAddresses.pallasCompiled (Wit := Unit) (recoveryAddresses 3703040) 30049 7
    (fun x i => Trace.tr 128 (dual i * x)) basis dual rho 1 fq2Quadratic 44
    (fun _ _ _ => false) pallasCanon 20 13 0 (fun _ => [])
    (fun _ _ => ⟨fun _ => 0, 0, fun _ _ _ _ => 0⟩) (fun _ => emptyCircuit) (fun _ _ _ => 0)
    (fun _ _ _ => 0)

/-- The real game of the artificial instance at IronwoodJoinSplit with two inputs:
`joinSplit2PallasRealGame` at the choices listed at `JoinSplit2InstanceStatement`, for the statement
`()` and the witness `()`. -/
noncomputable def joinSplit2InstanceReal (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  joinSplit2PallasRealGame (Fp := PallasBaseField) (Stmt := Unit) (Wit := Unit)
    (p := Profile.recovery [2, 3, 4, 5, 3] 0) (pointsReading (Stmt := Unit) Geometry.joinSplit2)
    (fun _ => 0) Unit (recoveryAddresses 3703040) 30049 7
    (fun x i => Trace.tr 128 (dual i * x)) basis dual rho 1 44 (fun _ _ _ => false) pallasCanon
    20 13 0 (fun _ => []) (fun _ _ => ⟨fun _ => 0, 0, fun _ _ _ _ => 0⟩) (fun _ => emptyCircuit)
    (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ => []) (fun _ _ => []) (fun _ => [])
    (fun _ => []) recoverySteps [] [] (fun _ _ _ => []) (fun _ _ => []) (fun _ _ => [])
    (fun _ => []) (fun _ _ => True) joinSplit2_instance_blocks () () c pre post

/-- The simulated game of the artificial instance at IronwoodJoinSplit with two inputs:
`joinSplit2PallasSimGame` at the same choices, for the statement `()`. -/
noncomputable def joinSplit2InstanceSim (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  joinSplit2PallasSimGame (Fp := PallasBaseField) (Stmt := Unit) (Wit := Unit)
    (p := Profile.recovery [2, 3, 4, 5, 3] 0) (pointsReading (Stmt := Unit) Geometry.joinSplit2)
    (fun _ => 0) Unit (recoveryAddresses 3703040) 30049 7
    (fun x i => Trace.tr 128 (dual i * x)) basis dual rho 1 44 (fun _ _ _ => false) pallasCanon
    20 13 0 (fun _ => []) (fun _ _ => ⟨fun _ => 0, 0, fun _ _ _ _ => 0⟩) (fun _ => emptyCircuit)
    (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ => []) (fun _ _ => []) (fun _ => [])
    (fun _ => []) recoverySteps [] [] (fun _ _ _ => []) (fun _ _ => []) (fun _ _ => [])
    (fun _ => []) joinSplit2_instance_blocks () c pre post

/-- One attempt of the simulator of the artificial instance at IronwoodJoinSplit with two inputs:
`joinSplit2SimView` at the same choices, a function of the randomness of the simulator. -/
noncomputable def joinSplit2InstanceSimView :=
  joinSplit2SimView (P := joinSplit2InstanceCompiled basis dual rho) (fun _ => 0) Unit recoverySteps
    [] []
    (fun _ _ _ => []) (fun _ _ => []) (fun _ _ => []) (fun _ => [])
    (pointsReading (Stmt := Unit) Geometry.joinSplit2) (fun _ => []) (fun _ => [])
    joinSplit2_instance_blocks ()

set_option maxRecDepth 8192 in
/-- The simulated game of the instance runs `joinSplit2InstanceSimView` at most `c` times: the
function of `joinSplit2_instance_sim_view_exists` is the simulator of the game. -/
theorem joinSplit2InstanceSim_eq_run (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    joinSplit2InstanceSim basis dual rho c pre post =
      fsPlainSimGame
        (blake2sPlainLayoutFormat₃
          ((keyWorkChains Geometry.joinSplit2 64 64 recoverySteps 128 joinSplit2Bits
            (pointsReading (Stmt := Unit) Geometry.joinSplit2).nh [] []
            (fun _ _ _ => []) (fun _ _ => []) (fun _ _ => []) (fun _ => [])).plainRules.layout
              18 17)
          (fun _ _ => []) (fun _ _ => [])) plainLeafBytes c
        ((uniform _).map (joinSplit2InstanceSimView basis dual rho)) pre post :=
  rfl

/-- The statement of the artificial instance at IronwoodJoinSplit with two inputs: the real game and
the simulated game of `joinSplit2_pallas_rom_numeric_successOnly_finite_security_of_le`, at the
choices below, are within `1 / 2 ^ 149`, for the cap `c` and the observer `pre`, `post`.

What is of the opening at IronwoodJoinSplit with two inputs: the geometry `Geometry.joinSplit2`, the
placement `joinSplit2S`, the data layout `joinSplit2Layout`, the pivots, trees of `2 ^ 18` and
`2 ^ 17` columns, the bits `joinSplit2Bits` of the 18 searches of the opening, and the caps of the
model.

What is of the old key of `2 ^ 15` words, **and not of a production relation**: the profile
`Profile.recovery [2, 3, 4, 5, 3] 0` of the single relation of the revision `aebabca8`, with its
`715` samples of the step list, the sites `recoverySteps` with their `356` searches of the compact
proof and `40` of the circuit transcript, the first pad address `3703040` of its fixture, 44 data
columns, `30049` witness words of `2 ^ 7` bits, and the Pallas base field. So the relation of the
instance is a miniature placed in the opening of IronwoodJoinSplit with two inputs, with as many
committed words as the key: its `30049` witness words are `30916` committed words, which fill the
`242` blocks of `hblocks`. The witness is zero-padded beyond the fixture, whose pads end at word
`29364` (`BridgeRunRecovery.lean`), to `30049` words, so that the committed words fill the blocks of
the key. The instances at the profiles of the production keys are in `KeyProfilesRom.lean`.

What is artificial, as at `FinalInstance.FinalInstanceStatement`: the statement and the witness are
`Unit` and the relation is `True`; the binary circuit is `emptyCircuit` with zero weights; the
Pallas side has no slot and no limb, and its gate is zero; the bits of the witness are `false`; the
header is the binding points alone (`pointsReading`); the encodings and the Merkle paths are empty;
the quadratic coefficient is `0`, the generator `1`, `Why` is `Unit`; the basis is any trace-dual
basis. -/
def JoinSplit2InstanceStatement (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : Prop :=
  EventClose (joinSplit2InstanceReal basis dual rho c pre post) (joinSplit2InstanceSim basis dual
    rho c pre post)
    (1 / 2 ^ 149)

/-- **The hypotheses of the zero-knowledge statement at IronwoodJoinSplit with two inputs, in the
circuit-fact form, hold together.** For a trace-dual basis, at most `2 ^ 10` attempts and an
observer that asks each oracle at most `2 ^ 64` times in each phase, `JoinSplit2InstanceStatement`
holds. The proof applies `joinSplit2_pallas_rom_numeric_successOnly_finite_security_of_le` and
proves each of its other hypotheses for the choices listed at `JoinSplit2InstanceStatement`:
`KeyNumbers` (`recovery_keyNumbers`), the limbs, `hshape`, `hread`, `hcirc`, `hrel`, the header, the
encodings, and `hT` with the counts `356 ≤ 357` and `40 ≤ 40` (`recoverySteps_sized_profile`).

It is a consistency check. `hread`, `hcirc` and `hrel` hold because the circuit has no gate and the
Pallas gate is zero; nothing follows for a circuit that constrains its bits. The profile is that of
the old single relation, not of a production relation. -/
theorem joinSplit2_instance_rom_numeric_successOnly_finite_security
    (D : DualBasis 128 (fun x i => Trace.tr 128 (dual i * x)) basis dual rho) {c : ℕ}
    (hc : c ≤ 2 ^ 10) {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    JoinSplit2InstanceStatement basis dual rho c pre post := by
  have Ft := recovery_fits_fixture (groups := [2, 3, 4, 5, 3]) (slackBits := 0) (W := 3703040)
    (by norm_num) (by norm_num)
  have hend : (recoveryAddresses 3703040).endBit ≤ 30049 * 2 ^ 7 := by
    rw [recoveryAddresses_endWord 3703040 (by norm_num) (by norm_num)]
    norm_num
  exact joinSplit2_pallas_rom_numeric_successOnly_finite_security_of_le
    (Fp := PallasBaseField) (Stmt := Unit) (Wit := Unit) (p := Profile.recovery [2, 3, 4, 5, 3] 0)
    (pointsReading (Stmt := Unit) Geometry.joinSplit2) (fun _ => 0) Unit (recoveryAddresses 3703040)
      30049 7
    (fun x i => Trace.tr 128 (dual i * x)) basis dual rho 1 44 (fun _ _ _ => false) pallasCanon
    20 13 0 (fun _ => []) (fun _ _ => ⟨fun _ => 0, 0, fun _ _ _ _ => 0⟩) (fun _ => emptyCircuit)
    (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ => []) (fun _ _ => []) (fun _ => [])
    (fun _ => []) recoverySteps [] [] (fun _ _ _ => []) (fun _ _ => []) (fun _ _ => [])
    (fun _ => []) (Satisfies := fun _ _ => True) joinSplit2_instance_blocks
    (recovery_keyNumbers 3703040 0 Ft) D (show 2 ^ 7 ≤ 128 by norm_num)
    (show 7 ≤ 22 by norm_num) hend
    (by decide +kernel) (by simp) (by simp) (by simp) (by simp) (by simp)
    (fun _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit]⟩)
    (fun _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit], by simp [emptyCircuit],
      by simp [emptyCircuit]⟩)
    (fun _ _ _ _ _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit]⟩)
    (by
      intro cx w _ e
      change gateSum [2, 3, 4, 5, 3] 15 _ = _
      simp [gateSum, Gate.table, Gate.linear, Finset.sum_range_succ])
    (pointsReading_hall Geometry.joinSplit2) (by simp) (by simp) (recoverySteps_sized_profile 0)
    (hinokiCompactBits_length_le.trans (by norm_num : 357 ≤ 357)) (by norm_num) instance_samples_le
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (x := ()) (w := ()) trivial hc hpre
    hpost hQ₁ hQ₃

/-- **The real game of the artificial instance at IronwoodJoinSplit with two inputs publishes.** For
a trace-dual basis, `c ≤ 2 ^ 10` attempts and an observer that asks each oracle at most `2 ^ 64`
times before the proof and reports whether it got one, the prover of the instance publishes no proof
with probability at most `(101 / 10 ^ 6) ^ c + 1 / 2 ^ 149`. It is
`joinSplit2_pallas_rom_exhaustion_tier2_prob_le` at the key of `JoinSplit2InstanceStatement`, with
every hypothesis proved: those of `joinSplit2_instance_rom_numeric_successOnly_finite_security`, and
the searches of the compact proof of at most 9 bits, the one sacrifice with a Pallas challenge and
the 18 with a challenge of `F128` of the profile (`recovery_stopCounts`), and the size
`PALLAS_BASE_CARD` of the Pallas base field between `2 ^ 128` and `2 ^ 256`.

So the hypotheses of the zero-knowledge statement and of the completeness statement at
IronwoodJoinSplit with two inputs hold together, and the two games are not both silent. It is a
consistency check on an artificial key. -/
theorem joinSplit2_instance_exhaustion_tier2_prob_le
    (D : DualBasis 128 (fun x i => Trace.tr 128 (dual i * x)) basis dual rho) {c : ℕ}
    (hc : c ≤ 2 ^ 10) {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (joinSplit2InstanceReal basis dual rho c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (101 / 10 ^ 6) ^ c + 1 / 2 ^ 149 := by
  have Ft := recovery_fits_fixture (groups := [2, 3, 4, 5, 3]) (slackBits := 0) (W := 3703040)
    (by norm_num) (by norm_num)
  have hend : (recoveryAddresses 3703040).endBit ≤ 30049 * 2 ^ 7 := by
    rw [recoveryAddresses_endWord 3703040 (by norm_num) (by norm_num)]
    norm_num
  have : NeZero PALLAS_BASE_CARD := ⟨by decide⟩
  exact joinSplit2_pallas_rom_exhaustion_tier2_prob_le
    (Fp := PallasBaseField) (Stmt := Unit) (Wit := Unit) (p := Profile.recovery [2, 3, 4, 5, 3] 0)
    (pointsReading (Stmt := Unit) Geometry.joinSplit2) (fun _ => 0) Unit (recoveryAddresses 3703040)
      30049 7
    (fun x i => Trace.tr 128 (dual i * x)) basis dual rho 1 44 (fun _ _ _ => false) pallasCanon
    20 13 0 (fun _ => []) (fun _ _ => ⟨fun _ => 0, 0, fun _ _ _ _ => 0⟩) (fun _ => emptyCircuit)
    (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ => []) (fun _ _ => []) (fun _ => [])
    (fun _ => []) recoverySteps [] [] (fun _ _ _ => []) (fun _ _ => []) (fun _ _ => [])
    (fun _ => []) (Satisfies := fun _ _ => True) joinSplit2_instance_blocks
    (recovery_keyNumbers 3703040 0 Ft) D (show 2 ^ 7 ≤ 128 by norm_num)
    (show 7 ≤ 22 by norm_num) hend
    (by decide +kernel) (by simp) (by simp) (by simp) (by simp) (by simp)
    (fun _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit]⟩)
    (fun _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit], by simp [emptyCircuit],
      by simp [emptyCircuit]⟩)
    (fun _ _ _ _ _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit]⟩)
    (by
      intro cx w _ e
      change gateSum [2, 3, 4, 5, 3] 15 _ = _
      simp [gateSum, Gate.table, Gate.linear, Finset.sum_range_succ])
    (pointsReading_hall Geometry.joinSplit2) (by simp) (by simp) (recoverySteps_sized_profile 0)
    (hinokiCompactBits_length_le.trans (by norm_num : 357 ≤ 357)) (by norm_num) hinokiCompactBits_le
    instance_samples_le instance_stops.1 instance_stops.2
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (x := ()) (w := ()) trivial
    PALLAS_BASE_CARD (ZMod.card _) (by decide +kernel) (by decide +kernel) hc hpre hQ₁

/-- **The simulator of the artificial instance at IronwoodJoinSplit with two inputs returns a view
for some randomness.** `joinSplit2_sim_view_exists` at the key of `JoinSplit2InstanceStatement`: one
attempt of the simulator fails with probability at most `101 / 10 ^ 6`. No hypothesis is left, not
even the trace-dual basis: the simulator reads no witness and no table. -/
theorem joinSplit2_instance_sim_view_exists : ∃ ρ, joinSplit2InstanceSimView basis dual rho ρ ≠ none
  := by
  have : NeZero PALLAS_BASE_CARD := ⟨by decide⟩
  exact joinSplit2_sim_view_exists (P := joinSplit2InstanceCompiled basis dual rho) (fun _ => 0)
    Unit
    recoverySteps [] [] (fun _ _ _ => []) (fun _ _ => []) (fun _ _ => []) (fun _ => [])
    (pointsReading (Stmt := Unit) Geometry.joinSplit2) (fun _ => []) (fun _ => [])
    joinSplit2_instance_blocks (recoverySteps_sized_profile 0)
    (hinokiCompactBits_length_le.trans (by norm_num : 357 ≤ 357)) (by norm_num) hinokiCompactBits_le
    instance_stops.1 instance_stops.2 () PALLAS_BASE_CARD (ZMod.card _) (by decide +kernel)
    (by decide +kernel)

end JoinSplit2Instance

/-- **The hypotheses of the zero-knowledge statement and of the completeness statement at
IronwoodJoinSplit with two inputs, in the circuit-fact form, hold together, and the simulator
returns a view.** There is a trace-dual basis for which, at the artificial key of
`JoinSplit2InstanceStatement`:

* the real game and the simulated game are within `1 / 2 ^ 149`, for every cap `c ≤ 2 ^ 10` and
  every observer that asks each oracle at most `2 ^ 64` times in each phase;
* the real game publishes no proof with probability at most `(101 / 10 ^ 6) ^ c + 1 / 2 ^ 149`;
* the simulator returns a view for some randomness.

The basis is that of `Checks.exists_dualBasis`, so it is not computed. It is a consistency check of
the hypotheses of `joinSplit2_pallas_rom_numeric_successOnly_finite_security_of_le` and of
`joinSplit2_pallas_rom_exhaustion_tier2_prob_le`, and nothing more: the opening is that of
IronwoodJoinSplit with two inputs, the profile and the sites of the step list are those of the old
single relation (not of a production relation), the circuit constrains nothing, and there is one
witness. -/
theorem exists_joinSplit2_instance :
    ∃ (basis dual : Fin 128 → F128) (rho : F128),
      DualBasis 128 (fun x i => Trace.tr 128 (dual i * x)) basis dual rho ∧
        (∀ {Aux γ : Type} {c : ℕ}, c ≤ 2 ^ 10 → ∀ {q₁ q₃ : Blake2sOracle → ℕ}
          {pre : Blake2sComp Aux} {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ},
          pre.QueryBound q₁ → (∀ o aux, (post o aux).QueryBound q₃) → (∀ j, q₁ j ≤ 2 ^ 64) →
          (∀ j, q₃ j ≤ 2 ^ 64) → JoinSplit2InstanceStatement basis dual rho c pre post) ∧
        (∀ {Aux : Type} {c : ℕ}, c ≤ 2 ^ 10 → ∀ {q₁ : Blake2sOracle → ℕ}
          {pre : Blake2sComp Aux}, pre.QueryBound q₁ → (∀ j, q₁ j ≤ 2 ^ 64) →
          (joinSplit2InstanceReal basis dual rho c pre
              fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
            (101 / 10 ^ 6) ^ c + 1 / 2 ^ 149) ∧
        ∃ ρ, joinSplit2InstanceSimView basis dual rho ρ ≠ none := by
  obtain ⟨basis, dual, rho, D, -⟩ := exists_dualBasis (B := F128) (n := 128) F128.card
  exact ⟨basis, dual, rho, D,
    fun hc _ _ _ _ hpre hpost hQ₁ hQ₃ =>
      joinSplit2_instance_rom_numeric_successOnly_finite_security basis dual rho D hc hpre hpost hQ₁
        hQ₃,
    fun hc _ _ hpre hQ₁ => joinSplit2_instance_exhaustion_tier2_prob_le basis dual rho D hc hpre
      hQ₁,
    joinSplit2_instance_sim_view_exists basis dual rho⟩

end KeyInstance

/-! ## The artificial instance at OrchardRecovery -/

namespace KeyInstance

open FinalInstance CompElliptic.Fields.Pasta

/-- The committed words of the artificial instance at OrchardRecovery fill the `270` blocks of the
opening: `33658` witness words of the profile of the old key are `34525` committed words, the data
words of the key at `9e958c4c`. -/
theorem orchardRecovery_instance_blocks :
    (dataWords (Profile.recovery [2, 3, 4, 5, 3] 0) 33658 + 127) / 128 = 270 := by
  have h := recovery_dataWords [2, 3, 4, 5, 3] 0 33658
  omega

section OrchardRecoveryInstance

variable (basis dual : Fin 128 → F128) (rho : F128) {Aux γ : Type}

/-- The compiled relation of the artificial instance at OrchardRecovery: the model of the Pallas
side at the pad addresses of the fixture of the old key, for the empty circuit, the zero gate
and no limb. -/
noncomputable def orchardRecoveryInstanceCompiled :
    Compiled (Profile.recovery [2, 3, 4, 5, 3] 0) PallasBaseField Fp64.Fq2 Unit
      ((Fin Geometry.orchardRecovery.pins → F128) × (Fin Geometry.orchardRecovery.pins → F128))
      (Fin Geometry.orchardRecovery.pins → F128) :=
  PadAddresses.pallasCompiled (Wit := Unit) (recoveryAddresses 3703040) 33658 7
    (fun x i => Trace.tr 128 (dual i * x)) basis dual rho 1 fq2Quadratic 44
    (fun _ _ _ => false) pallasCanon 20 13 0 (fun _ => [])
    (fun _ _ => ⟨fun _ => 0, 0, fun _ _ _ _ => 0⟩) (fun _ => emptyCircuit) (fun _ _ _ => 0)
    (fun _ _ _ => 0)

/-- The real game of the artificial instance at OrchardRecovery: `orchardRecoveryPallasRealGame` at
the choices listed at `OrchardRecoveryInstanceStatement`, for the statement `()` and the witness
`()`. -/
noncomputable def orchardRecoveryInstanceReal (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  orchardRecoveryPallasRealGame (Fp := PallasBaseField) (Stmt := Unit) (Wit := Unit)
    (p := Profile.recovery [2, 3, 4, 5, 3] 0) (pointsReading (Stmt := Unit)
      Geometry.orchardRecovery)
    (fun _ => 0) Unit (recoveryAddresses 3703040) 33658 7
    (fun x i => Trace.tr 128 (dual i * x)) basis dual rho 1 44 (fun _ _ _ => false) pallasCanon
    20 13 0 (fun _ => []) (fun _ _ => ⟨fun _ => 0, 0, fun _ _ _ _ => 0⟩) (fun _ => emptyCircuit)
    (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ => []) (fun _ _ => []) (fun _ => [])
    (fun _ => []) recoverySteps [] [] (fun _ _ _ => []) (fun _ _ => []) (fun _ _ => [])
    (fun _ => []) (fun _ _ => True) orchardRecovery_instance_blocks () () c pre post

/-- The simulated game of the artificial instance at OrchardRecovery: `orchardRecoveryPallasSimGame`
at the same choices, for the statement `()`. -/
noncomputable def orchardRecoveryInstanceSim (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  orchardRecoveryPallasSimGame (Fp := PallasBaseField) (Stmt := Unit) (Wit := Unit)
    (p := Profile.recovery [2, 3, 4, 5, 3] 0) (pointsReading (Stmt := Unit)
      Geometry.orchardRecovery)
    (fun _ => 0) Unit (recoveryAddresses 3703040) 33658 7
    (fun x i => Trace.tr 128 (dual i * x)) basis dual rho 1 44 (fun _ _ _ => false) pallasCanon
    20 13 0 (fun _ => []) (fun _ _ => ⟨fun _ => 0, 0, fun _ _ _ _ => 0⟩) (fun _ => emptyCircuit)
    (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ => []) (fun _ _ => []) (fun _ => [])
    (fun _ => []) recoverySteps [] [] (fun _ _ _ => []) (fun _ _ => []) (fun _ _ => [])
    (fun _ => []) orchardRecovery_instance_blocks () c pre post

/-- One attempt of the simulator of the artificial instance at OrchardRecovery:
`orchardRecoverySimView` at the same choices, a function of the randomness of the simulator. -/
noncomputable def orchardRecoveryInstanceSimView :=
  orchardRecoverySimView (P := orchardRecoveryInstanceCompiled basis dual rho) (fun _ => 0) Unit
    recoverySteps
    [] []
    (fun _ _ _ => []) (fun _ _ => []) (fun _ _ => []) (fun _ => [])
    (pointsReading (Stmt := Unit) Geometry.orchardRecovery) (fun _ => []) (fun _ => [])
    orchardRecovery_instance_blocks ()

set_option maxRecDepth 8192 in
/-- The simulated game of the instance runs `orchardRecoveryInstanceSimView` at most `c` times: the
function of `orchardRecovery_instance_sim_view_exists` is the simulator of the game. -/
theorem orchardRecoveryInstanceSim_eq_run (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    orchardRecoveryInstanceSim basis dual rho c pre post =
      fsPlainSimGame
        (blake2sPlainLayoutFormat₃
          ((keyWorkChains Geometry.orchardRecovery 64 64 recoverySteps 128 recovery16Bits
            (pointsReading (Stmt := Unit) Geometry.orchardRecovery).nh [] []
            (fun _ _ _ => []) (fun _ _ => []) (fun _ _ => []) (fun _ => [])).plainRules.layout
              18 17)
          (fun _ _ => []) (fun _ _ => [])) plainLeafBytes c
        ((uniform _).map (orchardRecoveryInstanceSimView basis dual rho)) pre post :=
  rfl

/-- The statement of the artificial instance at OrchardRecovery: the real game and the simulated
game of `orchardRecovery_pallas_rom_numeric_successOnly_finite_security_of_le`, at the choices
below, are within `1 / 2 ^ 149`, for the cap `c` and the observer `pre`, `post`.

What is of the opening at OrchardRecovery: the geometry `Geometry.orchardRecovery`, the placement
`orchardRecoveryS`, the data layout `orchardRecoveryLayout`, the pivots, trees of `2 ^ 18` and
`2 ^ 17` columns, the bits `recovery16Bits` of the 18 searches of the opening, and the caps of the
model.

What is of the old key of `2 ^ 15` words, **and not of a production relation**: the profile
`Profile.recovery [2, 3, 4, 5, 3] 0` of the single relation of the revision `aebabca8`, with its
`715` samples of the step list, the sites `recoverySteps` with their `356` searches of the compact
proof and `40` of the circuit transcript, the first pad address `3703040` of its fixture, 44 data
columns, `33658` witness words of `2 ^ 7` bits, and the Pallas base field. So the relation of the
instance is a miniature placed in the opening of OrchardRecovery, with as many committed words as
the key: its `33658` witness words are `34525` committed words, which fill the `270` blocks of
`hblocks`. The witness is zero-padded beyond the fixture, whose pads end at word `29364`
(`BridgeRunRecovery.lean`), to `33658` words, so that the committed words fill the blocks of the
key. The instances at the profiles of the production keys are in `KeyProfilesRom.lean`.

What is artificial, as at `FinalInstance.FinalInstanceStatement`: the statement and the witness are
`Unit` and the relation is `True`; the binary circuit is `emptyCircuit` with zero weights; the
Pallas side has no slot and no limb, and its gate is zero; the bits of the witness are `false`; the
header is the binding points alone (`pointsReading`); the encodings and the Merkle paths are empty;
the quadratic coefficient is `0`, the generator `1`, `Why` is `Unit`; the basis is any trace-dual
basis. -/
def OrchardRecoveryInstanceStatement (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : Prop :=
  EventClose (orchardRecoveryInstanceReal basis dual rho c pre post) (orchardRecoveryInstanceSim
    basis dual
    rho c pre post)
    (1 / 2 ^ 149)

/-- **The hypotheses of the zero-knowledge statement at OrchardRecovery, in the circuit-fact form,
hold together.** For a trace-dual basis, at most `2 ^ 10` attempts and an observer that asks each
oracle at most `2 ^ 64` times in each phase, `OrchardRecoveryInstanceStatement` holds. The proof
applies `orchardRecovery_pallas_rom_numeric_successOnly_finite_security_of_le` and proves each of
its other hypotheses for the choices listed at `OrchardRecoveryInstanceStatement`: `KeyNumbers`
(`recovery_keyNumbers`), the limbs, `hshape`, `hread`, `hcirc`, `hrel`, the header, the encodings,
and `hT` with the counts `356 ≤ 369` and `40 ≤ 41` (`recoverySteps_sized_profile`).

It is a consistency check. `hread`, `hcirc` and `hrel` hold because the circuit has no gate and the
Pallas gate is zero; nothing follows for a circuit that constrains its bits. The profile is that of
the old single relation, not of a production relation. -/
theorem orchardRecovery_instance_rom_numeric_successOnly_finite_security
    (D : DualBasis 128 (fun x i => Trace.tr 128 (dual i * x)) basis dual rho) {c : ℕ}
    (hc : c ≤ 2 ^ 10) {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    OrchardRecoveryInstanceStatement basis dual rho c pre post := by
  have Ft := recovery_fits_fixture (groups := [2, 3, 4, 5, 3]) (slackBits := 0) (W := 3703040)
    (by norm_num) (by norm_num)
  have hend : (recoveryAddresses 3703040).endBit ≤ 33658 * 2 ^ 7 := by
    rw [recoveryAddresses_endWord 3703040 (by norm_num) (by norm_num)]
    norm_num
  exact orchardRecovery_pallas_rom_numeric_successOnly_finite_security_of_le
    (Fp := PallasBaseField) (Stmt := Unit) (Wit := Unit) (p := Profile.recovery [2, 3, 4, 5, 3] 0)
    (pointsReading (Stmt := Unit) Geometry.orchardRecovery) (fun _ => 0) Unit (recoveryAddresses
      3703040)
      33658 7
    (fun x i => Trace.tr 128 (dual i * x)) basis dual rho 1 44 (fun _ _ _ => false) pallasCanon
    20 13 0 (fun _ => []) (fun _ _ => ⟨fun _ => 0, 0, fun _ _ _ _ => 0⟩) (fun _ => emptyCircuit)
    (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ => []) (fun _ _ => []) (fun _ => [])
    (fun _ => []) recoverySteps [] [] (fun _ _ _ => []) (fun _ _ => []) (fun _ _ => [])
    (fun _ => []) (Satisfies := fun _ _ => True) orchardRecovery_instance_blocks
    (recovery_keyNumbers 3703040 0 Ft) D (show 2 ^ 7 ≤ 128 by norm_num)
    (show 7 ≤ 22 by norm_num) hend
    (by decide +kernel) (by simp) (by simp) (by simp) (by simp) (by simp)
    (fun _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit]⟩)
    (fun _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit], by simp [emptyCircuit],
      by simp [emptyCircuit]⟩)
    (fun _ _ _ _ _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit]⟩)
    (by
      intro cx w _ e
      change gateSum [2, 3, 4, 5, 3] 15 _ = _
      simp [gateSum, Gate.table, Gate.linear, Finset.sum_range_succ])
    (pointsReading_hall Geometry.orchardRecovery) (by simp) (by simp) (recoverySteps_sized_profile
      0)
    (hinokiCompactBits_length_le.trans (by norm_num : 357 ≤ 369)) (by norm_num) instance_samples_le
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (x := ()) (w := ()) trivial hc hpre
    hpost hQ₁ hQ₃

/-- **The real game of the artificial instance at OrchardRecovery publishes.** For a trace-dual
basis, `c ≤ 2 ^ 10` attempts and an observer that asks each oracle at most `2 ^ 64` times before the
proof and reports whether it got one, the prover of the instance publishes no proof with probability
at most `(115 / 10 ^ 6) ^ c + 1 / 2 ^ 149`. It is
`orchardRecovery_pallas_rom_exhaustion_tier2_prob_le` at the key of
`OrchardRecoveryInstanceStatement`, with every hypothesis proved: those of
`orchardRecovery_instance_rom_numeric_successOnly_finite_security`, and the searches of the compact
proof of at most 9 bits, the one sacrifice with a Pallas challenge and the 18 with a challenge of
`F128` of the profile (`recovery_stopCounts`), and the size `PALLAS_BASE_CARD` of the Pallas base
field between `2 ^ 128` and `2 ^ 256`.

So the hypotheses of the zero-knowledge statement and of the completeness statement at
OrchardRecovery hold together, and the two games are not both silent. It is a consistency check on
an artificial key. -/
theorem orchardRecovery_instance_exhaustion_tier2_prob_le
    (D : DualBasis 128 (fun x i => Trace.tr 128 (dual i * x)) basis dual rho) {c : ℕ}
    (hc : c ≤ 2 ^ 10) {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (orchardRecoveryInstanceReal basis dual rho c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (115 / 10 ^ 6) ^ c + 1 / 2 ^ 149 := by
  have Ft := recovery_fits_fixture (groups := [2, 3, 4, 5, 3]) (slackBits := 0) (W := 3703040)
    (by norm_num) (by norm_num)
  have hend : (recoveryAddresses 3703040).endBit ≤ 33658 * 2 ^ 7 := by
    rw [recoveryAddresses_endWord 3703040 (by norm_num) (by norm_num)]
    norm_num
  have : NeZero PALLAS_BASE_CARD := ⟨by decide⟩
  exact orchardRecovery_pallas_rom_exhaustion_tier2_prob_le
    (Fp := PallasBaseField) (Stmt := Unit) (Wit := Unit) (p := Profile.recovery [2, 3, 4, 5, 3] 0)
    (pointsReading (Stmt := Unit) Geometry.orchardRecovery) (fun _ => 0) Unit (recoveryAddresses
      3703040)
      33658 7
    (fun x i => Trace.tr 128 (dual i * x)) basis dual rho 1 44 (fun _ _ _ => false) pallasCanon
    20 13 0 (fun _ => []) (fun _ _ => ⟨fun _ => 0, 0, fun _ _ _ _ => 0⟩) (fun _ => emptyCircuit)
    (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ => []) (fun _ _ => []) (fun _ => [])
    (fun _ => []) recoverySteps [] [] (fun _ _ _ => []) (fun _ _ => []) (fun _ _ => [])
    (fun _ => []) (Satisfies := fun _ _ => True) orchardRecovery_instance_blocks
    (recovery_keyNumbers 3703040 0 Ft) D (show 2 ^ 7 ≤ 128 by norm_num)
    (show 7 ≤ 22 by norm_num) hend
    (by decide +kernel) (by simp) (by simp) (by simp) (by simp) (by simp)
    (fun _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit]⟩)
    (fun _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit], by simp [emptyCircuit],
      by simp [emptyCircuit]⟩)
    (fun _ _ _ _ _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit]⟩)
    (by
      intro cx w _ e
      change gateSum [2, 3, 4, 5, 3] 15 _ = _
      simp [gateSum, Gate.table, Gate.linear, Finset.sum_range_succ])
    (pointsReading_hall Geometry.orchardRecovery) (by simp) (by simp) (recoverySteps_sized_profile
      0)
    (hinokiCompactBits_length_le.trans (by norm_num : 357 ≤ 369)) (by norm_num) hinokiCompactBits_le
    instance_samples_le instance_stops.1 instance_stops.2
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (x := ()) (w := ()) trivial
    PALLAS_BASE_CARD (ZMod.card _) (by decide +kernel) (by decide +kernel) hc hpre hQ₁

/-- **The simulator of the artificial instance at OrchardRecovery returns a view for some
randomness.** `orchardRecovery_sim_view_exists` at the key of `OrchardRecoveryInstanceStatement`:
one attempt of the simulator fails with probability at most `115 / 10 ^ 6`. No hypothesis is left,
not even the trace-dual basis: the simulator reads no witness and no table. -/
theorem orchardRecovery_instance_sim_view_exists : ∃ ρ, orchardRecoveryInstanceSimView basis dual
    rho ρ ≠ none
  := by
  have : NeZero PALLAS_BASE_CARD := ⟨by decide⟩
  exact orchardRecovery_sim_view_exists (P := orchardRecoveryInstanceCompiled basis dual rho) (fun _
    => 0)
    Unit
    recoverySteps [] [] (fun _ _ _ => []) (fun _ _ => []) (fun _ _ => []) (fun _ => [])
    (pointsReading (Stmt := Unit) Geometry.orchardRecovery) (fun _ => []) (fun _ => [])
    orchardRecovery_instance_blocks (recoverySteps_sized_profile 0)
    (hinokiCompactBits_length_le.trans (by norm_num : 357 ≤ 369)) (by norm_num) hinokiCompactBits_le
    instance_stops.1 instance_stops.2 () PALLAS_BASE_CARD (ZMod.card _) (by decide +kernel)
    (by decide +kernel)

end OrchardRecoveryInstance

/-- **The hypotheses of the zero-knowledge statement and of the completeness statement at
OrchardRecovery, in the circuit-fact form, hold together, and the simulator returns a view.** There
is a trace-dual basis for which, at the artificial key of `OrchardRecoveryInstanceStatement`:

* the real game and the simulated game are within `1 / 2 ^ 149`, for every cap `c ≤ 2 ^ 10` and
  every observer that asks each oracle at most `2 ^ 64` times in each phase;
* the real game publishes no proof with probability at most `(115 / 10 ^ 6) ^ c + 1 / 2 ^ 149`;
* the simulator returns a view for some randomness.

The basis is that of `Checks.exists_dualBasis`, so it is not computed. It is a consistency check of
the hypotheses of `orchardRecovery_pallas_rom_numeric_successOnly_finite_security_of_le` and of
`orchardRecovery_pallas_rom_exhaustion_tier2_prob_le`, and nothing more: the opening is that of
OrchardRecovery, the profile and the sites of the step list are those of the old single relation
(not of a production relation), the circuit constrains nothing, and there is one witness. -/
theorem exists_orchardRecovery_instance :
    ∃ (basis dual : Fin 128 → F128) (rho : F128),
      DualBasis 128 (fun x i => Trace.tr 128 (dual i * x)) basis dual rho ∧
        (∀ {Aux γ : Type} {c : ℕ}, c ≤ 2 ^ 10 → ∀ {q₁ q₃ : Blake2sOracle → ℕ}
          {pre : Blake2sComp Aux} {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ},
          pre.QueryBound q₁ → (∀ o aux, (post o aux).QueryBound q₃) → (∀ j, q₁ j ≤ 2 ^ 64) →
          (∀ j, q₃ j ≤ 2 ^ 64) → OrchardRecoveryInstanceStatement basis dual rho c pre post) ∧
        (∀ {Aux : Type} {c : ℕ}, c ≤ 2 ^ 10 → ∀ {q₁ : Blake2sOracle → ℕ}
          {pre : Blake2sComp Aux}, pre.QueryBound q₁ → (∀ j, q₁ j ≤ 2 ^ 64) →
          (orchardRecoveryInstanceReal basis dual rho c pre
              fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
            (115 / 10 ^ 6) ^ c + 1 / 2 ^ 149) ∧
        ∃ ρ, orchardRecoveryInstanceSimView basis dual rho ρ ≠ none := by
  obtain ⟨basis, dual, rho, D, -⟩ := exists_dualBasis (B := F128) (n := 128) F128.card
  exact ⟨basis, dual, rho, D,
    fun hc _ _ _ _ hpre hpost hQ₁ hQ₃ =>
      orchardRecovery_instance_rom_numeric_successOnly_finite_security basis dual rho D hc hpre
        hpost hQ₁
        hQ₃,
    fun hc _ _ hpre hQ₁ => orchardRecovery_instance_exhaustion_tier2_prob_le basis dual rho D hc
      hpre
      hQ₁,
    orchardRecovery_instance_sim_view_exists basis dual rho⟩

end KeyInstance

/-! ## The artificial instance at SaplingRecovery -/

namespace KeyInstance

open FinalInstance CompElliptic.Fields.Pasta

/-- The committed words of the artificial instance at SaplingRecovery fill the `406` blocks of the
opening: `51064` witness words of the profile of the old key are `51931` committed words, the data
words of the key at `9e958c4c`. -/
theorem saplingRecovery_instance_blocks :
    (dataWords (Profile.recovery [2, 3, 4, 5, 3] 0) 51064 + 127) / 128 = 406 := by
  have h := recovery_dataWords [2, 3, 4, 5, 3] 0 51064
  omega

section SaplingRecoveryInstance

variable (basis dual : Fin 128 → F128) (rho : F128) {Aux γ : Type}

/-- The compiled relation of the artificial instance at SaplingRecovery: the model of the Pallas
side at the pad addresses of the fixture of the old key, for the empty circuit, the zero gate
and no limb. -/
noncomputable def saplingRecoveryInstanceCompiled :
    Compiled (Profile.recovery [2, 3, 4, 5, 3] 0) PallasBaseField Fp64.Fq2 Unit
      ((Fin Geometry.saplingRecovery.pins → F128) × (Fin Geometry.saplingRecovery.pins → F128))
      (Fin Geometry.saplingRecovery.pins → F128) :=
  PadAddresses.pallasCompiled (Wit := Unit) (recoveryAddresses 3703040) 51064 7
    (fun x i => Trace.tr 128 (dual i * x)) basis dual rho 1 fq2Quadratic 44
    (fun _ _ _ => false) pallasCanon 20 13 0 (fun _ => [])
    (fun _ _ => ⟨fun _ => 0, 0, fun _ _ _ _ => 0⟩) (fun _ => emptyCircuit) (fun _ _ _ => 0)
    (fun _ _ _ => 0)

/-- The real game of the artificial instance at SaplingRecovery: `saplingRecoveryPallasRealGame` at
the choices listed at `SaplingRecoveryInstanceStatement`, for the statement `()` and the witness
`()`. -/
noncomputable def saplingRecoveryInstanceReal (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  saplingRecoveryPallasRealGame (Fp := PallasBaseField) (Stmt := Unit) (Wit := Unit)
    (p := Profile.recovery [2, 3, 4, 5, 3] 0) (pointsReading (Stmt := Unit)
      Geometry.saplingRecovery)
    (fun _ => 0) Unit (recoveryAddresses 3703040) 51064 7
    (fun x i => Trace.tr 128 (dual i * x)) basis dual rho 1 44 (fun _ _ _ => false) pallasCanon
    20 13 0 (fun _ => []) (fun _ _ => ⟨fun _ => 0, 0, fun _ _ _ _ => 0⟩) (fun _ => emptyCircuit)
    (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ => []) (fun _ _ => []) (fun _ => [])
    (fun _ => []) recoverySteps [] [] (fun _ _ _ => []) (fun _ _ => []) (fun _ _ => [])
    (fun _ => []) (fun _ _ => True) saplingRecovery_instance_blocks () () c pre post

/-- The simulated game of the artificial instance at SaplingRecovery: `saplingRecoveryPallasSimGame`
at the same choices, for the statement `()`. -/
noncomputable def saplingRecoveryInstanceSim (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  saplingRecoveryPallasSimGame (Fp := PallasBaseField) (Stmt := Unit) (Wit := Unit)
    (p := Profile.recovery [2, 3, 4, 5, 3] 0) (pointsReading (Stmt := Unit)
      Geometry.saplingRecovery)
    (fun _ => 0) Unit (recoveryAddresses 3703040) 51064 7
    (fun x i => Trace.tr 128 (dual i * x)) basis dual rho 1 44 (fun _ _ _ => false) pallasCanon
    20 13 0 (fun _ => []) (fun _ _ => ⟨fun _ => 0, 0, fun _ _ _ _ => 0⟩) (fun _ => emptyCircuit)
    (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ => []) (fun _ _ => []) (fun _ => [])
    (fun _ => []) recoverySteps [] [] (fun _ _ _ => []) (fun _ _ => []) (fun _ _ => [])
    (fun _ => []) saplingRecovery_instance_blocks () c pre post

/-- One attempt of the simulator of the artificial instance at SaplingRecovery:
`saplingRecoverySimView` at the same choices, a function of the randomness of the simulator. -/
noncomputable def saplingRecoveryInstanceSimView :=
  saplingRecoverySimView (P := saplingRecoveryInstanceCompiled basis dual rho) (fun _ => 0) Unit
    recoverySteps
    [] []
    (fun _ _ _ => []) (fun _ _ => []) (fun _ _ => []) (fun _ => [])
    (pointsReading (Stmt := Unit) Geometry.saplingRecovery) (fun _ => []) (fun _ => [])
    saplingRecovery_instance_blocks ()

set_option maxRecDepth 8192 in
/-- The simulated game of the instance runs `saplingRecoveryInstanceSimView` at most `c` times: the
function of `saplingRecovery_instance_sim_view_exists` is the simulator of the game. -/
theorem saplingRecoveryInstanceSim_eq_run (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    saplingRecoveryInstanceSim basis dual rho c pre post =
      fsPlainSimGame
        (blake2sPlainLayoutFormat₃
          ((keyWorkChains Geometry.saplingRecovery 64 64 recoverySteps 128 recovery16Bits
            (pointsReading (Stmt := Unit) Geometry.saplingRecovery).nh [] []
            (fun _ _ _ => []) (fun _ _ => []) (fun _ _ => []) (fun _ => [])).plainRules.layout
              18 17)
          (fun _ _ => []) (fun _ _ => [])) plainLeafBytes c
        ((uniform _).map (saplingRecoveryInstanceSimView basis dual rho)) pre post :=
  rfl

/-- The statement of the artificial instance at SaplingRecovery: the real game and the simulated
game of `saplingRecovery_pallas_rom_numeric_successOnly_finite_security_of_le`, at the choices
below, are within `1 / 2 ^ 149`, for the cap `c` and the observer `pre`, `post`.

What is of the opening at SaplingRecovery: the geometry `Geometry.saplingRecovery`, the placement
`saplingRecoveryS`, the data layout `saplingRecoveryLayout`, the pivots, trees of `2 ^ 18` and
`2 ^ 17` columns, the bits `recovery16Bits` of the 18 searches of the opening, and the caps of the
model.

What is of the old key of `2 ^ 15` words, **and not of a production relation**: the profile
`Profile.recovery [2, 3, 4, 5, 3] 0` of the single relation of the revision `aebabca8`, with its
`715` samples of the step list, the sites `recoverySteps` with their `356` searches of the compact
proof and `40` of the circuit transcript, the first pad address `3703040` of its fixture, 44 data
columns, `51064` witness words of `2 ^ 7` bits, and the Pallas base field. So the relation of the
instance is a miniature placed in the opening of SaplingRecovery, with as many committed words as
the key: its `51064` witness words are `51931` committed words, which fill the `406` blocks of
`hblocks`. The witness is zero-padded beyond the fixture, whose pads end at word `29364`
(`BridgeRunRecovery.lean`), to `51064` words, so that the committed words fill the blocks of the
key. The instances at the profiles of the production keys are in `KeyProfilesRom.lean`.

What is artificial, as at `FinalInstance.FinalInstanceStatement`: the statement and the witness are
`Unit` and the relation is `True`; the binary circuit is `emptyCircuit` with zero weights; the
Pallas side has no slot and no limb, and its gate is zero; the bits of the witness are `false`; the
header is the binding points alone (`pointsReading`); the encodings and the Merkle paths are empty;
the quadratic coefficient is `0`, the generator `1`, `Why` is `Unit`; the basis is any trace-dual
basis. -/
def SaplingRecoveryInstanceStatement (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : Prop :=
  EventClose (saplingRecoveryInstanceReal basis dual rho c pre post) (saplingRecoveryInstanceSim
    basis dual
    rho c pre post)
    (1 / 2 ^ 149)

/-- **The hypotheses of the zero-knowledge statement at SaplingRecovery, in the circuit-fact form,
hold together.** For a trace-dual basis, at most `2 ^ 10` attempts and an observer that asks each
oracle at most `2 ^ 64` times in each phase, `SaplingRecoveryInstanceStatement` holds. The proof
applies `saplingRecovery_pallas_rom_numeric_successOnly_finite_security_of_le` and proves each of
its other hypotheses for the choices listed at `SaplingRecoveryInstanceStatement`: `KeyNumbers`
(`recovery_keyNumbers`), the limbs, `hshape`, `hread`, `hcirc`, `hrel`, the header, the encodings,
and `hT` with the counts `356 ≤ 370` and `40 ≤ 43` (`recoverySteps_sized_profile`).

It is a consistency check. `hread`, `hcirc` and `hrel` hold because the circuit has no gate and the
Pallas gate is zero; nothing follows for a circuit that constrains its bits. The profile is that of
the old single relation, not of a production relation. -/
theorem saplingRecovery_instance_rom_numeric_successOnly_finite_security
    (D : DualBasis 128 (fun x i => Trace.tr 128 (dual i * x)) basis dual rho) {c : ℕ}
    (hc : c ≤ 2 ^ 10) {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    SaplingRecoveryInstanceStatement basis dual rho c pre post := by
  have Ft := recovery_fits_fixture (groups := [2, 3, 4, 5, 3]) (slackBits := 0) (W := 3703040)
    (by norm_num) (by norm_num)
  have hend : (recoveryAddresses 3703040).endBit ≤ 51064 * 2 ^ 7 := by
    rw [recoveryAddresses_endWord 3703040 (by norm_num) (by norm_num)]
    norm_num
  exact saplingRecovery_pallas_rom_numeric_successOnly_finite_security_of_le
    (Fp := PallasBaseField) (Stmt := Unit) (Wit := Unit) (p := Profile.recovery [2, 3, 4, 5, 3] 0)
    (pointsReading (Stmt := Unit) Geometry.saplingRecovery) (fun _ => 0) Unit (recoveryAddresses
      3703040)
      51064 7
    (fun x i => Trace.tr 128 (dual i * x)) basis dual rho 1 44 (fun _ _ _ => false) pallasCanon
    20 13 0 (fun _ => []) (fun _ _ => ⟨fun _ => 0, 0, fun _ _ _ _ => 0⟩) (fun _ => emptyCircuit)
    (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ => []) (fun _ _ => []) (fun _ => [])
    (fun _ => []) recoverySteps [] [] (fun _ _ _ => []) (fun _ _ => []) (fun _ _ => [])
    (fun _ => []) (Satisfies := fun _ _ => True) saplingRecovery_instance_blocks
    (recovery_keyNumbers 3703040 0 Ft) D (show 2 ^ 7 ≤ 128 by norm_num)
    (show 7 ≤ 22 by norm_num) hend
    (by decide +kernel) (by simp) (by simp) (by simp) (by simp) (by simp)
    (fun _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit]⟩)
    (fun _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit], by simp [emptyCircuit],
      by simp [emptyCircuit]⟩)
    (fun _ _ _ _ _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit]⟩)
    (by
      intro cx w _ e
      change gateSum [2, 3, 4, 5, 3] 15 _ = _
      simp [gateSum, Gate.table, Gate.linear, Finset.sum_range_succ])
    (pointsReading_hall Geometry.saplingRecovery) (by simp) (by simp) (recoverySteps_sized_profile
      0)
    (hinokiCompactBits_length_le.trans (by norm_num : 357 ≤ 370)) (by norm_num) instance_samples_le
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (x := ()) (w := ()) trivial hc hpre
    hpost hQ₁ hQ₃

/-- **The real game of the artificial instance at SaplingRecovery publishes.** For a trace-dual
basis, `c ≤ 2 ^ 10` attempts and an observer that asks each oracle at most `2 ^ 64` times before the
proof and reports whether it got one, the prover of the instance publishes no proof with probability
at most `(160 / 10 ^ 6) ^ c + 1 / 2 ^ 149`. It is
`saplingRecovery_pallas_rom_exhaustion_tier2_prob_le` at the key of
`SaplingRecoveryInstanceStatement`, with every hypothesis proved: those of
`saplingRecovery_instance_rom_numeric_successOnly_finite_security`, and the searches of the compact
proof of at most 9 bits, the one sacrifice with a Pallas challenge and the 18 with a challenge of
`F128` of the profile (`recovery_stopCounts`), and the size `PALLAS_BASE_CARD` of the Pallas base
field between `2 ^ 128` and `2 ^ 256`.

So the hypotheses of the zero-knowledge statement and of the completeness statement at
SaplingRecovery hold together, and the two games are not both silent. It is a consistency check on
an artificial key. -/
theorem saplingRecovery_instance_exhaustion_tier2_prob_le
    (D : DualBasis 128 (fun x i => Trace.tr 128 (dual i * x)) basis dual rho) {c : ℕ}
    (hc : c ≤ 2 ^ 10) {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (saplingRecoveryInstanceReal basis dual rho c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (160 / 10 ^ 6) ^ c + 1 / 2 ^ 149 := by
  have Ft := recovery_fits_fixture (groups := [2, 3, 4, 5, 3]) (slackBits := 0) (W := 3703040)
    (by norm_num) (by norm_num)
  have hend : (recoveryAddresses 3703040).endBit ≤ 51064 * 2 ^ 7 := by
    rw [recoveryAddresses_endWord 3703040 (by norm_num) (by norm_num)]
    norm_num
  have : NeZero PALLAS_BASE_CARD := ⟨by decide⟩
  exact saplingRecovery_pallas_rom_exhaustion_tier2_prob_le
    (Fp := PallasBaseField) (Stmt := Unit) (Wit := Unit) (p := Profile.recovery [2, 3, 4, 5, 3] 0)
    (pointsReading (Stmt := Unit) Geometry.saplingRecovery) (fun _ => 0) Unit (recoveryAddresses
      3703040)
      51064 7
    (fun x i => Trace.tr 128 (dual i * x)) basis dual rho 1 44 (fun _ _ _ => false) pallasCanon
    20 13 0 (fun _ => []) (fun _ _ => ⟨fun _ => 0, 0, fun _ _ _ _ => 0⟩) (fun _ => emptyCircuit)
    (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ => []) (fun _ _ => []) (fun _ => [])
    (fun _ => []) recoverySteps [] [] (fun _ _ _ => []) (fun _ _ => []) (fun _ _ => [])
    (fun _ => []) (Satisfies := fun _ _ => True) saplingRecovery_instance_blocks
    (recovery_keyNumbers 3703040 0 Ft) D (show 2 ^ 7 ≤ 128 by norm_num)
    (show 7 ≤ 22 by norm_num) hend
    (by decide +kernel) (by simp) (by simp) (by simp) (by simp) (by simp)
    (fun _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit]⟩)
    (fun _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit], by simp [emptyCircuit],
      by simp [emptyCircuit]⟩)
    (fun _ _ _ _ _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit]⟩)
    (by
      intro cx w _ e
      change gateSum [2, 3, 4, 5, 3] 15 _ = _
      simp [gateSum, Gate.table, Gate.linear, Finset.sum_range_succ])
    (pointsReading_hall Geometry.saplingRecovery) (by simp) (by simp) (recoverySteps_sized_profile
      0)
    (hinokiCompactBits_length_le.trans (by norm_num : 357 ≤ 370)) (by norm_num) hinokiCompactBits_le
    instance_samples_le instance_stops.1 instance_stops.2
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (x := ()) (w := ()) trivial
    PALLAS_BASE_CARD (ZMod.card _) (by decide +kernel) (by decide +kernel) hc hpre hQ₁

/-- **The simulator of the artificial instance at SaplingRecovery returns a view for some
randomness.** `saplingRecovery_sim_view_exists` at the key of `SaplingRecoveryInstanceStatement`:
one attempt of the simulator fails with probability at most `160 / 10 ^ 6`. No hypothesis is left,
not even the trace-dual basis: the simulator reads no witness and no table. -/
theorem saplingRecovery_instance_sim_view_exists : ∃ ρ, saplingRecoveryInstanceSimView basis dual
    rho ρ ≠ none
  := by
  have : NeZero PALLAS_BASE_CARD := ⟨by decide⟩
  exact saplingRecovery_sim_view_exists (P := saplingRecoveryInstanceCompiled basis dual rho) (fun _
    => 0)
    Unit
    recoverySteps [] [] (fun _ _ _ => []) (fun _ _ => []) (fun _ _ => []) (fun _ => [])
    (pointsReading (Stmt := Unit) Geometry.saplingRecovery) (fun _ => []) (fun _ => [])
    saplingRecovery_instance_blocks (recoverySteps_sized_profile 0)
    (hinokiCompactBits_length_le.trans (by norm_num : 357 ≤ 370)) (by norm_num) hinokiCompactBits_le
    instance_stops.1 instance_stops.2 () PALLAS_BASE_CARD (ZMod.card _) (by decide +kernel)
    (by decide +kernel)

end SaplingRecoveryInstance

/-- **The hypotheses of the zero-knowledge statement and of the completeness statement at
SaplingRecovery, in the circuit-fact form, hold together, and the simulator returns a view.** There
is a trace-dual basis for which, at the artificial key of `SaplingRecoveryInstanceStatement`:

* the real game and the simulated game are within `1 / 2 ^ 149`, for every cap `c ≤ 2 ^ 10` and
  every observer that asks each oracle at most `2 ^ 64` times in each phase;
* the real game publishes no proof with probability at most `(160 / 10 ^ 6) ^ c + 1 / 2 ^ 149`;
* the simulator returns a view for some randomness.

The basis is that of `Checks.exists_dualBasis`, so it is not computed. It is a consistency check of
the hypotheses of `saplingRecovery_pallas_rom_numeric_successOnly_finite_security_of_le` and of
`saplingRecovery_pallas_rom_exhaustion_tier2_prob_le`, and nothing more: the opening is that of
SaplingRecovery, the profile and the sites of the step list are those of the old single relation
(not of a production relation), the circuit constrains nothing, and there is one witness. -/
theorem exists_saplingRecovery_instance :
    ∃ (basis dual : Fin 128 → F128) (rho : F128),
      DualBasis 128 (fun x i => Trace.tr 128 (dual i * x)) basis dual rho ∧
        (∀ {Aux γ : Type} {c : ℕ}, c ≤ 2 ^ 10 → ∀ {q₁ q₃ : Blake2sOracle → ℕ}
          {pre : Blake2sComp Aux} {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ},
          pre.QueryBound q₁ → (∀ o aux, (post o aux).QueryBound q₃) → (∀ j, q₁ j ≤ 2 ^ 64) →
          (∀ j, q₃ j ≤ 2 ^ 64) → SaplingRecoveryInstanceStatement basis dual rho c pre post) ∧
        (∀ {Aux : Type} {c : ℕ}, c ≤ 2 ^ 10 → ∀ {q₁ : Blake2sOracle → ℕ}
          {pre : Blake2sComp Aux}, pre.QueryBound q₁ → (∀ j, q₁ j ≤ 2 ^ 64) →
          (saplingRecoveryInstanceReal basis dual rho c pre
              fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
            (160 / 10 ^ 6) ^ c + 1 / 2 ^ 149) ∧
        ∃ ρ, saplingRecoveryInstanceSimView basis dual rho ρ ≠ none := by
  obtain ⟨basis, dual, rho, D, -⟩ := exists_dualBasis (B := F128) (n := 128) F128.card
  exact ⟨basis, dual, rho, D,
    fun hc _ _ _ _ hpre hpost hQ₁ hQ₃ =>
      saplingRecovery_instance_rom_numeric_successOnly_finite_security basis dual rho D hc hpre
        hpost hQ₁
        hQ₃,
    fun hc _ _ hpre hQ₁ => saplingRecovery_instance_exhaustion_tier2_prob_le basis dual rho D hc
      hpre
      hQ₁,
    saplingRecovery_instance_sim_view_exists basis dual rho⟩

end KeyInstance

/-! ## The artificial instance at IronwoodJoinSplit with five inputs -/

namespace KeyInstance

open FinalInstance CompElliptic.Fields.Pasta

/-- The committed words of the artificial instance at IronwoodJoinSplit with five inputs fill the
`542` blocks of the opening: `68465` witness words of the profile of the old key are `69332`
committed words, the data words of the key at `9e958c4c`. -/
theorem joinSplit5_instance_blocks :
    (dataWords (Profile.recovery [2, 3, 4, 5, 3] 0) 68465 + 127) / 128 = 542 := by
  have h := recovery_dataWords [2, 3, 4, 5, 3] 0 68465
  omega

section JoinSplit5Instance

variable (basis dual : Fin 128 → F128) (rho : F128) {Aux γ : Type}

/-- The compiled relation of the artificial instance at IronwoodJoinSplit with five inputs: the
model of the Pallas side at the pad addresses of the fixture of the old key, for the empty circuit,
the zero gate and no limb. -/
noncomputable def joinSplit5InstanceCompiled :
    Compiled (Profile.recovery [2, 3, 4, 5, 3] 0) PallasBaseField Fp64.Fq2 Unit
      ((Fin Geometry.joinSplit5.pins → F128) × (Fin Geometry.joinSplit5.pins → F128))
      (Fin Geometry.joinSplit5.pins → F128) :=
  PadAddresses.pallasCompiled (Wit := Unit) (recoveryAddresses 3703040) 68465 7
    (fun x i => Trace.tr 128 (dual i * x)) basis dual rho 1 fq2Quadratic 44
    (fun _ _ _ => false) pallasCanon 20 13 0 (fun _ => [])
    (fun _ _ => ⟨fun _ => 0, 0, fun _ _ _ _ => 0⟩) (fun _ => emptyCircuit) (fun _ _ _ => 0)
    (fun _ _ _ => 0)

/-- The real game of the artificial instance at IronwoodJoinSplit with five inputs:
`joinSplit5PallasRealGame` at the choices listed at `JoinSplit5InstanceStatement`, for the statement
`()` and the witness `()`. -/
noncomputable def joinSplit5InstanceReal (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  joinSplit5PallasRealGame (Fp := PallasBaseField) (Stmt := Unit) (Wit := Unit)
    (p := Profile.recovery [2, 3, 4, 5, 3] 0) (pointsReading (Stmt := Unit) Geometry.joinSplit5)
    (fun _ => 0) Unit (recoveryAddresses 3703040) 68465 7
    (fun x i => Trace.tr 128 (dual i * x)) basis dual rho 1 44 (fun _ _ _ => false) pallasCanon
    20 13 0 (fun _ => []) (fun _ _ => ⟨fun _ => 0, 0, fun _ _ _ _ => 0⟩) (fun _ => emptyCircuit)
    (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ => []) (fun _ _ => []) (fun _ => [])
    (fun _ => []) recoverySteps [] [] (fun _ _ _ => []) (fun _ _ => []) (fun _ _ => [])
    (fun _ => []) (fun _ _ => True) joinSplit5_instance_blocks () () c pre post

/-- The simulated game of the artificial instance at IronwoodJoinSplit with five inputs:
`joinSplit5PallasSimGame` at the same choices, for the statement `()`. -/
noncomputable def joinSplit5InstanceSim (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  joinSplit5PallasSimGame (Fp := PallasBaseField) (Stmt := Unit) (Wit := Unit)
    (p := Profile.recovery [2, 3, 4, 5, 3] 0) (pointsReading (Stmt := Unit) Geometry.joinSplit5)
    (fun _ => 0) Unit (recoveryAddresses 3703040) 68465 7
    (fun x i => Trace.tr 128 (dual i * x)) basis dual rho 1 44 (fun _ _ _ => false) pallasCanon
    20 13 0 (fun _ => []) (fun _ _ => ⟨fun _ => 0, 0, fun _ _ _ _ => 0⟩) (fun _ => emptyCircuit)
    (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ => []) (fun _ _ => []) (fun _ => [])
    (fun _ => []) recoverySteps [] [] (fun _ _ _ => []) (fun _ _ => []) (fun _ _ => [])
    (fun _ => []) joinSplit5_instance_blocks () c pre post

/-- One attempt of the simulator of the artificial instance at IronwoodJoinSplit with five inputs:
`joinSplit5SimView` at the same choices, a function of the randomness of the simulator. -/
noncomputable def joinSplit5InstanceSimView :=
  joinSplit5SimView (P := joinSplit5InstanceCompiled basis dual rho) (fun _ => 0) Unit recoverySteps
    [] []
    (fun _ _ _ => []) (fun _ _ => []) (fun _ _ => []) (fun _ => [])
    (pointsReading (Stmt := Unit) Geometry.joinSplit5) (fun _ => []) (fun _ => [])
    joinSplit5_instance_blocks ()

set_option maxRecDepth 8192 in
/-- The simulated game of the instance runs `joinSplit5InstanceSimView` at most `c` times: the
function of `joinSplit5_instance_sim_view_exists` is the simulator of the game. -/
theorem joinSplit5InstanceSim_eq_run (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    joinSplit5InstanceSim basis dual rho c pre post =
      fsPlainSimGame
        (blake2sPlainLayoutFormat₃
          ((keyWorkChains Geometry.joinSplit5 64 64 recoverySteps 128 recovery17Bits
            (pointsReading (Stmt := Unit) Geometry.joinSplit5).nh [] []
            (fun _ _ _ => []) (fun _ _ => []) (fun _ _ => []) (fun _ => [])).plainRules.layout
              19 18)
          (fun _ _ => []) (fun _ _ => [])) plainLeafBytes c
        ((uniform _).map (joinSplit5InstanceSimView basis dual rho)) pre post :=
  rfl

/-- The statement of the artificial instance at IronwoodJoinSplit with five inputs: the real game
and the simulated game of `joinSplit5_pallas_rom_numeric_successOnly_finite_security_of_le`, at the
choices below, are within `1 / 2 ^ 149`, for the cap `c` and the observer `pre`, `post`.

What is of the opening at IronwoodJoinSplit with five inputs: the geometry `Geometry.joinSplit5`,
the placement `joinSplit5S`, the data layout `joinSplit5Layout`, the pivots, trees of `2 ^ 19` and
`2 ^ 18` columns, the bits `recovery17Bits` of the 18 searches of the opening, and the caps of the
model.

What is of the old key of `2 ^ 15` words, **and not of a production relation**: the profile
`Profile.recovery [2, 3, 4, 5, 3] 0` of the single relation of the revision `aebabca8`, with its
`715` samples of the step list, the sites `recoverySteps` with their `356` searches of the compact
proof and `40` of the circuit transcript, the first pad address `3703040` of its fixture, 44 data
columns, `68465` witness words of `2 ^ 7` bits, and the Pallas base field. So the relation of the
instance is a miniature placed in the opening of IronwoodJoinSplit with five inputs, with as many
committed words as the key: its `68465` witness words are `69332` committed words, which fill the
`542` blocks of `hblocks`. The witness is zero-padded beyond the fixture, whose pads end at word
`29364` (`BridgeRunRecovery.lean`), to `68465` words, so that the committed words fill the blocks of
the key. The instances at the profiles of the production keys are in `KeyProfilesRom.lean`.

What is artificial, as at `FinalInstance.FinalInstanceStatement`: the statement and the witness are
`Unit` and the relation is `True`; the binary circuit is `emptyCircuit` with zero weights; the
Pallas side has no slot and no limb, and its gate is zero; the bits of the witness are `false`; the
header is the binding points alone (`pointsReading`); the encodings and the Merkle paths are empty;
the quadratic coefficient is `0`, the generator `1`, `Why` is `Unit`; the basis is any trace-dual
basis. -/
def JoinSplit5InstanceStatement (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : Prop :=
  EventClose (joinSplit5InstanceReal basis dual rho c pre post) (joinSplit5InstanceSim basis dual
    rho c pre post)
    (1 / 2 ^ 149)

/-- **The hypotheses of the zero-knowledge statement at IronwoodJoinSplit with five inputs, in the
circuit-fact form, hold together.** For a trace-dual basis, at most `2 ^ 10` attempts and an
observer that asks each oracle at most `2 ^ 64` times in each phase, `JoinSplit5InstanceStatement`
holds. The proof applies `joinSplit5_pallas_rom_numeric_successOnly_finite_security_of_le` and
proves each of its other hypotheses for the choices listed at `JoinSplit5InstanceStatement`:
`KeyNumbers` (`recovery_keyNumbers`), the limbs, `hshape`, `hread`, `hcirc`, `hrel`, the header, the
encodings, and `hT` with the counts `356 ≤ 394` and `40 ≤ 44` (`recoverySteps_sized_profile`).

It is a consistency check. `hread`, `hcirc` and `hrel` hold because the circuit has no gate and the
Pallas gate is zero; nothing follows for a circuit that constrains its bits. The profile is that of
the old single relation, not of a production relation. -/
theorem joinSplit5_instance_rom_numeric_successOnly_finite_security
    (D : DualBasis 128 (fun x i => Trace.tr 128 (dual i * x)) basis dual rho) {c : ℕ}
    (hc : c ≤ 2 ^ 10) {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    JoinSplit5InstanceStatement basis dual rho c pre post := by
  have Ft := recovery_fits_fixture (groups := [2, 3, 4, 5, 3]) (slackBits := 0) (W := 3703040)
    (by norm_num) (by norm_num)
  have hend : (recoveryAddresses 3703040).endBit ≤ 68465 * 2 ^ 7 := by
    rw [recoveryAddresses_endWord 3703040 (by norm_num) (by norm_num)]
    norm_num
  exact joinSplit5_pallas_rom_numeric_successOnly_finite_security_of_le
    (Fp := PallasBaseField) (Stmt := Unit) (Wit := Unit) (p := Profile.recovery [2, 3, 4, 5, 3] 0)
    (pointsReading (Stmt := Unit) Geometry.joinSplit5) (fun _ => 0) Unit (recoveryAddresses 3703040)
      68465 7
    (fun x i => Trace.tr 128 (dual i * x)) basis dual rho 1 44 (fun _ _ _ => false) pallasCanon
    20 13 0 (fun _ => []) (fun _ _ => ⟨fun _ => 0, 0, fun _ _ _ _ => 0⟩) (fun _ => emptyCircuit)
    (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ => []) (fun _ _ => []) (fun _ => [])
    (fun _ => []) recoverySteps [] [] (fun _ _ _ => []) (fun _ _ => []) (fun _ _ => [])
    (fun _ => []) (Satisfies := fun _ _ => True) joinSplit5_instance_blocks
    (recovery_keyNumbers 3703040 0 Ft) D (show 2 ^ 7 ≤ 128 by norm_num)
    (show 7 ≤ 22 by norm_num) hend
    (by decide +kernel) (by simp) (by simp) (by simp) (by simp) (by simp)
    (fun _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit]⟩)
    (fun _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit], by simp [emptyCircuit],
      by simp [emptyCircuit]⟩)
    (fun _ _ _ _ _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit]⟩)
    (by
      intro cx w _ e
      change gateSum [2, 3, 4, 5, 3] 15 _ = _
      simp [gateSum, Gate.table, Gate.linear, Finset.sum_range_succ])
    (pointsReading_hall Geometry.joinSplit5) (by simp) (by simp) (recoverySteps_sized_profile 0)
    (hinokiCompactBits_length_le.trans (by norm_num : 357 ≤ 394)) (by norm_num) instance_samples_le
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (x := ()) (w := ()) trivial hc hpre
    hpost hQ₁ hQ₃

/-- **The real game of the artificial instance at IronwoodJoinSplit with five inputs publishes.**
For a trace-dual basis, `c ≤ 2 ^ 10` attempts and an observer that asks each oracle at most `2 ^ 64`
times before the proof and reports whether it got one, the prover of the instance publishes no proof
with probability at most `(30 / 10 ^ 6) ^ c + 1 / 2 ^ 149`. It is
`joinSplit5_pallas_rom_exhaustion_tier2_prob_le` at the key of `JoinSplit5InstanceStatement`, with
every hypothesis proved: those of `joinSplit5_instance_rom_numeric_successOnly_finite_security`, and
the searches of the compact proof of at most 9 bits, the one sacrifice with a Pallas challenge and
the 18 with a challenge of `F128` of the profile (`recovery_stopCounts`), and the size
`PALLAS_BASE_CARD` of the Pallas base field between `2 ^ 128` and `2 ^ 256`.

So the hypotheses of the zero-knowledge statement and of the completeness statement at
IronwoodJoinSplit with five inputs hold together, and the two games are not both silent. It is a
consistency check on an artificial key. -/
theorem joinSplit5_instance_exhaustion_tier2_prob_le
    (D : DualBasis 128 (fun x i => Trace.tr 128 (dual i * x)) basis dual rho) {c : ℕ}
    (hc : c ≤ 2 ^ 10) {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (joinSplit5InstanceReal basis dual rho c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (30 / 10 ^ 6) ^ c + 1 / 2 ^ 149 := by
  have Ft := recovery_fits_fixture (groups := [2, 3, 4, 5, 3]) (slackBits := 0) (W := 3703040)
    (by norm_num) (by norm_num)
  have hend : (recoveryAddresses 3703040).endBit ≤ 68465 * 2 ^ 7 := by
    rw [recoveryAddresses_endWord 3703040 (by norm_num) (by norm_num)]
    norm_num
  have : NeZero PALLAS_BASE_CARD := ⟨by decide⟩
  exact joinSplit5_pallas_rom_exhaustion_tier2_prob_le
    (Fp := PallasBaseField) (Stmt := Unit) (Wit := Unit) (p := Profile.recovery [2, 3, 4, 5, 3] 0)
    (pointsReading (Stmt := Unit) Geometry.joinSplit5) (fun _ => 0) Unit (recoveryAddresses 3703040)
      68465 7
    (fun x i => Trace.tr 128 (dual i * x)) basis dual rho 1 44 (fun _ _ _ => false) pallasCanon
    20 13 0 (fun _ => []) (fun _ _ => ⟨fun _ => 0, 0, fun _ _ _ _ => 0⟩) (fun _ => emptyCircuit)
    (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ => []) (fun _ _ => []) (fun _ => [])
    (fun _ => []) recoverySteps [] [] (fun _ _ _ => []) (fun _ _ => []) (fun _ _ => [])
    (fun _ => []) (Satisfies := fun _ _ => True) joinSplit5_instance_blocks
    (recovery_keyNumbers 3703040 0 Ft) D (show 2 ^ 7 ≤ 128 by norm_num)
    (show 7 ≤ 22 by norm_num) hend
    (by decide +kernel) (by simp) (by simp) (by simp) (by simp) (by simp)
    (fun _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit]⟩)
    (fun _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit], by simp [emptyCircuit],
      by simp [emptyCircuit]⟩)
    (fun _ _ _ _ _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit]⟩)
    (by
      intro cx w _ e
      change gateSum [2, 3, 4, 5, 3] 15 _ = _
      simp [gateSum, Gate.table, Gate.linear, Finset.sum_range_succ])
    (pointsReading_hall Geometry.joinSplit5) (by simp) (by simp) (recoverySteps_sized_profile 0)
    (hinokiCompactBits_length_le.trans (by norm_num : 357 ≤ 394)) (by norm_num) hinokiCompactBits_le
    instance_samples_le instance_stops.1 instance_stops.2
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (x := ()) (w := ()) trivial
    PALLAS_BASE_CARD (ZMod.card _) (by decide +kernel) (by decide +kernel) hc hpre hQ₁

/-- **The simulator of the artificial instance at IronwoodJoinSplit with five inputs returns a view
for some randomness.** `joinSplit5_sim_view_exists` at the key of `JoinSplit5InstanceStatement`: one
attempt of the simulator fails with probability at most `30 / 10 ^ 6`. No hypothesis is left, not
even the trace-dual basis: the simulator reads no witness and no table. -/
theorem joinSplit5_instance_sim_view_exists : ∃ ρ, joinSplit5InstanceSimView basis dual rho ρ ≠ none
  := by
  have : NeZero PALLAS_BASE_CARD := ⟨by decide⟩
  exact joinSplit5_sim_view_exists (P := joinSplit5InstanceCompiled basis dual rho) (fun _ => 0)
    Unit
    recoverySteps [] [] (fun _ _ _ => []) (fun _ _ => []) (fun _ _ => []) (fun _ => [])
    (pointsReading (Stmt := Unit) Geometry.joinSplit5) (fun _ => []) (fun _ => [])
    joinSplit5_instance_blocks (recoverySteps_sized_profile 0)
    (hinokiCompactBits_length_le.trans (by norm_num : 357 ≤ 394)) (by norm_num) hinokiCompactBits_le
    instance_stops.1 instance_stops.2 () PALLAS_BASE_CARD (ZMod.card _) (by decide +kernel)
    (by decide +kernel)

end JoinSplit5Instance

/-- **The hypotheses of the zero-knowledge statement and of the completeness statement at
IronwoodJoinSplit with five inputs, in the circuit-fact form, hold together, and the simulator
returns a view.** There is a trace-dual basis for which, at the artificial key of
`JoinSplit5InstanceStatement`:

* the real game and the simulated game are within `1 / 2 ^ 149`, for every cap `c ≤ 2 ^ 10` and
  every observer that asks each oracle at most `2 ^ 64` times in each phase;
* the real game publishes no proof with probability at most `(30 / 10 ^ 6) ^ c + 1 / 2 ^ 149`;
* the simulator returns a view for some randomness.

The basis is that of `Checks.exists_dualBasis`, so it is not computed. It is a consistency check of
the hypotheses of `joinSplit5_pallas_rom_numeric_successOnly_finite_security_of_le` and of
`joinSplit5_pallas_rom_exhaustion_tier2_prob_le`, and nothing more: the opening is that of
IronwoodJoinSplit with five inputs, the profile and the sites of the step list are those of the old
single relation (not of a production relation), the circuit constrains nothing, and there is one
witness. -/
theorem exists_joinSplit5_instance :
    ∃ (basis dual : Fin 128 → F128) (rho : F128),
      DualBasis 128 (fun x i => Trace.tr 128 (dual i * x)) basis dual rho ∧
        (∀ {Aux γ : Type} {c : ℕ}, c ≤ 2 ^ 10 → ∀ {q₁ q₃ : Blake2sOracle → ℕ}
          {pre : Blake2sComp Aux} {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ},
          pre.QueryBound q₁ → (∀ o aux, (post o aux).QueryBound q₃) → (∀ j, q₁ j ≤ 2 ^ 64) →
          (∀ j, q₃ j ≤ 2 ^ 64) → JoinSplit5InstanceStatement basis dual rho c pre post) ∧
        (∀ {Aux : Type} {c : ℕ}, c ≤ 2 ^ 10 → ∀ {q₁ : Blake2sOracle → ℕ}
          {pre : Blake2sComp Aux}, pre.QueryBound q₁ → (∀ j, q₁ j ≤ 2 ^ 64) →
          (joinSplit5InstanceReal basis dual rho c pre
              fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
            (30 / 10 ^ 6) ^ c + 1 / 2 ^ 149) ∧
        ∃ ρ, joinSplit5InstanceSimView basis dual rho ρ ≠ none := by
  obtain ⟨basis, dual, rho, D, -⟩ := exists_dualBasis (B := F128) (n := 128) F128.card
  exact ⟨basis, dual, rho, D,
    fun hc _ _ _ _ hpre hpost hQ₁ hQ₃ =>
      joinSplit5_instance_rom_numeric_successOnly_finite_security basis dual rho D hc hpre hpost hQ₁
        hQ₃,
    fun hc _ _ hpre hQ₁ => joinSplit5_instance_exhaustion_tier2_prob_le basis dual rho D hc hpre
      hQ₁,
    joinSplit5_instance_sim_view_exists basis dual rho⟩

end KeyInstance

end Recovery

end PQZcash.Hinoki.ZK
