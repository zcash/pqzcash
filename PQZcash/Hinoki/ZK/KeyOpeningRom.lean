module

public import PQZcash.Hinoki.ZK.RecoveryFinal
public import PQZcash.Hinoki.ZK.KeyOpeningSites
public import PQZcash.Hinoki.ZK.KeyOpeningHiding

@[expose] public section

/-!
# The games at a key opening with salts at both levels, and the sizes of the keys

`RecoveryFinal.lean` states zero knowledge of the designed prover in the random-oracle model
at one opening, that of `2 ^ 15` words, for the step list of one key. This file has the games of
that statement for every geometry, placement and data layout, and the facts on the sizes of the
five production keys that the statements at those keys use.

Both trees of the games here have salts, as at the revisions of the Rust before `e10e6383`. From
`e10e6383`, and at `18b3a519`, the tree of level 0 has no salts. The statements at the four
Recovery keys and at the key switch are on the games of that format: `KeyPlainRom.lean` has the
games (`keyPlainRealGame`, `keyPlainSimGame`, of the same prover), and `KeyOpeningRomPlain.lean`
the statements. The games here stay as the games of the statement at `2 ^ 15` words, whose
geometry only the revisions with two salted trees have.

## Both orders of the transcript

The games take the head `head`: the items that the witness-binding chain and the opening chain
absorb before the first root (`rustWorkChains`, `WorkChainsShape.lean`). Every statement on these
games or on those of `KeyPlainRom.lean`, and in every file that points to this section, holds for
every `head` whose items are shorter than `2 ^ 64` bytes (`hhead`), so in both orders. With
`head = []` the two chains absorb the root first: the order of upstream `main`
(`rustWorkChains_head_nil`). With `head` the items of the policy that the key fixes, it is the
order of the transcripts precomputed at key generation, proposed on a local branch of the Rust.
The artificial instances (`KeyOpeningInstance.lean`, `KeyProfilesRom.lean`) take `head = []`.

## Results

* `keyRealGame`, `keySimGame`: the two games with salts at both levels. At the opening of
  `2 ^ 15` words they are the games of `recovery_final_rom_successOnly_finite_security`, by
  definition (`finalRealGame_eq_keyRealGame`, `finalSimGame_eq_keySimGame`).
* `key_stage_sums`, `key_blocks_le`: an attempt at a key opening reads at most `keyBlocks`
  blocks of the transcript oracle.
* `key_numeric_error_bound_le`: the closed form `c * X * (A + 8 * Tt) / 2 ^ 256` is at most
  `1 / 2 ^ d` for `c ≤ 2 ^ 10` and budgets of `2 ^ 64`.
* `joinSplit2_queries₀_le`, `joinSplit2_queries₁_le`, `joinSplit2Piv` and the same at
  `orchardRecovery`, `saplingRecovery`, `joinSplit5` and `keySwitch`: the positions that an
  opening reads in each tree, and the pivots.
* `recovery15_keyBlocks`: at `2 ^ 15` words `keyBlocks` is `3 * n + 193465700`, `82` more than
  the number `3 * n + 193465618` of `recoveryBlocks_final`, so the statement at `2 ^ 15` words
  keeps its own proof.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder
  GoodProb
open scoped ENNReal

/-! ## The two games -/

section Generic

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd : Type} {p : Profile} {G : Geometry} {S : Placement G}
  {header : Stmt → HC → Hd} (R₀ : HeaderReading Stmt HC Hd header G) (fq2 : Block → Fq2)
  (k : ℕ) [NeZero k] (h₁ h₂ K₀ K₁ : ℕ) (hq₀ : G.queries₀ ≤ 2 ^ h₁)
  (hq₁ : G.queries₁ ≤ 2 ^ h₂) (Why : Type)
  {P : Compiled p Fp Fq2 Stmt (Hd × (Fin G.pins → F128)) (Fin G.pins → F128)}
  (D : LayoutS.DataLayout S (DataIdx p P.witnessWords)) (piv : Fin G.pins → S.PadIdx)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
  (ser serO : RoundMsg (Fin G.pins → F128) (Chunk (sorts Fp Fq2)) F128 → List UInt8)
  {Aux γ : Type}
  (Src : Source p Fp Fq2 Stmt (Hd × (Fin G.pins → F128)) (Fin G.pins → F128))
  (T : StepSites) (cap : ℕ) (bb : ℕ → ℕ) (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))

local notation "ℰ" =>
  rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ p

local notation "𝒦" => rustCode (Hd := (Hd × (Fin G.pins → F128))) (G := G) Novel.beta128 k h₁
  h₂ K₀ K₁ hq₀ hq₁

local notation "𝔏" => keyWorkChains G K₀ K₁ T cap bb R₀.nh stmt head hdr hdrO₁ hdrO₂ frame

set_option quotPrecheck false in
local notation "𝔚₁" => stage₁ G K₀ K₁ (R₀.withPoints.nh + (ℰ).np)

local notation "𝔚₂" => stage₂ G K₀

local notation "𝔚₃" => stage₃ G K₀ K₁

set_option quotPrecheck false in
local notation "𝔍₁" => searchBlocks (𝔏).st₁.steps

set_option quotPrecheck false in
local notation "𝔍₂" => searchBlocks (𝔏).st₂.steps

set_option quotPrecheck false in
local notation "𝔍₃" => searchBlocks (𝔏).st₃.steps

/-- **The real game at a key opening.** The observer `pre` asks the random oracles of the
BLAKE2s suite (`Blake2s.lean`). Then the hashed prover `workProver₃` runs at most `c` attempts
on the statement `x` and the witness `w`. An attempt draws the prover's own randomness (the
draws of the step list and uniform pads) and two seeds for the salts of the two trees,
computes its challenges, its searches and its positions by hash calls in the format of the
layout `keyWorkChains G K₀ K₁ T cap bb R₀.nh`, and passes when no step stops it and the public
check `workGood` holds. The observer `post` receives the proof of the first attempt that
passed, or `none`, and asks the oracles again.

It is `fsOpenSeededGame` with these parameters: the geometry `G`, the placement `S`, the data
layout `D`, the pivots `piv`, trees of `2 ^ h₁` and `2 ^ h₂` columns, the caps `K₀`, `K₁` of the
two loops of the positions, wide challenges of `k` blocks, the basis `Novel.beta128`, the
header reading `R₀.withPoints`, the sites `T` of the step list, the cap `cap` of the searches
that have none in the Rust, and the bits `bb` of the searches of the opening. `finalRealGame`
(`RecoveryFinal.lean`) is this game at the opening of `2 ^ 15` words
(`finalRealGame_eq_keyRealGame`).

Both trees have salts, as at the revisions of the Rust before `e10e6383`. The game stays as the
game of the statement at `2 ^ 15` words, whose geometry only those revisions have; the statements
at the production keys are on `keyPlainRealGame` (`KeyPlainRom.lean`), whose first tree has no
salts. -/
noncomputable def keyRealGame (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin G.pins → F128))
      (Fin G.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (x : Stmt) (w : Wit) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  fsOpenSeededGame (κ := Blake2sOracle.rowSalts) (Sd := Digest × Digest)
    (twoSeedInput (saltBlocks h₁)) (saltBlocks h₁ + saltBlocks h₂) (blake2sSaltExpand h₁ h₂)
    (workProver₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (𝔏).rules paths₁ paths₂ ser serO 𝒦 𝔚₁ 𝔚₂
      𝔚₃ (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps x w)
    (weaveRules (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps
      (sqRules₃ (P := P) ℰ Why D piv Src Cm M₀ Sat 𝔚₁ 𝔚₂ 𝔚₃ x w (stop₂ G h₁)
        (stop₃ G K₀ K₁ h₂)) 𝔍₁ 𝔍₂ 𝔍₃) c
    ((prodLaw (tapes (ℰ).laws (schedule p)).prover (uniform (S.PadIdx → F128))).map
      fun ω => ((ω, default), default, default))
    (workGood (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps (𝔚₁).sum (𝔚₂).sum (𝔚₃).sum 𝔍₁ 𝔍₂ 𝔍₃
      (romGood₃ h₁ h₂)) pre post

/-- **The simulated game at a key opening.** It is the real game with the prover replaced by
the simulator `workSimView₃`: a function of the statement `x` and of uniform randomness that
returns a view or `none`. The game `fsOpenRunGame` runs it at most `c` times, programs the
oracles with the first view it returns, and hands the proof of that view to the observer.
Neither a witness, nor a relation, nor the source `Src` of the tables is an argument of this
definition. It stays for the reason given at `keyRealGame`; the statements at the production
keys are on `keyPlainSimGame`. -/
noncomputable def keySimGame (x : Stmt) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  fsOpenRunGame (blake2sLayoutFormat₃ ((𝔏).rules.layout h₁ h₂) paths₁ paths₂) c
    (workSimView₃ (P := P) ℰ Why D piv ser serO 𝔚₁ 𝔚₂ 𝔚₃ (𝔏).st₁.steps (𝔏).st₂.steps
      (𝔏).st₃.steps
      (wideSlices (P := P) ℰ Why D
        (rustCode_reads R₀.withPoints fq2 Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ p))
      (stop₂ G h₁) (stop₃ G K₀ K₁ h₂) 𝔍₁ 𝔍₂ 𝔍₃ x) pre post

/-! ## The blocks of an attempt -/

omit [Fintype Fp] [Fintype Fq2] in
/-- The three stages of `keyWorkChains` squeeze `R₀.nh + pins + r + a₁`, `a₂` and `a₃` blocks,
for the sizes `a₁`, `a₂`, `a₃` of the opening and a step list of `r` samples. -/
theorem key_stage_sums {a₁ a₂ a₃ : ℕ} (hO : OpenSized G K₀ K₁ k a₁ a₂ a₃) :
    (𝔚₁).sum = R₀.nh + G.pins + nRounds (kind p) rustCnt (schedule p) + a₁ ∧
      (𝔚₂).sum = a₂ ∧ (𝔚₃).sum = a₃ :=
  ⟨hO.sum₁ _, hO.sum₂, hO.sum₃⟩

omit [Fintype Fp] [Fintype Fq2] in
/-- **The blocks of an attempt at a key opening are at most `keyBlocks`**: the squeezes of the
three stages and the rounds of the stages that are not squeezes. -/
theorem key_blocks_le {a₁ a₂ a₃ nc : ℕ} {cbits : List ℕ}
    (hO : OpenSized G K₀ K₁ k a₁ a₂ a₃)
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc) :
    (𝔚₁).sum + 𝔍₁ + ((𝔚₂).sum + 𝔍₂) + ((𝔚₃).sum + 𝔍₃) ≤
      keyBlocks cbits.length nc (2 * G.lanes₀ + 2 * G.lanes₁ + 4) cap bb
        (R₀.nh + G.pins + nRounds (kind p) rustCnt (schedule p) + a₁ + a₂ + a₃) := by
  obtain ⟨s₁, s₂, s₃⟩ := key_stage_sums (Fp := Fp) R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ (p := p) hO
  have hsb := keyWorkChains_searchBlocks_le cap bb R₀.nh stmt head hdr hdrO₁ hdrO₂ frame hO hT
  rw [s₁, s₂, s₃]
  unfold keyBlocks
  omega

omit [NeZero k] in
/-- **The blocks of an attempt at a key opening are at most `keyBlocks`, for a step list of any
number `r` of samples**: `key_blocks_le` with the number of samples of the step list as a
parameter, for sites `T` with `r` blocks of streams. `key_blocks_le` is the case
`r = nRounds (kind p) rustCnt (schedule p)`; at the numbers of samples `upperCnt` the sum is
that of the stages of a key opening at `upperDecoder`. Every layout with the steps of
`keyWorkChains` has these numbers of blocks, whatever its framers. -/
theorem key_blocks_le_of_sized {r a₁ a₂ a₃ nc : ℕ} {cbits : List ℕ}
    (hO : OpenSized G K₀ K₁ k a₁ a₂ a₃) (hT : T.Sized r cbits nc) :
    (stage₁ G K₀ K₁ (R₀.nh + G.pins + r)).sum + 𝔍₁ + ((𝔚₂).sum + 𝔍₂) + ((𝔚₃).sum + 𝔍₃) ≤
      keyBlocks cbits.length nc (2 * G.lanes₀ + 2 * G.lanes₁ + 4) cap bb
        (R₀.nh + G.pins + r + a₁ + a₂ + a₃) := by
  have s₁ : (stage₁ G K₀ K₁ (R₀.nh + G.pins + r)).sum = R₀.nh + G.pins + r + a₁ := hO.sum₁ _
  have s₂ : (𝔚₂).sum = a₂ := hO.sum₂
  have s₃ : (𝔚₃).sum = a₃ := hO.sum₃
  have hsb := keyWorkChains_searchBlocks_le cap bb R₀.nh stmt head hdr hdrO₁ hdrO₂ frame hO hT
  rw [s₁, s₂, s₃]
  unfold keyBlocks
  omega

end Generic

/-! ## The number -/

/-- **The distance is at most `1 / 2 ^ d` for at most `2 ^ 10` attempts and `2 ^ 64` queries**,
when the product of the closed form at `c = 2 ^ 10` is at most `2 ^ e` and `e + d = 256`. The
number is a bound that is proved, not the distance of the two games. -/
theorem key_numeric_error_bound_le {c Tt M A e d : ℕ} (hc : c ≤ 2 ^ 10)
    (hnum : 2 ^ 10 * (2 ^ 64 + 2 ^ 64 + 2 ^ 10 * (Tt + M)) * (A + 8 * Tt) ≤ 2 ^ e)
    (hed : e + d = 256) :
    (((c * (2 ^ 64 + 2 ^ 64 + c * (Tt + M)) * (A + 8 * Tt) : ℕ) : ℝ≥0∞) / 2 ^ 256) ≤
      1 / 2 ^ d := by
  have hmul : c * (2 ^ 64 + 2 ^ 64 + c * (Tt + M)) * (A + 8 * Tt) ≤ 2 ^ e :=
    (Nat.mul_le_mul_right _
      (Nat.mul_le_mul hc (Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _))).trans hnum
  have h0 : ((2 : ℝ≥0∞) ^ e) ≠ 0 := by positivity
  have ht : ((2 : ℝ≥0∞) ^ e) ≠ ⊤ := by finiteness
  calc ((c * (2 ^ 64 + 2 ^ 64 + c * (Tt + M)) * (A + 8 * Tt) : ℕ) : ℝ≥0∞) / 2 ^ 256 ≤
        ((2 ^ e : ℕ) : ℝ≥0∞) / 2 ^ 256 := ENNReal.div_le_div_right (Nat.cast_le.mpr hmul) _
    _ = 2 ^ e * 1 / (2 ^ e * 2 ^ d) := by
      rw [← pow_add, mul_one, hed, Nat.cast_pow, Nat.cast_ofNat]
    _ = 1 / 2 ^ d := ENNReal.mul_div_mul_left _ _ h0 ht

/-! ## The sizes -/

/-- An opening of IronwoodJoinSplit with two inputs reads its `32` positions of level 0 in a tree of
`2 ^ 18` columns. -/
theorem joinSplit2_queries₀_le : Geometry.joinSplit2.queries₀ ≤ 2 ^ 18 := by decide

/-- An opening of IronwoodJoinSplit with two inputs reads its `25` positions of level 1 in a tree of
`2 ^ 17` columns. -/
theorem joinSplit2_queries₁_le : Geometry.joinSplit2.queries₁ ≤ 2 ^ 17 := by decide

/-- The pivots at IronwoodJoinSplit with two inputs: the cube pads of cube block `0`, as
`recoveryPiv` at `2 ^ 15` words. A choice of the model. -/
def joinSplit2Piv : Fin Geometry.joinSplit2.pins → joinSplit2S.PadIdx :=
  cubePiv joinSplit2S ⟨0, by decide⟩

/-- An opening of OrchardRecovery reads its `33` positions of level 0 in a tree of
`2 ^ 18` columns. -/
theorem orchardRecovery_queries₀_le : Geometry.orchardRecovery.queries₀ ≤ 2 ^ 18 := by decide

/-- An opening of OrchardRecovery reads its `26` positions of level 1 in a tree of
`2 ^ 17` columns. -/
theorem orchardRecovery_queries₁_le : Geometry.orchardRecovery.queries₁ ≤ 2 ^ 17 := by decide

/-- The pivots at OrchardRecovery: the cube pads of cube block `0`, as `recoveryPiv` at `2 ^ 15`
words. A choice of the model. -/
def orchardRecoveryPiv : Fin Geometry.orchardRecovery.pins → orchardRecoveryS.PadIdx :=
  cubePiv orchardRecoveryS ⟨0, by decide⟩

/-- An opening of SaplingRecovery reads its `36` positions of level 0 in a tree of
`2 ^ 18` columns. -/
theorem saplingRecovery_queries₀_le : Geometry.saplingRecovery.queries₀ ≤ 2 ^ 18 := by decide

/-- An opening of SaplingRecovery reads its `27` positions of level 1 in a tree of
`2 ^ 17` columns. -/
theorem saplingRecovery_queries₁_le : Geometry.saplingRecovery.queries₁ ≤ 2 ^ 17 := by decide

/-- The pivots at SaplingRecovery: the cube pads of cube block `0`, as `recoveryPiv` at `2 ^ 15`
words. A choice of the model. -/
def saplingRecoveryPiv : Fin Geometry.saplingRecovery.pins → saplingRecoveryS.PadIdx :=
  cubePiv saplingRecoveryS ⟨0, by decide⟩

/-- An opening of IronwoodJoinSplit with five inputs reads its `33` positions of level 0 in a tree
of `2 ^ 19` columns. -/
theorem joinSplit5_queries₀_le : Geometry.joinSplit5.queries₀ ≤ 2 ^ 19 := by decide

/-- An opening of IronwoodJoinSplit with five inputs reads its `26` positions of level 1 in a tree
of `2 ^ 18` columns. -/
theorem joinSplit5_queries₁_le : Geometry.joinSplit5.queries₁ ≤ 2 ^ 18 := by decide

/-- The pivots at IronwoodJoinSplit with five inputs: the cube pads of cube block `0`, as
`recoveryPiv` at `2 ^ 15` words. A choice of the model. -/
def joinSplit5Piv : Fin Geometry.joinSplit5.pins → joinSplit5S.PadIdx :=
  cubePiv joinSplit5S ⟨0, by decide⟩

/-- An opening of the key switch reads its `54` positions of level 0 in a tree of `2 ^ 13`
columns. -/
theorem keySwitch_queries₀_le : Geometry.keySwitch.queries₀ ≤ 2 ^ 13 := by decide

/-- An opening of the key switch reads its `32` positions of level 1 in a tree of `2 ^ 13`
columns. -/
theorem keySwitch_queries₁_le : Geometry.keySwitch.queries₁ ≤ 2 ^ 13 := by decide

/-- The pivots of the key switch: the cube pads of cube block `0`. A choice of the model. -/
def keySwitchPiv : Fin Geometry.keySwitch.pins → keySwitchS.PadIdx :=
  cubePiv keySwitchS ⟨0, by decide⟩

/-! ## The opening of `2 ^ 15` words -/

/-- At the sizes of the step list and the opening of `2 ^ 15` words, `keyBlocks` is
`3 * n + 193465700` for `n` header samples: `82` more than the number `3 * n + 193465618` of
`recoveryBlocks_final`, because `keyBlocks` counts a digest and a root for the second block of
each of the `41` samples of 64 bytes, which has none. -/
theorem recovery15_keyBlocks (n : ℕ) :
    keyBlocks 356 40 18 128 recoveryBits (n + 978) = 3 * n + 193465700 := by
  have h := recoveryWorkBlocks_final
  unfold keyBlocks keySearchBlocks
  generalize ((List.range 18).map fun i => 1 + 2 ^ recoveryBits i * 128).sum = S at h ⊢
  rw [h]
  ring

section Recovery15

variable {Fp : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] {Stmt Wit HC Hd : Type}
  {slackBits m : ℕ} {header : Stmt → HC → Hd}
  (R₀ : HeaderReading Stmt HC Hd header Geometry.recovery) (fq2 : Block → Fp64.Fq2)
  (Why : Type)

variable (W words packingLog : ℕ)
  (coord : F128 → Fin (Profile.recovery [2, 3, 4, 5, 3] slackBits).lanes → F128)
  (basis dual : Fin (Profile.recovery [2, 3, 4, 5, 3] slackBits).lanes → F128) (rho : F128)
  (g : F128ˣ) (data : Stmt → Wit → ℕ → Bool) (C : Canon Fp m) (slots : ℕ)
  (limbs : Ctx Stmt (Hd × (Fin Geometry.recovery.pins → F128))
    (Fin Geometry.recovery.pins → F128) → List Limb)
  (gate : Ctx Stmt (Hd × (Fin Geometry.recovery.pins → F128))
    (Fin Geometry.recovery.pins → F128) →
    (Fin (Profile.recovery [2, 3, 4, 5, 3] slackBits).eqLog → Fp) → Gate Fp)
  (circuit : Ctx Stmt (Hd × (Fin Geometry.recovery.pins → F128))
    (Fin Geometry.recovery.pins → F128) → Circuit F128)
  (gateWeight : Ctx Stmt (Hd × (Fin Geometry.recovery.pins → F128))
    (Fin Geometry.recovery.pins → F128) → List F128 → ℕ → F128)
  (bindWeight : Ctx Stmt (Hd × (Fin Geometry.recovery.pins → F128))
    (Fin Geometry.recovery.pins → F128) →
    List (Event (Profile.recovery [2, 3, 4, 5, 3] slackBits) Fp Fp64.Fq2) → ℕ → F128)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 17 + 2 ^ 16)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.recovery.pins → F128) (Chunk (sorts Fp Fp64.Fq2)) F128 →
    List UInt8)
  {Aux γ : Type} (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))

local notation "𝔄" =>
  (recoveryPallas W words packingLog basis data C slots limbs gate :
    Pallas (Profile.recovery [2, 3, 4, 5, 3] slackBits) words Fp64.modulus m Fp Fp64.Fq2 Stmt
      Wit (Hd × (Fin Geometry.recovery.pins → F128)) (Fin Geometry.recovery.pins → F128))

local notation "𝒮" =>
  (recoveryPallasSource W words packingLog basis g data C slots limbs gate circuit gateWeight
    bindWeight :
      Source (Profile.recovery [2, 3, 4, 5, 3] slackBits) Fp Fp64.Fq2 Stmt
        (Hd × (Fin Geometry.recovery.pins → F128)) (Fin Geometry.recovery.pins → F128))

local notation "𝒫" =>
  (recoveryPallasCompiled W words packingLog coord basis dual rho g data C slots limbs gate
    circuit gateWeight bindWeight :
      Compiled (Profile.recovery [2, 3, 4, 5, 3] slackBits) Fp Fp64.Fq2 Stmt
        (Hd × (Fin Geometry.recovery.pins → F128)) (Fin Geometry.recovery.pins → F128))

local notation "𝔅" =>
  (Pallas.bridge 𝒫 𝔄 :
    Bridge (Profile.recovery [2, 3, 4, 5, 3] slackBits) words Fp64.modulus Fp Fp64.Fq2 Stmt Wit
      (Hd × (Fin Geometry.recovery.pins → F128)) (Fin Geometry.recovery.pins → F128))

/-- **The real game of the final corollary of `2 ^ 15` words is the real game of a key
opening**, by definition: `keyRealGame` at `Geometry.recovery`, the placement `recoveryS`, the
layout `recoveryLayout`, the pivots `recoveryPiv`, trees of `2 ^ 17` and `2 ^ 16` columns, the
caps `64`, the sites `recoverySteps` read off the Rust, the cap `128` and the bits
`recoveryBits`, for the table model of the Recovery key. -/
theorem finalRealGame_eq_keyRealGame (Satisfies : Stmt → Wit → Prop) (hwords : words ≤ 29853)
    (x : Stmt) (w : Wit) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sProof₃ → Aux → Blake2sComp γ) :
    finalRealGame R₀ fq2 Why W words packingLog coord basis dual rho g data C slots limbs gate
        circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies hwords x w c pre post =
      keyRealGame R₀ fq2 64 17 16 64 64 recovery_queries₀_le recovery_queries₁_le Why (P := 𝒫)
        (recoveryLayout _ words (recovery_at_dataWords_le hwords slackBits)) recoveryPiv paths₁
        paths₂ ser serO 𝒮 recoverySteps 128 recoveryBits stmt head hdr hdrO₁ hdrO₂ frame
        (Bridge.rows 𝒫 𝔅).committed ((Bridge.rows 𝒫 𝔅).model 𝒫) Satisfies x w c pre post :=
  rfl

/-- **The simulated game of the final corollary of `2 ^ 15` words is the simulated game of a
key opening**, by definition, at the parameters of `finalRealGame_eq_keyRealGame`. -/
theorem finalSimGame_eq_keySimGame (hwords : words ≤ 29853) (x : Stmt) (c : ℕ)
    (pre : Blake2sComp Aux) (post : Option Blake2sProof₃ → Aux → Blake2sComp γ) :
    finalSimGame R₀ fq2 Why W words packingLog coord basis dual rho g data C slots limbs gate
        circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame hwords
        x c pre post =
      keySimGame R₀ fq2 64 17 16 64 64 recovery_queries₀_le recovery_queries₁_le Why (P := 𝒫)
        (recoveryLayout _ words (recovery_at_dataWords_le hwords slackBits)) recoveryPiv paths₁
        paths₂ ser serO recoverySteps 128 recoveryBits stmt head hdr hdrO₁ hdrO₂ frame x c pre
        post :=
  rfl

end Recovery15

end Recovery

end PQZcash.Hinoki.ZK