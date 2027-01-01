module

public import PQZcash.Hinoki.ZK.KeyRomFirstUpper

@[expose] public section

/-!
# Zero knowledge at the measured profiles, with the message before the search

`KeyRomFirstUpper.lean` states the key endpoint at the decoder `upperDecoder`, the layout
`keyFirstChains` and the rounds `firstAt` for every geometry in closed form, and carries it to
a number at the key switch. This file carries it to a number at the other six measured
profiles, and does so once: the statement is generic in the geometry, the placement, the
profile and the pad addresses, and what is particular to a key or to a profile is a short
lemma. The endpoint of the key switch authorization is not an instance of it: it is proved in
`KeyRomFirstUpper.lean` by its own three statements, which were written first.

## Results

* `OpeningNumbers`: what the number needs of a key opening. The facts of the opening that do
  not depend on the profile: the room of the leaves, the widths, the squeezes and the searches
  of the opening, the blocks of an attempt for at most `2 ^ 16` samples of the header reading
  and the step list, and the arithmetic that rounds the closed form to `1 / 2 ^ d`. Seven
  values: `joinSplit2_openingNumbers`, `orchardRecovery_openingNumbers`,
  `saplingRecovery_openingNumbers`, `joinSplit5_openingNumbers`, `keySwitch_openingNumbers`,
  `keySwitchValidity_openingNumbers`, `keySwitchOrchard_openingNumbers`.
* `StepSites.ofProfileUpper_sized`: the sites of a step list by the table `labelSitesUpper`
  have the sizes of the sites by `labelSites`, with the samples counted by `upperCnt`. So the
  sizes of the sites at `upperCnt` are the pinned sizes, for every profile, and no site list
  is evaluated again.
* `keyFirstUpperPallasRealGameChk`, `keyFirstUpperPallasSimGameChk`: the two games of
  `KeyRomFirstUpper.lean` for the prover built at pad addresses, for every geometry.
* `key_firstUpper_pallas_rom_numeric_successOnly_chk_finite_security`: **the one statement**.
  From `OpeningNumbers` with the number `d`, sites sized at `upperCnt` within the searches of
  the key, and the facts on the compiled circuit: the two games are within `1 / 2 ^ d`.
* Six instances, each with its count of samples as a numeral and the games at the numerals of
  its pinned endpoint:
  `joinSplit2_firstUpper_profile_rom_chk_finite_security` (`701` samples, `1 / 2 ^ 149`),
  `orchardRecovery_firstUpper_profile_rom_chk_finite_security` (`717`),
  `saplingRecovery_firstUpper_profile_rom_chk_finite_security` (`703`),
  `joinSplit5_firstUpper_profile_rom_chk_finite_security` (`747`),
  `keySwitchValidity_firstUpper_profile_rom_chk_finite_security` (`751`) and
  `keySwitchOrchard_firstUpper_profile_rom_chk_finite_security` (`751`), all `1 / 2 ^ 149`.

**Each number equals that of the pinned endpoint of its profile** (`1 / 2 ^ 149`; the key
switch authorization, in `KeyRomFirstUpper.lean`, has `1 / 2 ^ 152`). The step list has fewer
samples, by the rounds of the Pallas gate, so an attempt reads fewer blocks, and the closed
form is rounded to the same power of two. The statements bound the blocks of an attempt by
the number of the pinned endpoint, for at most `2 ^ 16` samples of the header reading and the
step list; they do not state the smaller count of blocks.

## What is not claimed

The list of `KeyRomFirstUpper.lean` holds at every profile here, and:

* **What a reader may conclude at each of the six profiles**: success-only zero knowledge of
  the designed prover, with the check of a `PublicCheck`, at the cap of `2 ^ 16` of the model
  on a search of the compact proof. The pinned chain has more above that form: a pruned
  wrapper, an instance theorem that the hypotheses are jointly satisfiable, an uncapped form,
  completeness, the release and the composed statements. None of them is stated here.
* The prover is the designed one, not the Rust's. Of the listed differences between the
  transcript of the model and that of the Rust, the order of message and search and the
  challenge of 16 bytes are removed; all the others stay: the digest of the reduction
  transcript handed to the ring switch, the context sample that ends the ring-switch chain,
  prime sampling, Fp64 sampling by rejection, the framing of the first opening, the absorbs
  that are not messages of the prover, and the caps of the searches
  (`notes/message-before-search.md`). The headers and the framers are parameters, and that the
  absorbs of the Rust are a short framer is not shown. `MatchesPublication` is not proved.
* Zero knowledge only, at each of the six profiles. No completeness of the retry policy, no
  release and no publication statement is stated in this order at these six; the pinned ones are
  for the gates. At the key switch authorization the three are stated
  (`KeyRomFirstUpperComplete.lean`, `ReleaseFirstUpper.lean`,
  `TraceRefinement/Internal/ComposedFirstUpper.lean`). Nothing on soundness.
* The six instances are stated with the check of a `PublicCheck`. The pinned endpoints of
  OrchardRecovery, SaplingRecovery, IronwoodJoinSplit with five inputs, the key switch
  validity and the Orchard key switch are stated for the pruned check, which is the instance
  `PublicCheck.pruned`.
* The site lists `joinSplit2UpperSites` and the five like it are tables of the model.
  `LayoutReplay.lean` evaluates the layouts of the key switch and of IronwoodJoinSplit with two
  inputs, and the checker (`hinoki-check layout`) compares them with captures of the Rust, by
  kinds and lengths. Of the six site lists here only that of IronwoodJoinSplit with two inputs
  is compared; the other five are compared with nothing.
* The facts on the compiled circuits are hypotheses, proved for no circuit of Hinoki.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder
  GoodProb LeafRank FinalInstance CompElliptic.Fields.Pasta
open scoped ENNReal

/-! ## The sites by the upper table have the pinned sizes -/

/-- **The searches of a step are the same by the two tables.** `labelSitesUpper` changes the
samples of a round of the gate and no search. -/
theorem labelSitesUpper_searches (p : Profile) (l : Label) :
    ((labelSitesUpper p l).filter fun s => !s.isSample) =
      (labelSites p l).filter fun s => !s.isSample := by
  cases l <;> rfl

/-- **The sites of a step by `labelSitesUpper` are good if those by `labelSites` are.** A
round of the gate has a search of the circuit transcript and a sample of 16 bytes, which are
good. -/
theorem labelSitesUpper_good (p : Profile) (l : Label)
    (h : ∀ s ∈ labelSites p l, s.good = true) : ∀ s ∈ labelSitesUpper p l, s.good = true := by
  cases l with
  | pallasRound t =>
    intro s hs
    have hs' : s ∈ [Site.circuit, Site.sample 16] := hs
    rw [List.mem_cons, List.mem_singleton] at hs'
    rcases hs' with rfl | rfl <;> rfl
  | _ => exact h

/-- The sites `StepSites.ofProfileUpper` of a profile are those of its schedule by the table
`labelSitesUpper`. -/
theorem StepSites.ofProfileUpper_all (p : Profile) :
    (StepSites.ofProfileUpper p).all = (schedule p).flatMap (labelSitesUpper p) := by
  simp only [StepSites.all, StepSites.ofProfileUpper, schedule, List.flatMap_cons,
    List.flatMap_append]
  rfl

/-- **The sizes of the sites by the upper table are those by `labelSites`, with the samples
counted by `upperCnt`.** If the sites `StepSites.ofProfile p` are good and have the searches
`cb`, `nc`, so do the sites `StepSites.ofProfileUpper p`, and their blocks of streams are the
samples of the step list at `upperCnt`. For every profile; the count `r` of the hypothesis is
not used. Nothing is said of the order of the sites, as in `StepSites.Sized`. -/
theorem StepSites.ofProfileUpper_sized {p : Profile} {r nc : ℕ} {cb : List ℕ}
    (h : (StepSites.ofProfile p).Sized r cb nc) :
    (StepSites.ofProfileUpper p).Sized (nRounds (kind p) upperCnt (schedule p)) cb nc where
  good := by
    rw [StepSites.ofProfileUpper_all]
    intro s hs
    obtain ⟨l, hl, hs⟩ := List.mem_flatMap.mp hs
    refine labelSitesUpper_good p l (fun s' hs' => h.good s' ?_) s hs
    rw [StepSites.ofProfile_all]
    exact List.mem_flatMap.mpr ⟨l, hl, hs'⟩
  rounds := StepSites.ofProfileUpper_samples p
  searches := by
    have e : ((StepSites.ofProfileUpper p).all.filter fun s => !s.isSample) =
        (StepSites.ofProfile p).all.filter fun s => !s.isSample := by
      rw [StepSites.ofProfileUpper_all, StepSites.ofProfile_all, chainSites,
        List.filter_flatMap, List.filter_flatMap]
      exact congrArg (fun f => (schedule p).flatMap f)
        (funext fun l => labelSitesUpper_searches p l)
    rw [e]
    exact h.searches

/-! ## What the number needs of a key opening -/

/-- **The numbers of a key opening that give `1 / 2 ^ d`.** For a geometry `G` with the
placement `S`, challenges of `k` blocks, trees of `2 ^ h₁` and `2 ^ h₂` columns, the caps
`K₀`, `K₁` of the loops of the positions, the cap `cap` and the bits `bb` of the searches of
the opening, and a step list with at most `cb` searches of the compact proof and `nc` of the
circuit transcript: the hypotheses of `key_firstUpper_rom_successOnly_chk_finite_security`
that mention neither a profile nor a relation, with `Tt` a bound on the blocks of an attempt
for at most `2 ^ 16` samples of the header reading and the step list (`blocks`), and the
arithmetic that rounds the closed form at `2 ^ 10` attempts and `2 ^ 64` queries to
`1 / 2 ^ d` (`budget`).

A proposition about natural numbers and the geometry. It says nothing about a prover. -/
structure OpeningNumbers (G : Geometry) (S : Placement G) (k h₁ h₂ K₀ K₁ cap : ℕ)
    (bb : ℕ → ℕ) (cb nc Tt d : ℕ) : Prop where
  /-- The cube of a lane has room for the leaves of the first tree without salts. -/
  leaf : LeafRoom G S
  /-- The first tree has at most `2 ^ 128` columns. -/
  tree : h₁ ≤ 128
  /-- A wide challenge fits `k` blocks. -/
  width : ∀ g, groupWidth G K₀ K₁ g ≤ k
  /-- The guess of a column of the first tree is at most `2 ^ -256`. -/
  guess : ∃ k₀ : Fin G.lanes₀, (k₀ : ℕ) = 0 ∧
    ((2 ^ h₁ : ℕ) : ℝ≥0∞) * (2 ^ (G.pins + G.deep₀ k₀) *
      ((Fintype.card F128 : ℝ≥0∞)⁻¹) ^ 2 ^ (G.lanes₀ - 1)) ≤ ((2 : ℝ≥0∞) ^ 256)⁻¹
  /-- The second loop opens a position. -/
  queries : 0 < G.queries₁
  /-- The bits of a search of the opening. -/
  bits : ∀ i, bb i < 2 ^ 32
  /-- The sites of the opening, and the blocks of an attempt: at most `Tt` for `n ≤ 2 ^ 16`
  samples of the header reading and the step list. -/
  blocks : ∃ a₁ a₂ a₃, OpenSized G K₀ K₁ k a₁ a₂ a₃ ∧ ∀ n, n ≤ 2 ^ 16 →
    keyBlocks cb nc (2 * G.lanes₀ + 2 * G.lanes₁ + 4) cap bb (n + G.pins + a₁ + a₂ + a₃) ≤ Tt
  /-- The blocks of an attempt fit a counter of 64 bits. -/
  size : Tt ≤ 2 ^ 64
  /-- The closed form at `2 ^ 10` attempts and `2 ^ 64` queries is at most `2 ^ e / 2 ^ 256`,
  with `e + d = 256`. -/
  budget : ∃ H M A e, h₁ ≤ H ∧ h₂ ≤ H ∧ 2 * (2 ^ h₁ + 2 ^ h₂) ≤ M ∧
    9 * (2 ^ h₁ + 2 ^ h₂) + 21 ≤ A ∧
    2 ^ H * (2 * (2 ^ 64 + 2 ^ 64 + 2 ^ 10 * (Tt + M))) ≤ 2 ^ 256 ∧
    2 ^ 10 * (2 ^ 64 + 2 ^ 64 + 2 ^ 10 * (Tt + M)) * (A + 8 * Tt) ≤ 2 ^ e ∧ e + d = 256

/-- **The numbers of the opening of IronwoodJoinSplit with two inputs**: `OpeningNumbers` at
`Geometry.joinSplit2` and the placement `joinSplit2S`, with challenges of `64` blocks, trees of
`2 ^ 18` and `2 ^ 17` columns, the caps `64`, the cap `128` and the bits `joinSplit2Bits` of the
searches of the opening, for a step list with at most `357` searches of the compact proof and
`40` of the circuit transcript. An attempt reads at most `130811017` blocks for at most `2 ^ 16`
samples of the header reading and the step list (`joinSplit2_keyBlocks`), and the number is `1 /
2 ^ 149`. These are the numerals of the proofs of the pinned endpoints at this opening; nothing
is measured again. -/
theorem joinSplit2_openingNumbers :
    OpeningNumbers Geometry.joinSplit2 joinSplit2S 64 18 17 64 64 128 joinSplit2Bits 357 40
      130811017 149 where
  leaf := joinSplit2_leafRoom
  tree := by norm_num
  width := (joinSplit2_squeezes 0).2.2.2
  guess := ⟨⟨0, by decide⟩, rfl, columnGuess_small (by decide)⟩
  queries := by decide
  bits := fun i => (joinSplit2Bits_le i).trans_lt (by norm_num)
  blocks := ⟨35, 66, 119, joinSplit2_openSized, fun n hn => by
    have h16 : (2 : ℕ) ^ 16 = 65536 := by norm_num
    have e : n + Geometry.joinSplit2.pins + 35 + 66 + 119 = n + 222 := by
      have h2 : Geometry.joinSplit2.pins = 2 := rfl
      omega
    rw [e]
    exact (joinSplit2_keyBlocks n).trans_le (by omega)⟩
  size := by norm_num
  budget := ⟨18, 2 ^ 20, 2 ^ 22, 107, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **The numbers of the opening of OrchardRecovery**: `OpeningNumbers` at
`Geometry.orchardRecovery` and the placement `orchardRecoveryS`, with challenges of `64` blocks,
trees of `2 ^ 18` and `2 ^ 17` columns, the caps `64`, the cap `128` and the bits
`recovery16Bits` of the searches of the opening, for a step list with at most `369` searches of
the compact proof and `41` of the circuit transcript. An attempt reads at most `111543463`
blocks for at most `2 ^ 16` samples of the header reading and the step list
(`orchardRecovery_keyBlocks`), and the number is `1 / 2 ^ 149`. These are the numerals of the
proofs of the pinned endpoints at this opening; nothing is measured again. -/
theorem orchardRecovery_openingNumbers :
    OpeningNumbers Geometry.orchardRecovery orchardRecoveryS 64 18 17 64 64 128 recovery16Bits 369
      41 111543463 149 where
  leaf := orchardRecovery_leafRoom
  tree := by norm_num
  width := (orchardRecovery_squeezes 0).2.2.2
  guess := ⟨⟨0, by decide⟩, rfl, columnGuess_small (by decide)⟩
  queries := by decide
  bits := fun i => (recovery16Bits_le i).trans_lt (by norm_num)
  blocks := ⟨35, 66, 124, orchardRecovery_openSized, fun n hn => by
    have h16 : (2 : ℕ) ^ 16 = 65536 := by norm_num
    have e : n + Geometry.orchardRecovery.pins + 35 + 66 + 124 = n + 227 := by
      have h2 : Geometry.orchardRecovery.pins = 2 := rfl
      omega
    rw [e]
    exact (orchardRecovery_keyBlocks n).trans_le (by omega)⟩
  size := by norm_num
  budget := ⟨18, 2 ^ 20, 2 ^ 22, 107, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **The numbers of the opening of SaplingRecovery**: `OpeningNumbers` at
`Geometry.saplingRecovery` and the placement `saplingRecoveryS`, with challenges of `64` blocks,
trees of `2 ^ 18` and `2 ^ 17` columns, the caps `64`, the cap `128` and the bits
`recovery16Bits` of the searches of the opening, for a step list with at most `370` searches of
the compact proof and `43` of the circuit transcript. An attempt reads at most `111871159`
blocks for at most `2 ^ 16` samples of the header reading and the step list
(`saplingRecovery_keyBlocks`), and the number is `1 / 2 ^ 149`. These are the numerals of the
proofs of the pinned endpoints at this opening; nothing is measured again. -/
theorem saplingRecovery_openingNumbers :
    OpeningNumbers Geometry.saplingRecovery saplingRecoveryS 64 18 17 64 64 128 recovery16Bits 370
      43 111871159 149 where
  leaf := saplingRecovery_leafRoom
  tree := by norm_num
  width := (saplingRecovery_squeezes 0).2.2.2
  guess := ⟨⟨0, by decide⟩, rfl, columnGuess_small (by decide)⟩
  queries := by decide
  bits := fun i => (recovery16Bits_le i).trans_lt (by norm_num)
  blocks := ⟨35, 66, 127, saplingRecovery_openSized, fun n hn => by
    have h16 : (2 : ℕ) ^ 16 = 65536 := by norm_num
    have e : n + Geometry.saplingRecovery.pins + 35 + 66 + 127 = n + 230 := by
      have h2 : Geometry.saplingRecovery.pins = 2 := rfl
      omega
    rw [e]
    exact (saplingRecovery_keyBlocks n).trans_le (by omega)⟩
  size := by norm_num
  budget := ⟨18, 2 ^ 20, 2 ^ 22, 107, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **The numbers of the opening of IronwoodJoinSplit with five inputs**: `OpeningNumbers` at
`Geometry.joinSplit5` and the placement `joinSplit5S`, with challenges of `64` blocks, trees of
`2 ^ 19` and `2 ^ 18` columns, the caps `64`, the cap `128` and the bits `recovery17Bits` of the
searches of the opening, for a step list with at most `394` searches of the compact proof and
`44` of the circuit transcript. An attempt reads at most `113575113` blocks for at most `2 ^ 16`
samples of the header reading and the step list (`joinSplit5_keyBlocks`), and the number is `1 /
2 ^ 149`. These are the numerals of the proofs of the pinned endpoints at this opening; nothing
is measured again. -/
theorem joinSplit5_openingNumbers :
    OpeningNumbers Geometry.joinSplit5 joinSplit5S 64 19 18 64 64 128 recovery17Bits 394 44
      113575113 149 where
  leaf := joinSplit5_leafRoom
  tree := by norm_num
  width := (joinSplit5_squeezes 0).2.2.2
  guess := ⟨⟨0, by decide⟩, rfl, columnGuess_small (by decide)⟩
  queries := by decide
  bits := fun i => (recovery17Bits_le i).trans_lt (by norm_num)
  blocks := ⟨35, 66, 124, joinSplit5_openSized, fun n hn => by
    have h16 : (2 : ℕ) ^ 16 = 65536 := by norm_num
    have e : n + Geometry.joinSplit5.pins + 35 + 66 + 124 = n + 227 := by
      have h2 : Geometry.joinSplit5.pins = 2 := rfl
      omega
    rw [e]
    exact (joinSplit5_keyBlocks n).trans_le (by omega)⟩
  size := by norm_num
  budget := ⟨19, 2 ^ 21, 2 ^ 23, 107, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **The numbers of the opening of the key switch**: `OpeningNumbers` at `Geometry.keySwitch`
and the placement `keySwitchS`, with challenges of `128` blocks, trees of `2 ^ 13` and `2 ^ 13`
columns, the caps `128`, the cap `128` and the bits `keySwitchBits` of the searches of the
opening, for a step list with at most `300` searches of the compact proof and `34` of the
circuit transcript. An attempt reads at most `33097210` blocks for at most `2 ^ 16` samples of
the header reading and the step list (`keySwitch_keyBlocks`), and the number is `1 / 2 ^ 152`.
These are the numerals of the proofs of the pinned endpoints at this opening; nothing is
measured again.

No statement uses this value. It shows that the generic statement
`key_firstUpper_pallas_rom_numeric_successOnly_chk_finite_security` applies at the key switch
with the number of `keySwitchKey_firstUpper_profile_rom_chk_finite_security`, which is proved
by its own statements in `KeyRomFirstUpper.lean`. -/
theorem keySwitch_openingNumbers :
    OpeningNumbers Geometry.keySwitch keySwitchS 128 13 13 128 128 128 keySwitchBits 300 34 33097210
      152 where
  leaf := keySwitch_leafRoom
  tree := by norm_num
  width := (keySwitch_squeezes 0).2.2.2
  guess := ⟨⟨0, by decide⟩, rfl, columnGuess_small (by decide)⟩
  queries := by decide
  bits := fun i => (keySwitchBits_le i).trans_lt (by norm_num)
  blocks := ⟨35, 130, 203, keySwitch_openSized, fun n hn => by
    have h16 : (2 : ℕ) ^ 16 = 65536 := by norm_num
    have e : n + Geometry.keySwitch.pins + 35 + 130 + 203 = n + 370 := by
      have h2 : Geometry.keySwitch.pins = 2 := rfl
      omega
    rw [e]
    exact (keySwitch_keyBlocks n).trans_le (by omega)⟩
  size := by norm_num
  budget := ⟨13, 2 ^ 15, 2 ^ 18, 104, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **The numbers of the opening of the key switch validity**: `OpeningNumbers` at
`Geometry.keySwitchValidity` and the placement `keySwitchValidityS`, with challenges of `64`
blocks, trees of `2 ^ 19` and `2 ^ 17` columns, the caps `64`, the cap `128` and the bits
`keySwitchValidityBits` of the searches of the opening, for a step list with at most `395`
searches of the compact proof and `44` of the circuit transcript. An attempt reads at most
`113968368` blocks for at most `2 ^ 16` samples of the header reading and the step list
(`keySwitchValidity_keyBlocks`), and the number is `1 / 2 ^ 149`. These are the numerals of the
proofs of the pinned endpoints at this opening; nothing is measured again. -/
theorem keySwitchValidity_openingNumbers :
    OpeningNumbers Geometry.keySwitchValidity keySwitchValidityS 64 19 17 64 64 128
      keySwitchValidityBits 395 44 113968368 149 where
  leaf := keySwitchValidity_leafRoom
  tree := by norm_num
  width := (keySwitchValidity_squeezes 0).2.2.2
  guess := ⟨⟨0, by decide⟩, rfl, columnGuess_small (by decide)⟩
  queries := by decide
  bits := fun i => (keySwitchValidityBits_le i).trans_lt (by norm_num)
  blocks := ⟨35, 66, 136, keySwitchValidity_openSized, fun n hn => by
    have h16 : (2 : ℕ) ^ 16 = 65536 := by norm_num
    have e : n + Geometry.keySwitchValidity.pins + 35 + 66 + 136 = n + 239 := by
      have h2 : Geometry.keySwitchValidity.pins = 2 := rfl
      omega
    rw [e]
    exact (keySwitchValidity_keyBlocks n).trans_le (by omega)⟩
  size := by norm_num
  budget := ⟨19, 2 ^ 21, 2 ^ 23, 107, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **The numbers of the opening of the Orchard key switch**: `OpeningNumbers` at
`Geometry.keySwitchOrchard` and the placement `keySwitchOrchardS`, with challenges of `64`
blocks, trees of `2 ^ 19` and `2 ^ 18` columns, the caps `64`, the cap `128` and the bits
`keySwitchOrchardBits` of the searches of the opening, for a step list with at most `395`
searches of the compact proof and `44` of the circuit transcript. An attempt reads at most
`114427094` blocks for at most `2 ^ 16` samples of the header reading and the step list
(`keySwitchOrchard_keyBlocks`), and the number is `1 / 2 ^ 149`. These are the numerals of the
proofs of the pinned endpoints at this opening; nothing is measured again. -/
theorem keySwitchOrchard_openingNumbers :
    OpeningNumbers Geometry.keySwitchOrchard keySwitchOrchardS 64 19 18 64 64 128
      keySwitchOrchardBits 395 44 114427094 149 where
  leaf := keySwitchOrchard_leafRoom
  tree := by norm_num
  width := (keySwitchOrchard_squeezes 0).2.2.2
  guess := ⟨⟨0, by decide⟩, rfl, columnGuess_small (by decide)⟩
  queries := by decide
  bits := fun i => (keySwitchOrchardBits_le i).trans_lt (by norm_num)
  blocks := ⟨35, 66, 128, keySwitchOrchard_openSized, fun n hn => by
    have h16 : (2 : ℕ) ^ 16 = 65536 := by norm_num
    have e : n + Geometry.keySwitchOrchard.pins + 35 + 66 + 128 = n + 231 := by
      have h2 : Geometry.keySwitchOrchard.pins = 2 := rfl
      omega
    rw [e]
    exact (keySwitchOrchard_keyBlocks n).trans_le (by omega)⟩
  size := by norm_num
  budget := ⟨19, 2 ^ 21, 2 ^ 23, 107, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ## The one statement, for the prover built at pad addresses -/

section GenericPallas

variable {Fp : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] {Stmt Wit HC Hd : Type}
  {p : Profile} {m : ℕ} {G : Geometry} {S : Placement G} {header : Stmt → HC → Hd}

variable (R₀ : HeaderReading Stmt HC Hd header G) (fq2 : Block → Fp64.Fq2)
  (k : ℕ) [NeZero k] (h₁ h₂ K₀ K₁ : ℕ) (hq₀ : G.queries₀ ≤ 2 ^ h₁)
  (hq₁ : G.queries₁ ≤ 2 ^ h₂) (Why : Type)

variable (Ad : PadAddresses) (words packingLog : ℕ) (coord : F128 → Fin p.lanes → F128)
  (basis dual : Fin p.lanes → F128) (rho : F128) (g : F128ˣ) (active : ℕ)
  (data : Stmt → Wit → ℕ → Bool) (C : Canon Fp m) (limbBits digits slots : ℕ)
  (limbs : Ctx Stmt (Hd × (Fin G.pins → F128)) (Fin G.pins → F128) → List Limb)
  (gate : Ctx Stmt (Hd × (Fin G.pins → F128)) (Fin G.pins → F128) →
    (Fin p.eqLog → Fp) → Gate Fp)
  (circuit : Ctx Stmt (Hd × (Fin G.pins → F128)) (Fin G.pins → F128) → Circuit F128)
  (gateWeight : Ctx Stmt (Hd × (Fin G.pins → F128)) (Fin G.pins → F128) →
    List F128 → ℕ → F128)
  (bindWeight : Ctx Stmt (Hd × (Fin G.pins → F128)) (Fin G.pins → F128) →
    List (Event p Fp Fp64.Fq2) → ℕ → F128)

/-- The Pallas side at the pad addresses. -/
local notation "𝔄" =>
  (PadAddresses.pallas Ad p words packingLog basis fq2Quadratic active data C limbBits digits
    slots limbs gate :
      Pallas p words Fp64.modulus m Fp Fp64.Fq2 Stmt Wit (Hd × (Fin G.pins → F128))
        (Fin G.pins → F128))

/-- The source of the tables at the pad addresses. -/
local notation "𝒮" =>
  (PadAddresses.pallasSource Ad words packingLog basis g fq2Quadratic active data C limbBits
    digits slots limbs gate circuit gateWeight bindWeight :
      Source p Fp Fp64.Fq2 Stmt (Hd × (Fin G.pins → F128)) (Fin G.pins → F128))

/-- The compiled relation at the pad addresses. -/
local notation "𝒫" =>
  (PadAddresses.pallasCompiled Ad words packingLog coord basis dual rho g fq2Quadratic active
    data C limbBits digits slots limbs gate circuit gateWeight bindWeight :
      Compiled p Fp Fp64.Fq2 Stmt (Hd × (Fin G.pins → F128)) (Fin G.pins → F128))

/-- The bridge of the Pallas side. -/
local notation "𝔅" =>
  (Pallas.bridge 𝒫 𝔄 :
    Bridge p words Fp64.modulus Fp Fp64.Fq2 Stmt Wit (Hd × (Fin G.pins → F128))
      (Fin G.pins → F128))

variable (Lay : LayoutS.DataLayout S (DataIdx p words)) (piv : Fin G.pins → S.PadIdx)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
  (ser serO : RoundMsg (Fin G.pins → F128) (Chunk (sorts Fp Fp64.Fq2)) F128 → List UInt8)
  {Aux γ : Type} (T : StepSites) (cap : ℕ) (bb : ℕ → ℕ) (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (f₁ f₂ f₃ : Framer)

variable [chk : PublicCheck S] in
/-- **The real game at a key opening for the prover built at pad addresses, with the message
before the search and the short round challenge, for every geometry.**
`keyFirstUpperRealGameChk` for the compiled relation, the source of the tables, the committed
rows and the prover model of the model of the Pallas side at the addresses `Ad`. The geometry,
the placement, the layout `Lay` of the data, the pivots, the trees, the caps and the bits are
parameters; `keySwitchFirstUpperPallasRealGameChk` is the case of the key switch. The
definition claims nothing. -/
noncomputable def keyFirstUpperPallasRealGameChk (Satisfies : Stmt → Wit → Prop) (x : Stmt)
    (w : Wit) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  keyFirstUpperRealGameChk (P := 𝒫) R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why Lay piv paths₁ paths₂ ser
    serO 𝒮 T cap bb stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ (Bridge.rows 𝒫 𝔅).committed
    ((Bridge.rows 𝒫 𝔅).model 𝒫) Satisfies x w c pre post

variable [chk : PublicCheck S] in
/-- **The simulated game at a key opening for the prover built at pad addresses, with the
message before the search and the short round challenge, for every geometry.**
`keyFirstUpperSimGameChk` for the compiled relation `PadAddresses.pallasCompiled`. Neither a
witness nor the relation `Satisfies` is an argument. -/
noncomputable def keyFirstUpperPallasSimGameChk (x : Stmt) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  keyFirstUpperSimGameChk (P := 𝒫) R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why Lay piv paths₁ paths₂ ser
    serO T cap bb stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ x c pre post

variable [chk : PublicCheck S] in
/-- **The number at a key opening from the numbers of the key and facts on the compiled
circuit, with the message before the search and the short round challenge: at most
`1 / 2 ^ d`**, for at most `2 ^ 10` attempts and an observer that asks each oracle at most
`2 ^ 64` times before the proof and `2 ^ 64` times after it. For every geometry, placement,
profile and pad addresses.

It is `key_firstUpper_rom_successOnly_chk_finite_security` for the prover built at pad
addresses, with `TF` proved (`pallas_tableFacts_of_data`, at the laws of `upperDecoder`) and
the closed form rounded by the numbers `hK` of the key. The profile enters through `hT`, the
sizes of the sites at `upperCnt`, with at most the searches `cb`, `nc` of the key (`hcb`,
`hnc`), and `hn`: the header reading and the step list have at most `2 ^ 16` samples at
`upperCnt`. The facts `hshape`, `hread`, `hcirc`, `hrel` on the compiled circuit are proved
for no circuit of Hinoki. The framers are short.

The number is a bound that is proved, not the distance of the two games. A reader may
conclude only success-only zero knowledge of the designed prover, with the check of a
`PublicCheck`, for a key whose numbers `hK` hold. Nothing on completeness, nothing on
soundness, and no statement that the prover of the Rust is this prover: the listed differences
of the transcript other than the order of message and search and the challenge of 16 bytes
stay (module docstring). -/
theorem key_firstUpper_pallas_rom_numeric_successOnly_chk_finite_security
    {Satisfies : Stmt → Wit → Prop} {cb nc Tt d : ℕ}
    (hK : OpeningNumbers G S k h₁ h₂ K₀ K₁ cap bb cb nc Tt d)
    (hf₁ : f₁.Short) (hf₂ : f₂.Short) (hf₃ : f₃.Short)
    (N : KeyNumbers Ad p active limbBits digits)
    (D : DualBasis 128 coord basis dual rho) (hpk : 2 ^ packingLog ≤ p.lanes)
    (hpacking : packingLog ≤ p.logBits) (hend : Ad.endBit ≤ words * 2 ^ packingLog)
    (hm : m ≤ 2 ^ 256) (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + digits ≤ p.columns)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ limbBits)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ limbBits - 1) ^ 2 < 2 ^ p.columnBits)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ active * 2 ^ p.rowsLog)
    (hshape : ∀ cx, (circuit cx).WellFormed p.productLog)
    (hread : ∀ cx, (circuit cx).Below Ad.firstBit)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin G.pins → F128)) (Fin G.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ p.logBits) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin G.pins → F128)) (Fin G.pins → F128)) (w : Wit),
      Satisfies cx.stmt w →
      ∀ e : Fin p.eqLog → Fp,
        gateSum p.groups p.gateRounds
            ((gate cx e).table slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc' : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) upperCnt (schedule p)) cbits nc')
    (hcb : cbits.length ≤ cb) (hnc : nc' ≤ nc)
    (hn : R₀.nh + nRounds (kind p) upperCnt (schedule p) ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    EventClose
      (keyFirstUpperPallasRealGameChk R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why Ad words packingLog coord
        basis dual rho g active data C limbBits digits slots limbs gate circuit gateWeight
        bindWeight Lay piv paths₁ paths₂ ser serO T cap bb stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃
        Satisfies x w c pre post)
      (keyFirstUpperPallasSimGameChk R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why Ad words packingLog coord
        basis dual rho g active data C limbBits digits slots limbs gate circuit gateWeight
        bindWeight Lay piv paths₁ paths₂ ser serO T cap bb stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃
        x c pre post)
      (1 / 2 ^ d) := by
  obtain ⟨k₀, hk₀, hg⟩ := hK.guess
  obtain ⟨a₁, a₂, a₃, hO, hB⟩ := hK.blocks
  obtain ⟨H, M, A, e, hh₁, hh₂, hM, hA, hX, hnum, hed⟩ := hK.budget
  have hTt : keyBlocks cbits.length nc' (2 * G.lanes₀ + 2 * G.lanes₁ + 4) cap bb
      (R₀.nh + G.pins + nRounds (kind p) upperCnt (schedule p) + a₁ + a₂ + a₃) ≤ Tt := by
    have e' : R₀.nh + G.pins + nRounds (kind p) upperCnt (schedule p) + a₁ + a₂ + a₃ =
        R₀.nh + nRounds (kind p) upperCnt (schedule p) + G.pins + a₁ + a₂ + a₃ := by omega
    rw [e']
    exact (keyBlocks_mono _ cap bb hcb hnc le_rfl).trans (hB _ hn)
  exact (key_firstUpper_rom_successOnly_chk_finite_security (P := 𝒫) R₀ fq2 k h₁ h₂ K₀ K₁ hq₀
    hq₁ Why Lay piv paths₁ paths₂ ser serO 𝒮 T cap bb stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ hf₁
    hf₂ hf₃ hK.leaf hK.tree k₀ hk₀ hK.width hg _ _ Satisfies
    (pallas_tableFacts_of_data Ad words packingLog coord basis dual rho g active data C limbBits
      digits slots limbs gate circuit gateWeight bindWeight Why N D hpk hpacking hend hm hslot
      hpos hwidth hlen hlimb hshape hread hcirc hrel)
    hall₀ hK.queries hser hserO hO hT hK.bits hstmt hhead hhdr hhdrO₁ hhdrO₂ hTt hK.size hh₁
    hh₂ hM hA hw c (2 ^ 64) (2 ^ 64) hpre hpost hQ₁ hQ₃
    ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _))).trans hX)).mono
    (key_numeric_error_bound_le hc hnum hed)

end GenericPallas

/-! ## The profile of IronwoodJoinSplit with two inputs -/

/-- The sites of the step list of IronwoodJoinSplit with two inputs with the round challenge of
the Pallas gate read from 16 bytes: `StepSites.ofProfileUpper` of its profile, where
`joinSplit2Sites` is `StepSites.ofProfile`. -/
def joinSplit2UpperSites : StepSites :=
  StepSites.ofProfileUpper (Profile.joinSplit2 0)

/-- **The sizes of the sites `joinSplit2UpperSites`**: every site is good, the blocks of streams
are the samples of the step list at `upperCnt`, which are `701` (`joinSplit2_upper_nRounds`),
and the searches are those of `joinSplit2Sites_sized`: `357` of the compact proof with the bits
`joinSplit2CompactBits` and `40` of the circuit transcript. By `StepSites.ofProfileUpper_sized`:
the table changes the samples of a round of the gate and no search. -/
theorem joinSplit2UpperSites_sized (slackBits : ℕ) :
    joinSplit2UpperSites.Sized (nRounds (kind (Profile.joinSplit2 slackBits)) upperCnt
      (schedule (Profile.joinSplit2 slackBits))) joinSplit2CompactBits 40 := by
  have h := StepSites.ofProfileUpper_sized (joinSplit2Sites_sized 0)
  rw [joinSplit2_upper_nRounds] at h
  rw [joinSplit2_upper_nRounds]
  exact h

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
  (f₁ f₂ f₃ : Framer)

variable [chk : PublicCheck joinSplit2S] in
/-- **Zero knowledge of the designed prover at the profile of IronwoodJoinSplit with two inputs,
with the message absorbed before the search and the round challenge of the Pallas gate read from
16 bytes: the real and the simulated game are within `1 / 2 ^ 149`**, for at most `2 ^ 10`
attempts and `2 ^ 64` queries to each oracle before and after the proof. The games are
`keyFirstUpperPallasRealGameChk` and `keyFirstUpperPallasSimGameChk` at the numerals of
`joinSplit2ProfileRealGame`: the geometry `Geometry.joinSplit2`, the placement `joinSplit2S`,
trees of `2 ^ 18` and `2 ^ 17` columns, the caps `64`, the pad addresses `joinSplit2Addresses`,
`30047` witness words of `2 ^ 7` bits and `37` data columns; with the sites
`joinSplit2UpperSites` in place of `joinSplit2Sites`. Their first tree has no salts.

It is the statement of `joinSplit2_profile_rom_chk_finite_security` with the decoder
`upperDecoder` for `rustDecoder`, the layout `keyFirstChains` for `keyWorkChains`, the sites
`joinSplit2UpperSites` for `joinSplit2Sites` and the rounds `firstAt` for the gates. **The
number is the same.** The step list has `701` samples where that statement has `716`, so `hn`
asks `R₀.nh + 701 ≤ 2 ^ 16`, and `hframe` is replaced by `hf₁`, `hf₂`, `hf₃`: the framers are
short. The check is that of a `PublicCheck`; the pruned check is the instance
`PublicCheck.pruned joinSplit2S`.

The facts on the compiled circuit are assumed and proved for no circuit of Hinoki: `hshape`,
`hread`, `hcirc`, `hrel` and the limbs `hslot`, `hpos`, `hwidth`, `hlen`, `hlimb`. The other
hypotheses are those of `joinSplit2_profile_rom_chk_finite_security`.

A reader may conclude only success-only zero knowledge of the designed prover, in this form with
the check of a `PublicCheck`, at the cap of `2 ^ 16` of the model on a search of the compact
proof.

Not claimed. That the prover of the Rust is this prover: the other listed differences of the
transcript stay (the digest handed to the ring switch, the context sample, prime sampling, Fp64
sampling, the framing of the first opening, the absorbs that are not messages, the caps of the
searches), and the framers and the headers are parameters (module docstring of
`KeyRomFirstUpper.lean`). No pruned wrapper, no instance theorem that the hypotheses are jointly
satisfiable, and no uncapped form are stated. Nothing on completeness: the retry policy at this
key is bounded for the gates only; so no release and no composed statement in this order.
Nothing on soundness. -/
theorem joinSplit2_firstUpper_profile_rom_chk_finite_security
    {Satisfies : Stmt → Wit → Prop} (hf₁ : f₁.Short) (hf₂ : f₂.Short) (hf₃ : f₃.Short)
    (D : DualBasis 128 coord basis dual rho)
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
    (hn : R₀.nh + 701 ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    EventClose
      (keyFirstUpperPallasRealGameChk (Fp := PallasBaseField) (p := Profile.joinSplit2 slackBits) R₀
        fq2 64 18 17 64 64 joinSplit2_queries₀_le joinSplit2_queries₁_le Why joinSplit2Addresses
        30047 7 coord basis dual rho g 37 data pallasCanon 20 13 slots limbs gate circuit gateWeight
        bindWeight (joinSplit2Layout (Profile.joinSplit2 slackBits) 30047
        (joinSplit2_dataBlocks slackBits)) joinSplit2Piv paths₁ paths₂ ser serO joinSplit2UpperSites
        128 joinSplit2Bits stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ Satisfies x w c pre post)
      (keyFirstUpperPallasSimGameChk (Fp := PallasBaseField) (p := Profile.joinSplit2 slackBits) R₀
        fq2 64 18 17 64 64 joinSplit2_queries₀_le joinSplit2_queries₁_le Why joinSplit2Addresses
        30047 7 coord basis dual rho g 37 data pallasCanon 20 13 slots limbs gate circuit gateWeight
        bindWeight (joinSplit2Layout (Profile.joinSplit2 slackBits) 30047
        (joinSplit2_dataBlocks slackBits)) joinSplit2Piv paths₁ paths₂ ser serO joinSplit2UpperSites
        128 joinSplit2Bits stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ x c pre post)
      (1 / 2 ^ 149) := by
  have hread' : ∀ cx, (circuit cx).Below joinSplit2Addresses.firstBit := by
    rw [joinSplit2Addresses_starts.1]
    exact hread
  have hn' : R₀.nh + nRounds (kind (Profile.joinSplit2 slackBits)) upperCnt
      (schedule (Profile.joinSplit2 slackBits)) ≤ 2 ^ 16 := by
    rw [joinSplit2_upper_nRounds]
    exact hn
  exact key_firstUpper_pallas_rom_numeric_successOnly_chk_finite_security (Fp := PallasBaseField) (p
    := Profile.joinSplit2 slackBits) R₀ fq2 64 18 17 64 64 joinSplit2_queries₀_le
    joinSplit2_queries₁_le Why joinSplit2Addresses 30047 7 coord basis dual rho g 37 data
    pallasCanon 20 13 slots limbs gate circuit gateWeight bindWeight (joinSplit2Layout
    (Profile.joinSplit2 slackBits) 30047 (joinSplit2_dataBlocks slackBits)) joinSplit2Piv paths₁
    paths₂ ser serO joinSplit2UpperSites 128 joinSplit2Bits stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃
    joinSplit2_openingNumbers hf₁ hf₂ hf₃ (joinSplit2_keyNumbers slackBits) D
    (show 2 ^ 7 ≤ 128 by norm_num) (show 7 ≤ 22 by norm_num) joinSplit2_end_le (by decide +kernel)
    hslot hpos hwidth hlen hlimb hshape hread' hcirc hrel hall₀ hser hserO
    (joinSplit2UpperSites_sized slackBits) (le_of_eq joinSplit2CompactBits_length) (le_refl 40) hn'
    hstmt hhead hhdr hhdrO₁ hhdrO₂ hw hc hpre hpost hQ₁ hQ₃

end JoinSplit2

/-! ## The profile of OrchardRecovery -/

/-- The sites of the step list of OrchardRecovery with the round challenge of the Pallas gate
read from 16 bytes: `StepSites.ofProfileUpper` of its profile, where `orchardRecoverySites` is
`StepSites.ofProfile`. -/
def orchardRecoveryUpperSites : StepSites :=
  StepSites.ofProfileUpper (Profile.orchardRecovery 0)

/-- **The sizes of the sites `orchardRecoveryUpperSites`**: every site is good, the blocks of
streams are the samples of the step list at `upperCnt`, which are `717`
(`orchardRecovery_upper_nRounds`), and the searches are those of `orchardRecoverySites_sized`:
`369` of the compact proof with the bits `orchardRecoveryCompactBits` and `41` of the circuit
transcript. By `StepSites.ofProfileUpper_sized`: the table changes the samples of a round of the
gate and no search. -/
theorem orchardRecoveryUpperSites_sized (slackBits : ℕ) :
    orchardRecoveryUpperSites.Sized (nRounds (kind (Profile.orchardRecovery slackBits)) upperCnt
      (schedule (Profile.orchardRecovery slackBits))) orchardRecoveryCompactBits 41 := by
  have h := StepSites.ofProfileUpper_sized (orchardRecoverySites_sized 0)
  rw [orchardRecovery_upper_nRounds] at h
  rw [orchardRecovery_upper_nRounds]
  exact h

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
  (f₁ f₂ f₃ : Framer)

variable [chk : PublicCheck orchardRecoveryS] in
/-- **Zero knowledge of the designed prover at the profile of OrchardRecovery, with the message
absorbed before the search and the round challenge of the Pallas gate read from 16 bytes: the
real and the simulated game are within `1 / 2 ^ 149`**, for at most `2 ^ 10` attempts and `2 ^
64` queries to each oracle before and after the proof. The games are
`keyFirstUpperPallasRealGameChk` and `keyFirstUpperPallasSimGameChk` at the numerals of
`orchardRecoveryProfileRealGame`: the geometry `Geometry.orchardRecovery`, the placement
`orchardRecoveryS`, trees of `2 ^ 18` and `2 ^ 17` columns, the caps `64`, the pad addresses
`orchardRecoveryAddresses`, `33632` witness words of `2 ^ 7` bits and `64` data columns; with
the sites `orchardRecoveryUpperSites` in place of `orchardRecoverySites`. Their first tree has
no salts.

It is the statement of `orchardRecovery_profile_rom_finite_security` with the decoder
`upperDecoder` for `rustDecoder`, the layout `keyFirstChains` for `keyWorkChains`, the sites
`orchardRecoveryUpperSites` for `orchardRecoverySites` and the rounds `firstAt` for the gates.
**The number is the same.** The step list has `717` samples where that statement has `732`, so
`hn` asks `R₀.nh + 717 ≤ 2 ^ 16`, and `hframe` is replaced by `hf₁`, `hf₂`, `hf₃`: the framers
are short. The check is that of a `PublicCheck`, where that statement has the pruned check, the
instance `PublicCheck.pruned orchardRecoveryS`.

The facts on the compiled circuit are assumed and proved for no circuit of Hinoki: `hshape`,
`hread`, `hcirc`, `hrel` and the limbs `hslot`, `hpos`, `hwidth`, `hlen`, `hlimb`. The other
hypotheses are those of `orchardRecovery_profile_rom_finite_security`.

A reader may conclude only success-only zero knowledge of the designed prover, in this form with
the check of a `PublicCheck`, at the cap of `2 ^ 16` of the model on a search of the compact
proof.

Not claimed. That the prover of the Rust is this prover: the other listed differences of the
transcript stay (the digest handed to the ring switch, the context sample, prime sampling, Fp64
sampling, the framing of the first opening, the absorbs that are not messages, the caps of the
searches), and the framers and the headers are parameters (module docstring of
`KeyRomFirstUpper.lean`). No pruned wrapper, no instance theorem that the hypotheses are jointly
satisfiable, and no uncapped form are stated. Nothing on completeness: the retry policy at this
key is bounded for the gates only; so no release and no composed statement in this order.
Nothing on soundness. -/
theorem orchardRecovery_firstUpper_profile_rom_chk_finite_security
    {Satisfies : Stmt → Wit → Prop} (hf₁ : f₁.Short) (hf₂ : f₂.Short) (hf₃ : f₃.Short)
    (D : DualBasis 128 coord basis dual rho)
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
    (hn : R₀.nh + 717 ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    EventClose
      (keyFirstUpperPallasRealGameChk (Fp := PallasBaseField) (p := Profile.orchardRecovery
        slackBits) R₀ fq2 64 18 17 64 64 orchardRecovery_queries₀_le orchardRecovery_queries₁_le Why
        orchardRecoveryAddresses 33632 7 coord basis dual rho g 64 data pallasCanon 20 13 slots
        limbs gate circuit gateWeight bindWeight (orchardRecoveryLayout
        (Profile.orchardRecovery slackBits) 33632 (orchardRecovery_dataBlocks slackBits))
        orchardRecoveryPiv paths₁ paths₂ ser serO orchardRecoveryUpperSites 128 recovery16Bits stmt
        head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ Satisfies x w c pre post)
      (keyFirstUpperPallasSimGameChk (Fp := PallasBaseField) (p := Profile.orchardRecovery
        slackBits) R₀ fq2 64 18 17 64 64 orchardRecovery_queries₀_le orchardRecovery_queries₁_le Why
        orchardRecoveryAddresses 33632 7 coord basis dual rho g 64 data pallasCanon 20 13 slots
        limbs gate circuit gateWeight bindWeight (orchardRecoveryLayout
        (Profile.orchardRecovery slackBits) 33632 (orchardRecovery_dataBlocks slackBits))
        orchardRecoveryPiv paths₁ paths₂ ser serO orchardRecoveryUpperSites 128 recovery16Bits stmt
        head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ x c pre post)
      (1 / 2 ^ 149) := by
  have hread' : ∀ cx, (circuit cx).Below orchardRecoveryAddresses.firstBit := by
    rw [orchardRecoveryAddresses_starts.1]
    exact hread
  have hn' : R₀.nh + nRounds (kind (Profile.orchardRecovery slackBits)) upperCnt
      (schedule (Profile.orchardRecovery slackBits)) ≤ 2 ^ 16 := by
    rw [orchardRecovery_upper_nRounds]
    exact hn
  exact key_firstUpper_pallas_rom_numeric_successOnly_chk_finite_security (Fp := PallasBaseField) (p
    := Profile.orchardRecovery slackBits) R₀ fq2 64 18 17 64 64 orchardRecovery_queries₀_le
    orchardRecovery_queries₁_le Why orchardRecoveryAddresses 33632 7 coord basis dual rho g 64 data
    pallasCanon 20 13 slots limbs gate circuit gateWeight bindWeight (orchardRecoveryLayout
    (Profile.orchardRecovery slackBits) 33632 (orchardRecovery_dataBlocks slackBits))
    orchardRecoveryPiv paths₁ paths₂ ser serO orchardRecoveryUpperSites 128 recovery16Bits stmt head
    hdr hdrO₁ hdrO₂ f₁ f₂ f₃ orchardRecovery_openingNumbers hf₁ hf₂ hf₃ (orchardRecovery_keyNumbers
    slackBits) D (show 2 ^ 7 ≤ 128 by norm_num) (show 7 ≤ 23 by norm_num) orchardRecovery_end_le
    (by decide +kernel) hslot hpos hwidth hlen hlimb hshape hread' hcirc hrel hall₀ hser hserO
    (orchardRecoveryUpperSites_sized slackBits) (le_of_eq orchardRecoveryCompactBits_length)
    (le_refl 41) hn' hstmt hhead hhdr hhdrO₁ hhdrO₂ hw hc hpre hpost hQ₁ hQ₃

end OrchardRecovery

/-! ## The profile of SaplingRecovery -/

/-- The sites of the step list of SaplingRecovery with the round challenge of the Pallas gate
read from 16 bytes: `StepSites.ofProfileUpper` of its profile, where `saplingRecoverySites` is
`StepSites.ofProfile`. -/
def saplingRecoveryUpperSites : StepSites :=
  StepSites.ofProfileUpper (Profile.saplingRecovery 0)

/-- **The sizes of the sites `saplingRecoveryUpperSites`**: every site is good, the blocks of
streams are the samples of the step list at `upperCnt`, which are `703`
(`saplingRecovery_upper_nRounds`), and the searches are those of `saplingRecoverySites_sized`:
`370` of the compact proof with the bits `saplingRecoveryCompactBits` and `43` of the circuit
transcript. By `StepSites.ofProfileUpper_sized`: the table changes the samples of a round of the
gate and no search. -/
theorem saplingRecoveryUpperSites_sized (slackBits : ℕ) :
    saplingRecoveryUpperSites.Sized (nRounds (kind (Profile.saplingRecovery slackBits)) upperCnt
      (schedule (Profile.saplingRecovery slackBits))) saplingRecoveryCompactBits 43 := by
  have h := StepSites.ofProfileUpper_sized (saplingRecoverySites_sized 0)
  rw [saplingRecovery_upper_nRounds] at h
  rw [saplingRecovery_upper_nRounds]
  exact h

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
  (f₁ f₂ f₃ : Framer)

variable [chk : PublicCheck saplingRecoveryS] in
/-- **Zero knowledge of the designed prover at the profile of SaplingRecovery, with the message
absorbed before the search and the round challenge of the Pallas gate read from 16 bytes: the
real and the simulated game are within `1 / 2 ^ 149`**, for at most `2 ^ 10` attempts and `2 ^
64` queries to each oracle before and after the proof. The games are
`keyFirstUpperPallasRealGameChk` and `keyFirstUpperPallasSimGameChk` at the numerals of
`saplingRecoveryProfileRealGame`: the geometry `Geometry.saplingRecovery`, the placement
`saplingRecoveryS`, trees of `2 ^ 18` and `2 ^ 17` columns, the caps `64`, the pad addresses
`saplingRecoveryAddresses`, `51037` witness words of `2 ^ 7` bits and `98` data columns; with
the sites `saplingRecoveryUpperSites` in place of `saplingRecoverySites`. Their first tree has
no salts.

It is the statement of `saplingRecovery_profile_rom_finite_security` with the decoder
`upperDecoder` for `rustDecoder`, the layout `keyFirstChains` for `keyWorkChains`, the sites
`saplingRecoveryUpperSites` for `saplingRecoverySites` and the rounds `firstAt` for the gates.
**The number is the same.** The step list has `703` samples where that statement has `720`, so
`hn` asks `R₀.nh + 703 ≤ 2 ^ 16`, and `hframe` is replaced by `hf₁`, `hf₂`, `hf₃`: the framers
are short. The check is that of a `PublicCheck`, where that statement has the pruned check, the
instance `PublicCheck.pruned saplingRecoveryS`.

The facts on the compiled circuit are assumed and proved for no circuit of Hinoki: `hshape`,
`hread`, `hcirc`, `hrel` and the limbs `hslot`, `hpos`, `hwidth`, `hlen`, `hlimb`. The other
hypotheses are those of `saplingRecovery_profile_rom_finite_security`.

A reader may conclude only success-only zero knowledge of the designed prover, in this form with
the check of a `PublicCheck`, at the cap of `2 ^ 16` of the model on a search of the compact
proof.

Not claimed. That the prover of the Rust is this prover: the other listed differences of the
transcript stay (the digest handed to the ring switch, the context sample, prime sampling, Fp64
sampling, the framing of the first opening, the absorbs that are not messages, the caps of the
searches), and the framers and the headers are parameters (module docstring of
`KeyRomFirstUpper.lean`). No pruned wrapper, no instance theorem that the hypotheses are jointly
satisfiable, and no uncapped form are stated. Nothing on completeness: the retry policy at this
key is bounded for the gates only; so no release and no composed statement in this order.
Nothing on soundness. -/
theorem saplingRecovery_firstUpper_profile_rom_chk_finite_security
    {Satisfies : Stmt → Wit → Prop} (hf₁ : f₁.Short) (hf₂ : f₂.Short) (hf₃ : f₃.Short)
    (D : DualBasis 128 coord basis dual rho)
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
    (hn : R₀.nh + 703 ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    EventClose
      (keyFirstUpperPallasRealGameChk (Fp := PallasBaseField) (p := Profile.saplingRecovery
        slackBits) R₀ fq2 64 18 17 64 64 saplingRecovery_queries₀_le saplingRecovery_queries₁_le Why
        saplingRecoveryAddresses 51037 7 coord basis dual rho g 98 data pallasCanon 20 13 slots
        limbs gate circuit gateWeight bindWeight (saplingRecoveryLayout
        (Profile.saplingRecovery slackBits) 51037 (saplingRecovery_dataBlocks slackBits))
        saplingRecoveryPiv paths₁ paths₂ ser serO saplingRecoveryUpperSites 128 recovery16Bits stmt
        head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ Satisfies x w c pre post)
      (keyFirstUpperPallasSimGameChk (Fp := PallasBaseField) (p := Profile.saplingRecovery
        slackBits) R₀ fq2 64 18 17 64 64 saplingRecovery_queries₀_le saplingRecovery_queries₁_le Why
        saplingRecoveryAddresses 51037 7 coord basis dual rho g 98 data pallasCanon 20 13 slots
        limbs gate circuit gateWeight bindWeight (saplingRecoveryLayout
        (Profile.saplingRecovery slackBits) 51037 (saplingRecovery_dataBlocks slackBits))
        saplingRecoveryPiv paths₁ paths₂ ser serO saplingRecoveryUpperSites 128 recovery16Bits stmt
        head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ x c pre post)
      (1 / 2 ^ 149) := by
  have hread' : ∀ cx, (circuit cx).Below saplingRecoveryAddresses.firstBit := by
    rw [saplingRecoveryAddresses_starts.1]
    exact hread
  have hn' : R₀.nh + nRounds (kind (Profile.saplingRecovery slackBits)) upperCnt
      (schedule (Profile.saplingRecovery slackBits)) ≤ 2 ^ 16 := by
    rw [saplingRecovery_upper_nRounds]
    exact hn
  exact key_firstUpper_pallas_rom_numeric_successOnly_chk_finite_security (Fp := PallasBaseField) (p
    := Profile.saplingRecovery slackBits) R₀ fq2 64 18 17 64 64 saplingRecovery_queries₀_le
    saplingRecovery_queries₁_le Why saplingRecoveryAddresses 51037 7 coord basis dual rho g 98 data
    pallasCanon 20 13 slots limbs gate circuit gateWeight bindWeight (saplingRecoveryLayout
    (Profile.saplingRecovery slackBits) 51037 (saplingRecovery_dataBlocks slackBits))
    saplingRecoveryPiv paths₁ paths₂ ser serO saplingRecoveryUpperSites 128 recovery16Bits stmt head
    hdr hdrO₁ hdrO₂ f₁ f₂ f₃ saplingRecovery_openingNumbers hf₁ hf₂ hf₃ (saplingRecovery_keyNumbers
    slackBits) D (show 2 ^ 7 ≤ 128 by norm_num) (show 7 ≤ 23 by norm_num) saplingRecovery_end_le
    (by decide +kernel) hslot hpos hwidth hlen hlimb hshape hread' hcirc hrel hall₀ hser hserO
    (saplingRecoveryUpperSites_sized slackBits) (le_of_eq saplingRecoveryCompactBits_length)
    (le_refl 43) hn' hstmt hhead hhdr hhdrO₁ hhdrO₂ hw hc hpre hpost hQ₁ hQ₃

end SaplingRecovery

/-! ## The profile of IronwoodJoinSplit with five inputs -/

/-- The sites of the step list of IronwoodJoinSplit with five inputs with the round challenge of
the Pallas gate read from 16 bytes: `StepSites.ofProfileUpper` of its profile, where
`joinSplit5Sites` is `StepSites.ofProfile`. -/
def joinSplit5UpperSites : StepSites :=
  StepSites.ofProfileUpper (Profile.joinSplit5 0)

/-- **The sizes of the sites `joinSplit5UpperSites`**: every site is good, the blocks of streams
are the samples of the step list at `upperCnt`, which are `747` (`joinSplit5_upper_nRounds`),
and the searches are those of `joinSplit5Sites_sized`: `394` of the compact proof with the bits
`joinSplit5CompactBits` and `44` of the circuit transcript. By `StepSites.ofProfileUpper_sized`:
the table changes the samples of a round of the gate and no search. -/
theorem joinSplit5UpperSites_sized (slackBits : ℕ) :
    joinSplit5UpperSites.Sized (nRounds (kind (Profile.joinSplit5 slackBits)) upperCnt
      (schedule (Profile.joinSplit5 slackBits))) joinSplit5CompactBits 44 := by
  have h := StepSites.ofProfileUpper_sized (joinSplit5Sites_sized 0)
  rw [joinSplit5_upper_nRounds] at h
  rw [joinSplit5_upper_nRounds]
  exact h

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
  (f₁ f₂ f₃ : Framer)

variable [chk : PublicCheck joinSplit5S] in
/-- **Zero knowledge of the designed prover at the profile of IronwoodJoinSplit with five
inputs, with the message absorbed before the search and the round challenge of the Pallas gate
read from 16 bytes: the real and the simulated game are within `1 / 2 ^ 149`**, for at most `2 ^
10` attempts and `2 ^ 64` queries to each oracle before and after the proof. The games are
`keyFirstUpperPallasRealGameChk` and `keyFirstUpperPallasSimGameChk` at the numerals of
`joinSplit5ProfileRealGame`: the geometry `Geometry.joinSplit5`, the placement `joinSplit5S`,
trees of `2 ^ 19` and `2 ^ 18` columns, the caps `64`, the pad addresses `joinSplit5Addresses`,
`68389` witness words of `2 ^ 7` bits and `79` data columns; with the sites
`joinSplit5UpperSites` in place of `joinSplit5Sites`. Their first tree has no salts.

It is the statement of `joinSplit5_profile_rom_finite_security` with the decoder `upperDecoder`
for `rustDecoder`, the layout `keyFirstChains` for `keyWorkChains`, the sites
`joinSplit5UpperSites` for `joinSplit5Sites` and the rounds `firstAt` for the gates. **The
number is the same.** The step list has `747` samples where that statement has `764`, so `hn`
asks `R₀.nh + 747 ≤ 2 ^ 16`, and `hframe` is replaced by `hf₁`, `hf₂`, `hf₃`: the framers are
short. The check is that of a `PublicCheck`, where that statement has the pruned check, the
instance `PublicCheck.pruned joinSplit5S`.

The facts on the compiled circuit are assumed and proved for no circuit of Hinoki: `hshape`,
`hread`, `hcirc`, `hrel` and the limbs `hslot`, `hpos`, `hwidth`, `hlen`, `hlimb`. The other
hypotheses are those of `joinSplit5_profile_rom_finite_security`.

A reader may conclude only success-only zero knowledge of the designed prover, in this form with
the check of a `PublicCheck`, at the cap of `2 ^ 16` of the model on a search of the compact
proof.

Not claimed. That the prover of the Rust is this prover: the other listed differences of the
transcript stay (the digest handed to the ring switch, the context sample, prime sampling, Fp64
sampling, the framing of the first opening, the absorbs that are not messages, the caps of the
searches), and the framers and the headers are parameters (module docstring of
`KeyRomFirstUpper.lean`). No pruned wrapper, no instance theorem that the hypotheses are jointly
satisfiable, and no uncapped form are stated. Nothing on completeness: the retry policy at this
key is bounded for the gates only; so no release and no composed statement in this order.
Nothing on soundness. -/
theorem joinSplit5_firstUpper_profile_rom_chk_finite_security
    {Satisfies : Stmt → Wit → Prop} (hf₁ : f₁.Short) (hf₂ : f₂.Short) (hf₃ : f₃.Short)
    (D : DualBasis 128 coord basis dual rho)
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
    (hn : R₀.nh + 747 ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    EventClose
      (keyFirstUpperPallasRealGameChk (Fp := PallasBaseField) (p := Profile.joinSplit5 slackBits) R₀
        fq2 64 19 18 64 64 joinSplit5_queries₀_le joinSplit5_queries₁_le Why joinSplit5Addresses
        68389 7 coord basis dual rho g 79 data pallasCanon 20 13 slots limbs gate circuit gateWeight
        bindWeight (joinSplit5Layout (Profile.joinSplit5 slackBits) 68389
        (joinSplit5_dataBlocks slackBits)) joinSplit5Piv paths₁ paths₂ ser serO joinSplit5UpperSites
        128 recovery17Bits stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ Satisfies x w c pre post)
      (keyFirstUpperPallasSimGameChk (Fp := PallasBaseField) (p := Profile.joinSplit5 slackBits) R₀
        fq2 64 19 18 64 64 joinSplit5_queries₀_le joinSplit5_queries₁_le Why joinSplit5Addresses
        68389 7 coord basis dual rho g 79 data pallasCanon 20 13 slots limbs gate circuit gateWeight
        bindWeight (joinSplit5Layout (Profile.joinSplit5 slackBits) 68389
        (joinSplit5_dataBlocks slackBits)) joinSplit5Piv paths₁ paths₂ ser serO joinSplit5UpperSites
        128 recovery17Bits stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ x c pre post)
      (1 / 2 ^ 149) := by
  have hread' : ∀ cx, (circuit cx).Below joinSplit5Addresses.firstBit := by
    rw [joinSplit5Addresses_starts.1]
    exact hread
  have hn' : R₀.nh + nRounds (kind (Profile.joinSplit5 slackBits)) upperCnt
      (schedule (Profile.joinSplit5 slackBits)) ≤ 2 ^ 16 := by
    rw [joinSplit5_upper_nRounds]
    exact hn
  exact key_firstUpper_pallas_rom_numeric_successOnly_chk_finite_security (Fp := PallasBaseField) (p
    := Profile.joinSplit5 slackBits) R₀ fq2 64 19 18 64 64 joinSplit5_queries₀_le
    joinSplit5_queries₁_le Why joinSplit5Addresses 68389 7 coord basis dual rho g 79 data
    pallasCanon 20 13 slots limbs gate circuit gateWeight bindWeight (joinSplit5Layout
    (Profile.joinSplit5 slackBits) 68389 (joinSplit5_dataBlocks slackBits)) joinSplit5Piv paths₁
    paths₂ ser serO joinSplit5UpperSites 128 recovery17Bits stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃
    joinSplit5_openingNumbers hf₁ hf₂ hf₃ (joinSplit5_keyNumbers slackBits) D
    (show 2 ^ 7 ≤ 128 by norm_num) (show 7 ≤ 24 by norm_num) joinSplit5_end_le (by decide +kernel)
    hslot hpos hwidth hlen hlimb hshape hread' hcirc hrel hall₀ hser hserO
    (joinSplit5UpperSites_sized slackBits) (le_of_eq joinSplit5CompactBits_length) (le_refl 44) hn'
    hstmt hhead hhdr hhdrO₁ hhdrO₂ hw hc hpre hpost hQ₁ hQ₃

end JoinSplit5

/-! ## The profile of the key switch validity -/

/-- The sites of the step list of the key switch validity with the round challenge of the Pallas
gate read from 16 bytes: `StepSites.ofProfileUpper` of its profile, where
`keySwitchValiditySites` is `StepSites.ofProfile`. -/
def keySwitchValidityUpperSites : StepSites :=
  StepSites.ofProfileUpper (Profile.keySwitchValidity 0)

/-- **The sizes of the sites `keySwitchValidityUpperSites`**: every site is good, the blocks of
streams are the samples of the step list at `upperCnt`, which are `751`
(`keySwitchValidity_upper_nRounds`), and the searches are those of
`keySwitchValiditySites_sized`: `395` of the compact proof with the bits
`keySwitchValidityCompactBits` and `44` of the circuit transcript. By
`StepSites.ofProfileUpper_sized`: the table changes the samples of a round of the gate and no
search. -/
theorem keySwitchValidityUpperSites_sized (slackBits : ℕ) :
    keySwitchValidityUpperSites.Sized (nRounds (kind (Profile.keySwitchValidity slackBits)) upperCnt
      (schedule (Profile.keySwitchValidity slackBits))) keySwitchValidityCompactBits 44 := by
  have h := StepSites.ofProfileUpper_sized (keySwitchValiditySites_sized 0)
  rw [keySwitchValidity_upper_nRounds] at h
  rw [keySwitchValidity_upper_nRounds]
  exact h

section KeySwitchValidity

variable {Stmt Wit HC Hd : Type} {header : Stmt → HC → Hd} (slackBits : ℕ)
  (R₀ : HeaderReading Stmt HC Hd header Geometry.keySwitchValidity) (fq2 : Block → Fp64.Fq2) (Why :
      Type)
  (coord : F128 → Fin 128 → F128) (basis dual : Fin 128 → F128) (rho : F128) (g : F128ˣ)
  (data : Stmt → Wit → ℕ → Bool) (slots : ℕ)
  (limbs : Ctx Stmt (Hd × (Fin Geometry.keySwitchValidity.pins → F128))
    (Fin Geometry.keySwitchValidity.pins → F128) → List Limb)
  (gate : Ctx Stmt (Hd × (Fin Geometry.keySwitchValidity.pins → F128))
    (Fin Geometry.keySwitchValidity.pins → F128) →
    (Fin 17 → PallasBaseField) → Gate PallasBaseField)
  (circuit : Ctx Stmt (Hd × (Fin Geometry.keySwitchValidity.pins → F128))
    (Fin Geometry.keySwitchValidity.pins → F128) → Circuit F128)
  (gateWeight : Ctx Stmt (Hd × (Fin Geometry.keySwitchValidity.pins → F128))
    (Fin Geometry.keySwitchValidity.pins → F128) →
    List F128 → ℕ → F128)
  (bindWeight : Ctx Stmt (Hd × (Fin Geometry.keySwitchValidity.pins → F128))
    (Fin Geometry.keySwitchValidity.pins → F128) →
    List (Event (Profile.keySwitchValidity slackBits) PallasBaseField Fp64.Fq2) → ℕ → F128)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 19 + 2 ^ 17)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.keySwitchValidity.pins → F128)
    (Chunk (sorts PallasBaseField Fp64.Fq2)) F128 → List UInt8)
  {Aux γ : Type} (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (f₁ f₂ f₃ : Framer)

variable [chk : PublicCheck keySwitchValidityS] in
/-- **Zero knowledge of the designed prover at the profile of the key switch validity, with the
message absorbed before the search and the round challenge of the Pallas gate read from 16
bytes: the real and the simulated game are within `1 / 2 ^ 149`**, for at most `2 ^ 10` attempts
and `2 ^ 64` queries to each oracle before and after the proof. The games are
`keyFirstUpperPallasRealGameChk` and `keyFirstUpperPallasSimGameChk` at the numerals of
`keySwitchValidityProfileRealGame`: the geometry `Geometry.keySwitchValidity`, the placement
`keySwitchValidityS`, trees of `2 ^ 19` and `2 ^ 17` columns, the caps `64`, the pad addresses
`keySwitchValidityAddresses`, `114432` witness words of `2 ^ 7` bits and `126` data columns;
with the sites `keySwitchValidityUpperSites` in place of `keySwitchValiditySites`. Their first
tree has no salts.

It is the statement of `keySwitchValidity_profile_rom_finite_security` with the decoder
`upperDecoder` for `rustDecoder`, the layout `keyFirstChains` for `keyWorkChains`, the sites
`keySwitchValidityUpperSites` for `keySwitchValiditySites` and the rounds `firstAt` for the
gates. **The number is the same.** The step list has `751` samples where that statement has
`768`, so `hn` asks `R₀.nh + 751 ≤ 2 ^ 16`, and `hframe` is replaced by `hf₁`, `hf₂`, `hf₃`: the
framers are short. The check is that of a `PublicCheck`, where that statement has the pruned
check, the instance `PublicCheck.pruned keySwitchValidityS`.

The facts on the compiled circuit are assumed and proved for no circuit of Hinoki: `hshape`,
`hread`, `hcirc`, `hrel` and the limbs `hslot`, `hpos`, `hwidth`, `hlen`, `hlimb`. The other
hypotheses are those of `keySwitchValidity_profile_rom_finite_security`.

A reader may conclude only success-only zero knowledge of the designed prover, in this form with
the check of a `PublicCheck`, at the cap of `2 ^ 16` of the model on a search of the compact
proof.

Not claimed. That the prover of the Rust is this prover: the other listed differences of the
transcript stay (the digest handed to the ring switch, the context sample, prime sampling, Fp64
sampling, the framing of the first opening, the absorbs that are not messages, the caps of the
searches), and the framers and the headers are parameters (module docstring of
`KeyRomFirstUpper.lean`). No pruned wrapper, no instance theorem that the hypotheses are jointly
satisfiable, and no uncapped form are stated. Nothing on completeness: the retry policy at this
key is bounded for the gates only; so no release and no composed statement in this order.
Nothing on soundness. -/
theorem keySwitchValidity_firstUpper_profile_rom_chk_finite_security
    {Satisfies : Stmt → Wit → Prop} (hf₁ : f₁.Short) (hf₂ : f₂.Short) (hf₃ : f₃.Short)
    (D : DualBasis 128 coord basis dual rho)
    (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + 13 ≤ 25)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ 20)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ 20 - 1) ^ 2 < 2 ^ 60)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ 126 * 2 ^ 16)
    (hshape : ∀ cx, (circuit cx).WellFormed 23)
    (hread : ∀ cx, (circuit cx).Below 14567680)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.keySwitchValidity.pins → F128))
        (Fin Geometry.keySwitchValidity.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ 24) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.keySwitchValidity.pins → F128))
        (Fin Geometry.keySwitchValidity.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin 17 → PallasBaseField,
        gateSum [2, 3, 4, 5, 3] 17
            ((gate cx e).table slots fun s =>
              (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    (hn : R₀.nh + 751 ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    EventClose
      (keyFirstUpperPallasRealGameChk (Fp := PallasBaseField) (p := Profile.keySwitchValidity
        slackBits) R₀ fq2 64 19 17 64 64 keySwitchValidity_queries₀_le keySwitchValidity_queries₁_le
        Why keySwitchValidityAddresses 114432 7 coord basis dual rho g 126 data pallasCanon 20 13
        slots limbs gate circuit gateWeight bindWeight (keySwitchValidityLayout
        (Profile.keySwitchValidity slackBits) 114432 (keySwitchValidity_dataBlocks slackBits))
        keySwitchValidityPiv paths₁ paths₂ ser serO keySwitchValidityUpperSites 128
        keySwitchValidityBits stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ Satisfies x w c pre post)
      (keyFirstUpperPallasSimGameChk (Fp := PallasBaseField) (p := Profile.keySwitchValidity
        slackBits) R₀ fq2 64 19 17 64 64 keySwitchValidity_queries₀_le keySwitchValidity_queries₁_le
        Why keySwitchValidityAddresses 114432 7 coord basis dual rho g 126 data pallasCanon 20 13
        slots limbs gate circuit gateWeight bindWeight (keySwitchValidityLayout
        (Profile.keySwitchValidity slackBits) 114432 (keySwitchValidity_dataBlocks slackBits))
        keySwitchValidityPiv paths₁ paths₂ ser serO keySwitchValidityUpperSites 128
        keySwitchValidityBits stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ x c pre post)
      (1 / 2 ^ 149) := by
  have hread' : ∀ cx, (circuit cx).Below keySwitchValidityAddresses.firstBit := by
    rw [keySwitchValidityAddresses_starts.1]
    exact hread
  have hn' : R₀.nh + nRounds (kind (Profile.keySwitchValidity slackBits)) upperCnt
      (schedule (Profile.keySwitchValidity slackBits)) ≤ 2 ^ 16 := by
    rw [keySwitchValidity_upper_nRounds]
    exact hn
  exact key_firstUpper_pallas_rom_numeric_successOnly_chk_finite_security (Fp := PallasBaseField) (p
    := Profile.keySwitchValidity slackBits) R₀ fq2 64 19 17 64 64 keySwitchValidity_queries₀_le
    keySwitchValidity_queries₁_le Why keySwitchValidityAddresses 114432 7 coord basis dual rho g 126
    data pallasCanon 20 13 slots limbs gate circuit gateWeight bindWeight (keySwitchValidityLayout
    (Profile.keySwitchValidity slackBits) 114432 (keySwitchValidity_dataBlocks slackBits))
    keySwitchValidityPiv paths₁ paths₂ ser serO keySwitchValidityUpperSites 128
    keySwitchValidityBits stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ keySwitchValidity_openingNumbers hf₁
    hf₂ hf₃ (keySwitchValidity_keyNumbers slackBits) D (show 2 ^ 7 ≤ 128 by norm_num)
    (show 7 ≤ 24 by norm_num) keySwitchValidity_end_le (by decide +kernel) hslot hpos hwidth hlen
    hlimb hshape hread' hcirc hrel hall₀ hser hserO (keySwitchValidityUpperSites_sized slackBits)
    (le_of_eq keySwitchValidityCompactBits_length) (le_refl 44) hn' hstmt hhead hhdr hhdrO₁ hhdrO₂
    hw hc hpre hpost hQ₁ hQ₃

end KeySwitchValidity

/-! ## The profile of the Orchard key switch -/

/-- The sites of the step list of the Orchard key switch with the round challenge of the Pallas
gate read from 16 bytes: `StepSites.ofProfileUpper` of its profile, where
`keySwitchOrchardSites` is `StepSites.ofProfile`. -/
def keySwitchOrchardUpperSites : StepSites :=
  StepSites.ofProfileUpper (Profile.keySwitchOrchard 0)

/-- **The sizes of the sites `keySwitchOrchardUpperSites`**: every site is good, the blocks of
streams are the samples of the step list at `upperCnt`, which are `751`
(`keySwitchOrchard_upper_nRounds`), and the searches are those of `keySwitchOrchardSites_sized`:
`395` of the compact proof with the bits `keySwitchOrchardCompactBits` and `44` of the circuit
transcript. By `StepSites.ofProfileUpper_sized`: the table changes the samples of a round of the
gate and no search. -/
theorem keySwitchOrchardUpperSites_sized (slackBits : ℕ) :
    keySwitchOrchardUpperSites.Sized (nRounds (kind (Profile.keySwitchOrchard slackBits)) upperCnt
      (schedule (Profile.keySwitchOrchard slackBits))) keySwitchOrchardCompactBits 44 := by
  have h := StepSites.ofProfileUpper_sized (keySwitchOrchardSites_sized 0)
  rw [keySwitchOrchard_upper_nRounds] at h
  rw [keySwitchOrchard_upper_nRounds]
  exact h

section KeySwitchOrchard

variable {Stmt Wit HC Hd : Type} {header : Stmt → HC → Hd} (slackBits : ℕ)
  (R₀ : HeaderReading Stmt HC Hd header Geometry.keySwitchOrchard) (fq2 : Block → Fp64.Fq2) (Why :
      Type)
  (coord : F128 → Fin 128 → F128) (basis dual : Fin 128 → F128) (rho : F128) (g : F128ˣ)
  (data : Stmt → Wit → ℕ → Bool) (slots : ℕ)
  (limbs : Ctx Stmt (Hd × (Fin Geometry.keySwitchOrchard.pins → F128))
    (Fin Geometry.keySwitchOrchard.pins → F128) → List Limb)
  (gate : Ctx Stmt (Hd × (Fin Geometry.keySwitchOrchard.pins → F128))
    (Fin Geometry.keySwitchOrchard.pins → F128) →
    (Fin 17 → PallasBaseField) → Gate PallasBaseField)
  (circuit : Ctx Stmt (Hd × (Fin Geometry.keySwitchOrchard.pins → F128))
    (Fin Geometry.keySwitchOrchard.pins → F128) → Circuit F128)
  (gateWeight : Ctx Stmt (Hd × (Fin Geometry.keySwitchOrchard.pins → F128))
    (Fin Geometry.keySwitchOrchard.pins → F128) →
    List F128 → ℕ → F128)
  (bindWeight : Ctx Stmt (Hd × (Fin Geometry.keySwitchOrchard.pins → F128))
    (Fin Geometry.keySwitchOrchard.pins → F128) →
    List (Event (Profile.keySwitchOrchard slackBits) PallasBaseField Fp64.Fq2) → ℕ → F128)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 19 + 2 ^ 18)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.keySwitchOrchard.pins → F128)
    (Chunk (sorts PallasBaseField Fp64.Fq2)) F128 → List UInt8)
  {Aux γ : Type} (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (f₁ f₂ f₃ : Framer)

variable [chk : PublicCheck keySwitchOrchardS] in
/-- **Zero knowledge of the designed prover at the profile of the Orchard key switch, with the
message absorbed before the search and the round challenge of the Pallas gate read from 16
bytes: the real and the simulated game are within `1 / 2 ^ 149`**, for at most `2 ^ 10` attempts
and `2 ^ 64` queries to each oracle before and after the proof. The games are
`keyFirstUpperPallasRealGameChk` and `keyFirstUpperPallasSimGameChk` at the numerals of
`keySwitchOrchardProfileRealGame`: the geometry `Geometry.keySwitchOrchard`, the placement
`keySwitchOrchardS`, trees of `2 ^ 19` and `2 ^ 18` columns, the caps `64`, the pad addresses
`keySwitchOrchardAddresses`, `124256` witness words of `2 ^ 7` bits and `138` data columns; with
the sites `keySwitchOrchardUpperSites` in place of `keySwitchOrchardSites`. Their first tree has
no salts.

It is the statement of `keySwitchOrchard_profile_rom_finite_security` with the decoder
`upperDecoder` for `rustDecoder`, the layout `keyFirstChains` for `keyWorkChains`, the sites
`keySwitchOrchardUpperSites` for `keySwitchOrchardSites` and the rounds `firstAt` for the gates.
**The number is the same.** The step list has `751` samples where that statement has `768`, so
`hn` asks `R₀.nh + 751 ≤ 2 ^ 16`, and `hframe` is replaced by `hf₁`, `hf₂`, `hf₃`: the framers
are short. The check is that of a `PublicCheck`, where that statement has the pruned check, the
instance `PublicCheck.pruned keySwitchOrchardS`.

The facts on the compiled circuit are assumed and proved for no circuit of Hinoki: `hshape`,
`hread`, `hcirc`, `hrel` and the limbs `hslot`, `hpos`, `hwidth`, `hlen`, `hlimb`. The other
hypotheses are those of `keySwitchOrchard_profile_rom_finite_security`.

A reader may conclude only success-only zero knowledge of the designed prover, in this form with
the check of a `PublicCheck`, at the cap of `2 ^ 16` of the model on a search of the compact
proof.

Not claimed. That the prover of the Rust is this prover: the other listed differences of the
transcript stay (the digest handed to the ring switch, the context sample, prime sampling, Fp64
sampling, the framing of the first opening, the absorbs that are not messages, the caps of the
searches), and the framers and the headers are parameters (module docstring of
`KeyRomFirstUpper.lean`). No pruned wrapper, no instance theorem that the hypotheses are jointly
satisfiable, and no uncapped form are stated. Nothing on completeness: the retry policy at this
key is bounded for the gates only; so no release and no composed statement in this order.
Nothing on soundness. -/
theorem keySwitchOrchard_firstUpper_profile_rom_chk_finite_security
    {Satisfies : Stmt → Wit → Prop} (hf₁ : f₁.Short) (hf₂ : f₂.Short) (hf₃ : f₃.Short)
    (D : DualBasis 128 coord basis dual rho)
    (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + 13 ≤ 25)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ 20)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ 20 - 1) ^ 2 < 2 ^ 60)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ 138 * 2 ^ 16)
    (hshape : ∀ cx, (circuit cx).WellFormed 23)
    (hread : ∀ cx, (circuit cx).Below 15822080)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.keySwitchOrchard.pins → F128))
        (Fin Geometry.keySwitchOrchard.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ 24) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.keySwitchOrchard.pins → F128))
        (Fin Geometry.keySwitchOrchard.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin 17 → PallasBaseField,
        gateSum [2, 3, 4, 5, 3] 17
            ((gate cx e).table slots fun s =>
              (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    (hn : R₀.nh + 751 ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    EventClose
      (keyFirstUpperPallasRealGameChk (Fp := PallasBaseField) (p := Profile.keySwitchOrchard
        slackBits) R₀ fq2 64 19 18 64 64 keySwitchOrchard_queries₀_le keySwitchOrchard_queries₁_le
        Why keySwitchOrchardAddresses 124256 7 coord basis dual rho g 138 data pallasCanon 20 13
        slots limbs gate circuit gateWeight bindWeight (keySwitchOrchardLayout
        (Profile.keySwitchOrchard slackBits) 124256 (keySwitchOrchard_dataBlocks slackBits))
        keySwitchOrchardPiv paths₁ paths₂ ser serO keySwitchOrchardUpperSites 128
        keySwitchOrchardBits stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ Satisfies x w c pre post)
      (keyFirstUpperPallasSimGameChk (Fp := PallasBaseField) (p := Profile.keySwitchOrchard
        slackBits) R₀ fq2 64 19 18 64 64 keySwitchOrchard_queries₀_le keySwitchOrchard_queries₁_le
        Why keySwitchOrchardAddresses 124256 7 coord basis dual rho g 138 data pallasCanon 20 13
        slots limbs gate circuit gateWeight bindWeight (keySwitchOrchardLayout
        (Profile.keySwitchOrchard slackBits) 124256 (keySwitchOrchard_dataBlocks slackBits))
        keySwitchOrchardPiv paths₁ paths₂ ser serO keySwitchOrchardUpperSites 128
        keySwitchOrchardBits stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ x c pre post)
      (1 / 2 ^ 149) := by
  have hread' : ∀ cx, (circuit cx).Below keySwitchOrchardAddresses.firstBit := by
    rw [keySwitchOrchardAddresses_starts.1]
    exact hread
  have hn' : R₀.nh + nRounds (kind (Profile.keySwitchOrchard slackBits)) upperCnt
      (schedule (Profile.keySwitchOrchard slackBits)) ≤ 2 ^ 16 := by
    rw [keySwitchOrchard_upper_nRounds]
    exact hn
  exact key_firstUpper_pallas_rom_numeric_successOnly_chk_finite_security (Fp := PallasBaseField) (p
    := Profile.keySwitchOrchard slackBits) R₀ fq2 64 19 18 64 64 keySwitchOrchard_queries₀_le
    keySwitchOrchard_queries₁_le Why keySwitchOrchardAddresses 124256 7 coord basis dual rho g 138
    data pallasCanon 20 13 slots limbs gate circuit gateWeight bindWeight (keySwitchOrchardLayout
    (Profile.keySwitchOrchard slackBits) 124256 (keySwitchOrchard_dataBlocks slackBits))
    keySwitchOrchardPiv paths₁ paths₂ ser serO keySwitchOrchardUpperSites 128 keySwitchOrchardBits
    stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ keySwitchOrchard_openingNumbers hf₁ hf₂ hf₃
    (keySwitchOrchard_keyNumbers slackBits) D (show 2 ^ 7 ≤ 128 by norm_num)
    (show 7 ≤ 24 by norm_num) keySwitchOrchard_end_le (by decide +kernel) hslot hpos hwidth hlen
    hlimb hshape hread' hcirc hrel hall₀ hser hserO (keySwitchOrchardUpperSites_sized slackBits)
    (le_of_eq keySwitchOrchardCompactBits_length) (le_refl 44) hn' hstmt hhead hhdr hhdrO₁ hhdrO₂ hw
    hc hpre hpost hQ₁ hQ₃

end KeySwitchOrchard

end Recovery

end PQZcash.Hinoki.ZK
