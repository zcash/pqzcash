module
public import PQZcash.Hinoki.TraceRefinement.Internal.ComposedSatisfies
public import PQZcash.Hinoki.ZK.ReleaseFirstUpper

@[expose] public section

/-!
# One publication at key switch authorization in the order of the Rust, from the specification

`ComposedSatisfies.lean` states one publication by a byte prover at key switch authorization
with the circuit side taken from the specification: `Spec.checkRelation` returned a relation
record `R`, `R.plain`, and `Spec.Satisfies` for the pair (`ksSatisfies`). Its games are those of
the pinned endpoints: the decoder `rustDecoder`, the layout `keyWorkChains`, the message sent at
the `coin` step.

This file states the same for the games of `KeyRomFirstUpper.lean`: the message absorbed before
the search and the round challenge of the Pallas gate read from 16 bytes, as the Rust has them.
The circuit side is taken in the same way, word for word.

## Results

* `keySwitchKey_firstUpper_profile_rom_chk_finite_security_of_satisfies`: the zero-knowledge
  term alone. The real game and the simulated game of the designed prover are within
  `1 / 2 ^ 152`, for at most `2 ^ 10` attempts and every `PublicCheck`.
* `keySwitchKeyFirstUpperAttempt`, with `keySwitchKeyFirstUpperAttempt_game` and
  `keySwitchKeyFirstUpperAttempt_agrees`: the `SeededAttempt` of these games, over which
  `Matches` is stated, and the `Agrees` premise that `Matches` gives.
* `keySwitchKey_firstUpper_publication_finite_security`, `…_of_facts`, `…_of_relation` and
  `…_of_satisfies`: one publication by a byte prover that matches the attempt of the pruned
  check is within `2601 / 10 ^ 4 + 1 / 2 ^ 152 + 1 / 2 ^ 152` of the simulator. The four are the
  general form, the form at the fixed choices of `ReleaseInstances.lean`, the form for a
  relation that the checker read, and the form from the satisfaction predicate of the
  specification.
* `keySwitchKey_firstUpper_publication_exact_lanePads_finite_security_of_facts`, `…_of_relation`
  and `…_of_satisfies`: the same against the exact check, within
  `2 / 10 ^ 30 + 1 / 2 ^ 152 + 1 / 2 ^ 152`.

## The three ingredients

A publication statement is built from three ingredients (`Release.lean`, `Composed.lean`). For
these games:

1. **Zero knowledge of the model games**:
   `keySwitchKey_firstUpper_profile_rom_chk_finite_security` (`ZK/KeyRomFirstUpper.lean`), for
   every `PublicCheck`, used at one attempt.
2. **The bound on an attempt that publishes nothing**:
   `Recovery.keySwitchKey_firstUpper_profile_exhaustion_prob_le`
   (`ZK/KeyRomFirstUpperComplete.lean`) for the pruned check, with the term `2601 / 10 ^ 4`, and
   `Recovery.keySwitchKey_firstUpper_profile_exhaustion_chk_prob_le`
   (`ZK/Check/KeyRomFirstUpperComplete.lean`) from a bound on the test of a `PublicCheck`, which
   is proved for the exact check with no charge for the positions. The two are combined with the
   first in `ZK/ReleaseFirstUpper.lean`. **The statements at the pruned check are at that check
   because this bound is**; the zero-knowledge statement holds for every check.
3. **A byte prover that agrees with the model attempt**: `keySwitchKeyFirstUpperAttempt` and
   `Matches` for it, a hypothesis.

## Hypotheses that remain

`hR`, `hplain` and `hw` as in `ComposedSatisfies.lean`: `hR` is proved for the sections of no
key. The framers `f₁`, `f₂`, `f₃` are parameters and are short (`hf₁`, `hf₂`, `hf₃`); that some
framers give the strings of the Rust is not shown. The observer's query budgets. In the
publication statements, `Matches` for the byte prover: it is proved for no byte prover and its
satisfiability is not shown.

## What a reader may conclude

That a byte prover which publishes the proof of the designed prover of these games, on every
table on which that prover publishes, is within the stated bound of a simulator that reads the
statement alone, for a relation record that the checker of the specification accepts. Nothing
else. The model transcript of these statements is the shape `first-upper` that the layout
measurement compares with captures (`ZK/notes/layout-replay.md`), and **`Matches` is still false
for a byte prover that follows the Rust**: of the listed differences from the transcript of the
Rust, the order of message and search and the challenge of 16 bytes are removed, and the others
stay (prime sampling, the context sample, the framing of the first opening, the digest of the
reduction transcript handed to the ring switch, Fp64 sampling, the absorbs that are not
messages; the caps of the searches are of the model alone; `ZK/notes/message-before-search.md`).
The docstring of `keySwitchKey_firstUpper_publication_finite_security_of_satisfies` says what
the measurement supports and what it does not. No pruned wrapper of the zero-knowledge term, no
instance theorem that the hypotheses are jointly satisfiable and no uncapped form are stated.
The other publication forms of the pinned chain are not restated in this order either: the forms
for any `PublicCheck`, from a bound on its test, at the exact check with `2601 / 10 ^ 4` and
with the coverage hypothesis (`…_chk_…`, `…_rare_chk_…`, `…_exact_…`, `…_exact_coverage_…` of
`ComposedCheck.lean`), the form at the test of level 0 (`…_level₀_…` of `ComposedFree.lean`),
and the release at the basis of the Rust (`ReleaseRustBasis.lean`).

## Only key switch authorization

At IronwoodJoinSplit with two inputs the circuit side is taken from the specification too, for
the games of the pinned endpoints (`ComposedSatisfiesJs2.lean`, with the gate `gateExtra`). The
statement of that profile in the order of the Rust
(`joinSplit2_firstUpper_profile_rom_chk_finite_security`, `KeyRomFirstUpperProfiles.lean`) is
not stated with that circuit side, and that profile has no bound on an attempt that publishes
nothing, no release statement and no publication statement in this order. Neither have the other
five profiles.

This file is maintained by hand.

## For any entries of the first opening

A declaration of this file with `Enc` in its name is the declaration of the name without it for any
entries `enc` that the first opening adds to the transcript, a function of the opening without its
salts (`WorkChainLayout.plainRulesEnc`). The declaration without `Enc` is the case
`plainOpeningEntries`, one string for each field element and each sibling; a theorem without `Enc`
is proved from the general one, and its statement is as it was. Before upstream #1511 the Rust
absorbed the opened rows as one string and the siblings as one, which is `rustOpeningEntries`; at
`2e9acf38a` it absorbs the rows alone, which is `rustRowsOpeningEntries`. The general forms claim
what the others claim and no more: nothing says which entries the prover of the Rust absorbs, no
lemma relates two choices of entries, and at `rustOpeningEntries` the other listed differences from
the transcript of the Rust stay. Only the statements of the key switch authorization in the order of
the Rust, and the generic statements under them, have this form.
-/

namespace PQZcash.Hinoki.TraceRefinement.Internal.Fixed
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp PQZcash.Hinoki.ZK
open PQZcash.Hinoki.ZK.Release
open PQZcash.Hinoki.ZK.Recovery PQZcash.Fields PQZcash.Hinoki.ZK.Schedule
  PQZcash.Hinoki.ZK.LayoutS PQZcash.Hinoki.ZK.Disclosures PQZcash.Hinoki.ZK.Interactive
  PQZcash.Hinoki.ZK.CompactS PQZcash.Hinoki.ZK.Checks PQZcash.Hinoki.ZK.RustDecoder
  PQZcash.Hinoki.ZK.Recovery.FinalInstance CompElliptic.Fields.Pasta
  PQZcash.Hinoki.ZK.GoodProb PQZcash.Hinoki.ZK.NovelCoins PQZcash.Hinoki.ZK.RelationModel
open scoped ENNReal

section FirstUpper

variable (enc : PlainOpening → List Transcript.Entry)
  (henc : ∀ o, Short (enc o))

variable {Stmt Wit : Type} (slackBits : ℕ) (fq2 : Block → Fp64.Fq2) (g : F128ˣ)

variable [chk : PublicCheck keySwitchS] in
include henc in
/-- **Zero knowledge at key switch authorization in the order of the Rust, from the
satisfaction predicate of the specification: the real and the simulated game are within
`1 / 2 ^ 152`**, for at most `2 ^ 10` attempts and `2 ^ 64` queries to each oracle before and
after the proof. The games are `keySwitchKeyFirstUpperEncProfileRealGameChk` and
`keySwitchKeyFirstUpperEncProfileSimGameChk`: the message absorbed before the search, the round
challenge of the Pallas gate read from 16 bytes.

The circuit side is that of `keySwitchKey_publication_finite_security_of_satisfies`:
`Spec.Satisfies .ks s e` on the bytes of the pair for `Satisfies`, the bits of the packed grid
for `data`, the public cells of the instance for `pub`, and the slots, limbs, gate and binary
circuit of the record `R`. `Holds` is derived by `RelationModel.holds_of_satisfies`. The
header is `unitReading`, so the step list has its `603` samples and no header sample.

**This is the zero-knowledge term alone, not the publication statement.** It does not contain
the bound on an attempt that publishes nothing, and it has no byte prover: the observer is
given the proof of the model, not bytes. The publication statement for these games is
`keySwitchKey_firstUpperEnc_publication_finite_security_of_satisfies`, below.

The hypotheses are `hR`, `hplain`, `hw`, the short framers and the observer's query budgets.
`hR` is proved for the sections of no key; the sections are parameters, and nothing says they
are those of the pinned key. A reader may conclude only success-only zero knowledge of the
designed prover, in the form with a `PublicCheck`; the listed differences from the transcript
of the Rust other than the order of message and search and the short challenge stay (module
docstring). This is a statement about the model; it says nothing about the Rust prover.

This is the statement of `keySwitchKey_firstUpper_profile_rom_chk_finite_security_of_satisfies` for
any entries `enc` that the first opening adds to the transcript: a function of the opening without
its salts whose strings are short (`henc`).
`keySwitchKey_firstUpper_profile_rom_chk_finite_security_of_satisfies` is the case
`plainOpeningEntries`, one string for each field element and each sibling; `rustOpeningEntries` is
the framing of the Rust before #1511, the opened rows as one string and then the siblings as one;
`rustRowsOpeningEntries`, the rows alone, is that of the Rust at `2e9acf38a`. The statement says
nothing of which entries the prover of the Rust absorbs. -/
theorem keySwitchKey_firstUpperEnc_profile_rom_chk_finite_security_of_satisfies
    (inst : Stmt → ByteArray) (inputs grid values : Wit → ByteArray)
    (gateWeight : Ctx Stmt (Unit × (Fin Geometry.keySwitch.pins → F128))
      (Fin Geometry.keySwitch.pins → F128) →
      List F128 → ℕ → F128)
    (bindWeight : Ctx Stmt (Unit × (Fin Geometry.keySwitch.pins → F128))
      (Fin Geometry.keySwitch.pins → F128) →
      List (Event (Profile.keySwitchKey slackBits) PallasBaseField Fp64.Fq2) → ℕ → F128)
    (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 13 + 2 ^ 13)) → List Digest)
    (ser serO : RoundMsg (Fin Geometry.keySwitch.pins → F128)
      (Chunk (sorts PallasBaseField Fp64.Fq2)) F128 → List UInt8)
    (stmt head : List (List UInt8))
    (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
    (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
    (f₁ f₂ f₃ : Framer) (hf₁ : f₁.Short) (hf₂ : f₂.Short) (hf₃ : f₃.Short)
    {s : Spec.Sections} {e : Spec.Expansion} {R : Spec.Relation}
    (hR : Spec.checkRelation .ks s e = .ok R)
    (hplain : R.plain = true)
    {x : Stmt} {w : Wit} (hw : ksSatisfies s e inst inputs grid values x w)
    {c : ℕ} (hc : c ≤ 2 ^ 10)
    {Aux γ : Type} {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    EventClose
      (keySwitchKeyFirstUpperEncProfileRealGameChk enc slackBits (unitReading Stmt
          Geometry.keySwitch)
        fq2 Unit RustBasis.coord RustBasis.basis RustBasis.dual RustBasis.rho g (gridData grid)
        R.slots.size (fun _ => limbs R)
        (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R)
        gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt)
        (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃
        (ksSatisfies s e inst inputs grid values) x w c pre post)
      (keySwitchKeyFirstUpperEncProfileSimGameChk enc slackBits (unitReading Stmt
          Geometry.keySwitch)
        fq2 Unit RustBasis.coord RustBasis.basis RustBasis.dual RustBasis.rho g (gridData grid)
        R.slots.size (fun _ => limbs R)
        (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R)
        gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt)
        (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ x c pre post)
      (1 / 2 ^ 152) := by
  have hwf := (Spec.checkRelation_eq_ok.mp hR).2
  have facts := keySwitchKeyCircuitFacts_of_relation (Hd := Unit) hwf
    (keySwitchKeyRelationFacts_of_holds (Satisfies := ksSatisfies s e inst inputs grid values)
      (data := gridData grid) (ksPublic R inst) hplain hwf
      (fun _ _ h => holds_of_satisfies (Spec.checkRelation_eq_ok.mp hR).1 hplain h))
  exact keySwitchKey_firstUpperEnc_profile_rom_chk_finite_security enc henc slackBits
    (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis
    RustBasis.dual RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R)
    (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R)
    gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
    (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ hf₁ hf₂ hf₃ facts.D facts.hslot
    facts.hpos facts.hwidth facts.hlen facts.hlimb facts.hshape facts.hread facts.hcirc
    facts.hrel (unitReading_hall Stmt Geometry.keySwitch) (fun _ => cap_length_lt _)
    (fun _ => cap_length_lt _) (show 0 + 603 ≤ 2 ^ 16 by norm_num) (capAll_length_lt stmt)
    (capAll_length_lt head) (fun _ _ _ => capAll_length_lt _) (fun _ _ => capAll_length_lt _)
    (fun _ _ => capAll_length_lt _) hw hc hpre hpost hQ₁ hQ₃

variable [chk : PublicCheck keySwitchS] in
/-- **Zero knowledge at key switch authorization in the order of the Rust, from the
satisfaction predicate of the specification: the real and the simulated game are within
`1 / 2 ^ 152`**, for at most `2 ^ 10` attempts and `2 ^ 64` queries to each oracle before and
after the proof. The games are `keySwitchKeyFirstUpperProfileRealGameChk` and
`keySwitchKeyFirstUpperProfileSimGameChk`: the message absorbed before the search, the round
challenge of the Pallas gate read from 16 bytes.

The circuit side is that of `keySwitchKey_publication_finite_security_of_satisfies`:
`Spec.Satisfies .ks s e` on the bytes of the pair for `Satisfies`, the bits of the packed grid
for `data`, the public cells of the instance for `pub`, and the slots, limbs, gate and binary
circuit of the record `R`. `Holds` is derived by `RelationModel.holds_of_satisfies`. The
header is `unitReading`, so the step list has its `603` samples and no header sample.

**This is the zero-knowledge term alone, not the publication statement.** It does not contain
the bound on an attempt that publishes nothing, and it has no byte prover: the observer is
given the proof of the model, not bytes. The publication statement for these games is
`keySwitchKey_firstUpper_publication_finite_security_of_satisfies`, below.

The hypotheses are `hR`, `hplain`, `hw`, the short framers and the observer's query budgets.
`hR` is proved for the sections of no key; the sections are parameters, and nothing says they
are those of the pinned key. A reader may conclude only success-only zero knowledge of the
designed prover, in the form with a `PublicCheck`; the listed differences from the transcript
of the Rust other than the order of message and search and the short challenge stay (module
docstring). This is a statement about the model; it says nothing about the Rust prover. -/
theorem keySwitchKey_firstUpper_profile_rom_chk_finite_security_of_satisfies
    (inst : Stmt → ByteArray) (inputs grid values : Wit → ByteArray)
    (gateWeight : Ctx Stmt (Unit × (Fin Geometry.keySwitch.pins → F128))
      (Fin Geometry.keySwitch.pins → F128) →
      List F128 → ℕ → F128)
    (bindWeight : Ctx Stmt (Unit × (Fin Geometry.keySwitch.pins → F128))
      (Fin Geometry.keySwitch.pins → F128) →
      List (Event (Profile.keySwitchKey slackBits) PallasBaseField Fp64.Fq2) → ℕ → F128)
    (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 13 + 2 ^ 13)) → List Digest)
    (ser serO : RoundMsg (Fin Geometry.keySwitch.pins → F128)
      (Chunk (sorts PallasBaseField Fp64.Fq2)) F128 → List UInt8)
    (stmt head : List (List UInt8))
    (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
    (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
    (f₁ f₂ f₃ : Framer) (hf₁ : f₁.Short) (hf₂ : f₂.Short) (hf₃ : f₃.Short)
    {s : Spec.Sections} {e : Spec.Expansion} {R : Spec.Relation}
    (hR : Spec.checkRelation .ks s e = .ok R)
    (hplain : R.plain = true)
    {x : Stmt} {w : Wit} (hw : ksSatisfies s e inst inputs grid values x w)
    {c : ℕ} (hc : c ≤ 2 ^ 10)
    {Aux γ : Type} {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    EventClose
      (keySwitchKeyFirstUpperProfileRealGameChk slackBits (unitReading Stmt Geometry.keySwitch)
        fq2 Unit RustBasis.coord RustBasis.basis RustBasis.dual RustBasis.rho g (gridData grid)
        R.slots.size (fun _ => limbs R)
        (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R)
        gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt)
        (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃
        (ksSatisfies s e inst inputs grid values) x w c pre post)
      (keySwitchKeyFirstUpperProfileSimGameChk slackBits (unitReading Stmt Geometry.keySwitch)
        fq2 Unit RustBasis.coord RustBasis.basis RustBasis.dual RustBasis.rho g (gridData grid)
        R.slots.size (fun _ => limbs R)
        (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R)
        gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt)
        (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ x c pre post)
      (1 / 2 ^ 152) := by
  apply keySwitchKey_firstUpperEnc_profile_rom_chk_finite_security_of_satisfies
    plainOpeningEntries WorkChainLayout.short_plainOpeningEntries
  case hf₁ => exact hf₁
  case hf₂ => exact hf₂
  case hf₃ => exact hf₃
  case hR => exact hR
  case hplain => exact hplain
  case hw => exact hw
  case hc => exact hc
  case hpre => exact hpre
  case hpost => exact hpost
  case hQ₁ => exact hQ₁
  case hQ₃ => exact hQ₃

end FirstUpper

/-! ## The attempt of the games in the order of the Rust -/

section Attempt

variable (enc : PlainOpening → List Transcript.Entry)
  (henc : ∀ o, Short (enc o))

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
  (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (f₁ f₂ f₃ : Framer)

variable [chk : PublicCheck keySwitchS]

/-- The attempt of `keySwitchKeyFirstUpperEncProfileRealGameChk` for the check of a `PublicCheck`,
with the equation that identifies the game at one attempt with its checked game. As
`keySwitchKeyAttemptChkSpec`, for the game with the message absorbed before the search and the
round challenge of the Pallas gate read from 16 bytes: the fields are read off the unfolded
game definition by unification (`SeededAttempt.game_mk`).

Here the first opening adds the entries `enc` of the opening without its salts to the transcript,
whatever `enc` is; `keySwitchKeyFirstUpperAttemptSpec` is the case `plainOpeningEntries`: the two
unfold to the same term. The definition claims nothing. -/
noncomputable def keySwitchKeyFirstUpperEncAttemptSpec (Satisfies : Stmt → Wit → Prop) (x : Stmt)
    (w : Wit) :
    {A : SeededAttempt 13 13 paths₁ paths₂ // ∀ {Aux γ : Type} (pre : Blake2sComp Aux)
      (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ),
      keySwitchKeyFirstUpperEncProfileRealGameChk enc slackBits R₀ fq2 Why coord basis dual rho g
          data
        slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁
        hdrO₂ f₁ f₂ f₃ Satisfies x w 1 pre post = A.game pre post} := by
  unfold keySwitchKeyFirstUpperEncProfileRealGameChk keySwitchFirstUpperEncPallasRealGameChk
    keySwitchFirstUpperEncRealGameChk keyFirstUpperEncRealGameChk keyPlainEncRealGameAtChk
  exact ⟨⟨_, _, _, _, _, _⟩, fun pre post => SeededAttempt.game_mk _ _ _ _ pre post⟩

/-- The attempt of `keySwitchKeyFirstUpperProfileRealGameChk` for the check of a `PublicCheck`,
with the equation that identifies the game at one attempt with its checked game. As
`keySwitchKeyAttemptChkSpec`, for the game with the message absorbed before the search and the
round challenge of the Pallas gate read from 16 bytes: the fields are read off the unfolded
game definition by unification (`SeededAttempt.game_mk`). -/
noncomputable def keySwitchKeyFirstUpperAttemptSpec (Satisfies : Stmt → Wit → Prop) (x : Stmt)
    (w : Wit) :
    {A : SeededAttempt 13 13 paths₁ paths₂ // ∀ {Aux γ : Type} (pre : Blake2sComp Aux)
      (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ),
      keySwitchKeyFirstUpperProfileRealGameChk slackBits R₀ fq2 Why coord basis dual rho g data
        slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁
        hdrO₂ f₁ f₂ f₃ Satisfies x w 1 pre post = A.game pre post} := by
  unfold keySwitchKeyFirstUpperProfileRealGameChk keySwitchFirstUpperPallasRealGameChk
    keySwitchFirstUpperRealGameChk keyFirstUpperRealGameChk keyPlainRealGameAtChk
  exact ⟨⟨_, _, _, _, _, _⟩, fun pre post => SeededAttempt.game_mk _ _ _ _ pre post⟩

/-- **The model attempt of the key switch authorization game in the order of the Rust**, for
the check of a `PublicCheck`: the prover `workProverChkAt₃` that sends at the rounds `firstAt`
of the layout `keyFirstChains`, at the codes of `upperDecoder`; the squeeze rules
`weaveRulesAt`; the public check `workGoodAt` with the test of `chk`; and the coin law. These are
the data over which `Matches` is stated for the games of `KeyRomFirstUpper.lean`. The
definition claims nothing; that a byte prover matches this attempt is the hypothesis `Matches`
of the statements below.

Here the first opening adds the entries `enc` of the opening without its salts to the transcript,
whatever `enc` is; `keySwitchKeyFirstUpperAttempt` is the case `plainOpeningEntries`: the two unfold
to the same term. The definition claims nothing. -/
noncomputable def keySwitchKeyFirstUpperEncAttempt (Satisfies : Stmt → Wit → Prop) (x : Stmt)
    (w : Wit) : SeededAttempt 13 13 paths₁ paths₂ :=
  (keySwitchKeyFirstUpperEncAttemptSpec enc slackBits R₀ fq2 Why coord basis dual rho g data slots
      limbs
    gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃
    Satisfies x w).1

/-- **The model attempt of the key switch authorization game in the order of the Rust**, for
the check of a `PublicCheck`: the prover `workProverChkAt₃` that sends at the rounds `firstAt`
of the layout `keyFirstChains`, at the codes of `upperDecoder`; the squeeze rules
`weaveRulesAt`; the public check `workGoodAt` with the test of `chk`; and the coin law. These are
the data over which `Matches` is stated for the games of `KeyRomFirstUpper.lean`. The
definition claims nothing; that a byte prover matches this attempt is the hypothesis `Matches`
of the statements below. -/
noncomputable def keySwitchKeyFirstUpperAttempt (Satisfies : Stmt → Wit → Prop) (x : Stmt)
    (w : Wit) : SeededAttempt 13 13 paths₁ paths₂ :=
  (keySwitchKeyFirstUpperAttemptSpec slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
    gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃
    Satisfies x w).1

/-- At one attempt `keySwitchKeyFirstUpperEncProfileRealGameChk` is the checked game of
`keySwitchKeyFirstUpperEncAttempt`.

This is the statement of `keySwitchKeyFirstUpperAttempt_game` for any entries `enc` that the first
opening adds to the transcript: a function of the opening without its salts.
`keySwitchKeyFirstUpperAttempt_game` is the case `plainOpeningEntries`, one string for each field
element and each sibling; `rustOpeningEntries` is the framing of the Rust before #1511, the opened
rows as one string and then the siblings as one; `rustRowsOpeningEntries`, the rows alone, is that
of the Rust at `2e9acf38a`. The statement says nothing of which entries the prover of the Rust
absorbs. -/
theorem keySwitchKeyFirstUpperEncAttempt_game (Satisfies : Stmt → Wit → Prop) (x : Stmt) (w : Wit)
    {Aux γ : Type} (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    keySwitchKeyFirstUpperEncProfileRealGameChk enc slackBits R₀ fq2 Why coord basis dual rho g data
        slots
      limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ f₁
      f₂ f₃ Satisfies x w 1 pre post =
      (keySwitchKeyFirstUpperEncAttempt enc slackBits R₀ fq2 Why coord basis dual rho g data slots
          limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃
        Satisfies x w).game pre post :=
  (keySwitchKeyFirstUpperEncAttemptSpec enc slackBits R₀ fq2 Why coord basis dual rho g data slots
      limbs
    gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃
    Satisfies x w).2 pre post

/-- At one attempt `keySwitchKeyFirstUpperProfileRealGameChk` is the checked game of
`keySwitchKeyFirstUpperAttempt`. -/
theorem keySwitchKeyFirstUpperAttempt_game (Satisfies : Stmt → Wit → Prop) (x : Stmt) (w : Wit)
    {Aux γ : Type} (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    keySwitchKeyFirstUpperProfileRealGameChk slackBits R₀ fq2 Why coord basis dual rho g data slots
      limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ f₁
      f₂ f₃ Satisfies x w 1 pre post =
      (keySwitchKeyFirstUpperAttempt slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃
        Satisfies x w).game pre post := by
  exact keySwitchKeyFirstUpperEncAttempt_game plainOpeningEntries ..

/-- `Matches` for the attempt in the order of the Rust gives the `Agrees` premise of the release
bounds of `ZK/ReleaseFirstUpper.lean`: the law of the observer that sees the byte prover's
bytes agrees with the marked reference game whose observer sees the model proof encoded under
`grp`. `SeededAttempt.agrees` read through `keySwitchKeyFirstUpperEncAttempt_game`. `Matches` is a
hypothesis and is proved for no byte prover.

This is the statement of `keySwitchKeyFirstUpperAttempt_agrees` for any entries `enc` that the first
opening adds to the transcript: a function of the opening without its salts.
`keySwitchKeyFirstUpperAttempt_agrees` is the case `plainOpeningEntries`, one string for each field
element and each sibling; `rustOpeningEntries` is the framing of the Rust before #1511, the opened
rows as one string and then the siblings as one; `rustRowsOpeningEntries`, the rows alone, is that
of the Rust at `2e9acf38a`. The statement says nothing of which entries the prover of the Rust
absorbs. -/
theorem keySwitchKeyFirstUpperEncAttempt_agrees (Satisfies : Stmt → Wit → Prop) (x : Stmt)
    (w : Wit) {Aux γ : Type} (pre : Blake2sComp Aux) (grp : Grouping)
    (prover : (keySwitchKeyFirstUpperEncAttempt enc slackBits R₀ fq2 Why coord basis dual rho g data
        slots
      limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ f₁
      f₂ f₃ Satisfies x w).Ω →
      Digest → Blake2sComp (Option ByteArray))
    (post : Option ByteArray → Aux → Blake2sComp γ)
    (hmatch : (keySwitchKeyFirstUpperEncAttempt enc slackBits R₀ fq2 Why coord basis dual rho g data
        slots
      limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ f₁
      f₂ f₃ Satisfies x w).Matches prover grp) :
    Agrees
      ((keySwitchKeyFirstUpperEncAttempt enc slackBits R₀ fq2 Why coord basis dual rho g data slots
          limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃
        Satisfies x w).bytesLaw pre prover post)
      (keySwitchKeyFirstUpperEncProfileRealGameChk enc slackBits R₀ fq2 Why coord basis dual rho g
          data
        slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁
        hdrO₂ f₁ f₂ f₃ Satisfies x w 1 pre (mark (encodedPost grp post))) := by
  rw [keySwitchKeyFirstUpperEncAttempt_game enc]
  exact SeededAttempt.agrees _ pre prover post grp hmatch

/-- `Matches` for the attempt in the order of the Rust gives the `Agrees` premise of the release
bounds of `ZK/ReleaseFirstUpper.lean`: the law of the observer that sees the byte prover's
bytes agrees with the marked reference game whose observer sees the model proof encoded under
`grp`. `SeededAttempt.agrees` read through `keySwitchKeyFirstUpperAttempt_game`. `Matches` is a
hypothesis and is proved for no byte prover. -/
theorem keySwitchKeyFirstUpperAttempt_agrees (Satisfies : Stmt → Wit → Prop) (x : Stmt)
    (w : Wit) {Aux γ : Type} (pre : Blake2sComp Aux) (grp : Grouping)
    (prover : (keySwitchKeyFirstUpperAttempt slackBits R₀ fq2 Why coord basis dual rho g data slots
      limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ f₁
      f₂ f₃ Satisfies x w).Ω →
      Digest → Blake2sComp (Option ByteArray))
    (post : Option ByteArray → Aux → Blake2sComp γ)
    (hmatch : (keySwitchKeyFirstUpperAttempt slackBits R₀ fq2 Why coord basis dual rho g data slots
      limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ f₁
      f₂ f₃ Satisfies x w).Matches prover grp) :
    Agrees
      ((keySwitchKeyFirstUpperAttempt slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃
        Satisfies x w).bytesLaw pre prover post)
      (keySwitchKeyFirstUpperProfileRealGameChk slackBits R₀ fq2 Why coord basis dual rho g data
        slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁
        hdrO₂ f₁ f₂ f₃ Satisfies x w 1 pre (mark (encodedPost grp post))) := by
  apply keySwitchKeyFirstUpperEncAttempt_agrees plainOpeningEntries
  exact hmatch

omit chk in
include henc in
/-- **One key switch authorization publication by a byte prover, in the order of the Rust: the
observer's law is within `2601 / 10 ^ 4 + 1 / 2 ^ 152 + 1 / 2 ^ 152` of the simulator.** If the
byte prover `prover` publishes, on every supported draw and every oracle table on which the
model attempt succeeds, the encoding of the model's proof under the grouping `grp` (`Matches`
for `keySwitchKeyFirstUpperEncAttempt` at the pruned check), then the law of the observer that
sees its bytes is within this bound of the simulator game
`keySwitchKeyFirstUpperEncProfileSimGameChk`, whose observer sees the simulated proof encoded
under `grp`. It is `keySwitchKey_publication_finite_security` for the games with the message
absorbed before the search and the round challenge of the Pallas gate read from 16 bytes, with
the same constants; the hypotheses are those of
`Release.keySwitchKey_firstUpperEnc_release_finite_security`. The check is the pruned check: the
bound `2601 / 10 ^ 4` on an attempt that publishes nothing is proved for it, and it makes the
statement weak.

This is a statement about the model and a byte prover that matches it. `Matches` is proved for
no byte prover, and the facts on the compiled circuit for no circuit of Hinoki. What a reader
may conclude and which differences from the transcript of the Rust stay are in the docstring
of `keySwitchKey_firstUpperEnc_publication_finite_security_of_satisfies`.

This is the statement of `keySwitchKey_firstUpper_publication_finite_security` for any entries `enc`
that the first opening adds to the transcript: a function of the opening without its salts whose
strings are short (`henc`). `keySwitchKey_firstUpper_publication_finite_security` is the case
`plainOpeningEntries`, one string for each field element and each sibling; `rustOpeningEntries` is
the framing of the Rust before #1511, the opened rows as one string and then the siblings as one;
`rustRowsOpeningEntries`, the rows alone, is that of the Rust at `2e9acf38a`. The statement says
nothing of which entries the prover of the Rust absorbs. -/
theorem keySwitchKey_firstUpperEnc_publication_finite_security
    {Satisfies : Stmt → Wit → Prop} (hf₁ : f₁.Short) (hf₂ : f₂.Short) (hf₃ : f₃.Short)
    (D : DualBasis 128 coord basis dual rho)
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
    (hn : R₀.nh + 603 ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w)
    {Aux γ : Type} {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option ByteArray → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64)
    (grp : Grouping)
    (prover : (keySwitchKeyFirstUpperEncAttempt enc (chk := PublicCheck.pruned keySwitchS) slackBits
        R₀ fq2
      Why coord basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂
      ser serO stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ Satisfies x w).Ω →
      Digest → Blake2sComp (Option ByteArray))
    (hmatch : (keySwitchKeyFirstUpperEncAttempt enc (chk := PublicCheck.pruned keySwitchS) slackBits
        R₀ fq2
      Why coord basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂
      ser serO stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ Satisfies x w).Matches prover grp) :
    EventClose
      ((keySwitchKeyFirstUpperEncAttempt enc (chk := PublicCheck.pruned keySwitchS) slackBits R₀ fq2
          Why
        coord basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser
        serO stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ Satisfies x w).bytesLaw pre prover post)
      (keySwitchKeyFirstUpperEncProfileSimGameChk enc (chk := PublicCheck.pruned keySwitchS)
          slackBits R₀
        fq2 Why coord basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁
        paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ x 1 pre (encodedPost grp post))
      (2601 / 10 ^ 4 + 1 / 2 ^ 152 + 1 / 2 ^ 152) :=
  keySwitchKey_firstUpperEnc_release_finite_security enc henc slackBits R₀ fq2 Why coord basis dual
      rho g data
    slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂
    f₁ f₂ f₃ hf₁ hf₂ hf₃ D hslot hpos hwidth hlen hlimb hshape hread hcirc hrel hall₀ hser hserO hn
    hstmt hhead hhdr hhdrO₁ hhdrO₂ hw hpre (encodedPost_queryBound grp hpost) hQ₁ hQ₃
    (keySwitchKeyFirstUpperEncAttempt_agrees enc (chk := PublicCheck.pruned keySwitchS)
        slackBits R₀ fq2
      Why coord basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂
      ser serO stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ Satisfies x w pre grp prover post hmatch)

omit chk in
/-- **One key switch authorization publication by a byte prover, in the order of the Rust: the
observer's law is within `2601 / 10 ^ 4 + 1 / 2 ^ 152 + 1 / 2 ^ 152` of the simulator.** If the
byte prover `prover` publishes, on every supported draw and every oracle table on which the
model attempt succeeds, the encoding of the model's proof under the grouping `grp` (`Matches`
for `keySwitchKeyFirstUpperAttempt` at the pruned check), then the law of the observer that
sees its bytes is within this bound of the simulator game
`keySwitchKeyFirstUpperProfileSimGameChk`, whose observer sees the simulated proof encoded
under `grp`. It is `keySwitchKey_publication_finite_security` for the games with the message
absorbed before the search and the round challenge of the Pallas gate read from 16 bytes, with
the same constants; the hypotheses are those of
`Release.keySwitchKey_firstUpper_release_finite_security`. The check is the pruned check: the
bound `2601 / 10 ^ 4` on an attempt that publishes nothing is proved for it, and it makes the
statement weak.

This is a statement about the model and a byte prover that matches it. `Matches` is proved for
no byte prover, and the facts on the compiled circuit for no circuit of Hinoki. What a reader
may conclude and which differences from the transcript of the Rust stay are in the docstring
of `keySwitchKey_firstUpper_publication_finite_security_of_satisfies`. -/
theorem keySwitchKey_firstUpper_publication_finite_security
    {Satisfies : Stmt → Wit → Prop} (hf₁ : f₁.Short) (hf₂ : f₂.Short) (hf₃ : f₃.Short)
    (D : DualBasis 128 coord basis dual rho)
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
    (hn : R₀.nh + 603 ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w)
    {Aux γ : Type} {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option ByteArray → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64)
    (grp : Grouping)
    (prover : (keySwitchKeyFirstUpperAttempt (chk := PublicCheck.pruned keySwitchS) slackBits R₀ fq2
      Why coord basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂
      ser serO stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ Satisfies x w).Ω →
      Digest → Blake2sComp (Option ByteArray))
    (hmatch : (keySwitchKeyFirstUpperAttempt (chk := PublicCheck.pruned keySwitchS) slackBits R₀ fq2
      Why coord basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂
      ser serO stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ Satisfies x w).Matches prover grp) :
    EventClose
      ((keySwitchKeyFirstUpperAttempt (chk := PublicCheck.pruned keySwitchS) slackBits R₀ fq2 Why
        coord basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser
        serO stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ Satisfies x w).bytesLaw pre prover post)
      (keySwitchKeyFirstUpperProfileSimGameChk (chk := PublicCheck.pruned keySwitchS) slackBits R₀
        fq2 Why coord basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁
        paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ x 1 pre (encodedPost grp post))
      (2601 / 10 ^ 4 + 1 / 2 ^ 152 + 1 / 2 ^ 152) := by
  apply keySwitchKey_firstUpperEnc_publication_finite_security
    plainOpeningEntries WorkChainLayout.short_plainOpeningEntries
  case hf₁ => exact hf₁
  case hf₂ => exact hf₂
  case hf₃ => exact hf₃
  case D => exact D
  case hslot => exact hslot
  case hpos => exact hpos
  case hwidth => exact hwidth
  case hlen => exact hlen
  case hlimb => exact hlimb
  case hshape => exact hshape
  case hread => exact hread
  case hcirc => exact hcirc
  case hrel => exact hrel
  case hall₀ => exact hall₀
  case hser => exact hser
  case hserO => exact hserO
  case hn => exact hn
  case hstmt => exact hstmt
  case hhead => exact hhead
  case hhdr => exact hhdr
  case hhdrO₁ => exact hhdrO₁
  case hhdrO₂ => exact hhdrO₂
  case hw => exact hw
  case hpre => exact hpre
  case hpost => exact hpost
  case hQ₁ => exact hQ₁
  case hQ₃ => exact hQ₃
  case hmatch => exact hmatch

end Attempt

/-! ## At the fixed choices of `ReleaseInstances.lean` -/

section FixedFirstUpper

variable (enc : PlainOpening → List Transcript.Entry)
  (henc : ∀ o, Short (enc o))

variable {Stmt Wit : Type} (slackBits : ℕ) (fq2 : Block → Fp64.Fq2)
  (coord : F128 → Fin 128 → F128) (basis dual : Fin 128 → F128) (rho : F128) (g : F128ˣ)
  (data : Stmt → Wit → ℕ → Bool) (slots : ℕ)
  (limbs : Ctx Stmt (Unit × (Fin Geometry.keySwitch.pins → F128))
    (Fin Geometry.keySwitch.pins → F128) → List Limb)
  (gate : Ctx Stmt (Unit × (Fin Geometry.keySwitch.pins → F128))
    (Fin Geometry.keySwitch.pins → F128) →
    (Fin 11 → PallasBaseField) → Gate PallasBaseField)
  (circuit : Ctx Stmt (Unit × (Fin Geometry.keySwitch.pins → F128))
    (Fin Geometry.keySwitch.pins → F128) → Circuit F128)
  (gateWeight : Ctx Stmt (Unit × (Fin Geometry.keySwitch.pins → F128))
    (Fin Geometry.keySwitch.pins → F128) →
    List F128 → ℕ → F128)
  (bindWeight : Ctx Stmt (Unit × (Fin Geometry.keySwitch.pins → F128))
    (Fin Geometry.keySwitch.pins → F128) →
    List (Event (Profile.keySwitchKey slackBits) PallasBaseField Fp64.Fq2) → ℕ → F128)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 13 + 2 ^ 13)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.keySwitch.pins → F128)
    (Chunk (sorts PallasBaseField Fp64.Fq2)) F128 → List UInt8)
  (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (f₁ f₂ f₃ : Framer)

include henc in
/-- **One key switch authorization publication by a byte prover in the order of the Rust, at
the fixed choices of `ReleaseInstances.lean`**: the header `unitReading`, `Why := Unit`, and
serializers and header items cut to `2 ^ 64 - 1` bytes by `cap`. The hypotheses left are the
circuit record `facts`, the short framers, `Satisfies x w`, the observer's query budgets and
`Matches` for the byte prover, at the pruned check. The bound is that of
`keySwitchKey_firstUpperEnc_publication_finite_security`; its first term `2601 / 10 ^ 4` makes it
weak.

`Matches` is stated for the attempt with the cut serializers; on a message of `2 ^ 64` bytes or
more they differ from `ser`, and nothing here shows that honest messages are shorter. The
circuit record is proved for no circuit of Hinoki, and `Matches` for no byte prover. This is a
statement about the model; it says nothing about the Rust prover. What a reader may conclude
and which differences stay are in the docstring of
`keySwitchKey_firstUpperEnc_publication_finite_security_of_satisfies`.

This is the statement of `keySwitchKey_firstUpper_publication_finite_security_of_facts` for any
entries `enc` that the first opening adds to the transcript: a function of the opening without its
salts whose strings are short (`henc`).
`keySwitchKey_firstUpper_publication_finite_security_of_facts` is the case `plainOpeningEntries`,
one string for each field element and each sibling; `rustOpeningEntries` is the framing of the Rust
before #1511, the opened rows as one string and then the siblings as one; `rustRowsOpeningEntries`,
the rows alone, is that of the Rust at `2e9acf38a`. The statement says nothing of which entries the
prover of the Rust absorbs. -/
theorem keySwitchKey_firstUpperEnc_publication_finite_security_of_facts
    {Satisfies : Stmt → Wit → Prop} (hf₁ : f₁.Short) (hf₂ : f₂.Short) (hf₃ : f₃.Short)
    (facts : KeySwitchKeyCircuitFacts Satisfies coord basis dual rho data slots limbs gate
      circuit)
    {x : Stmt} {w : Wit} (hw : Satisfies x w)
    {Aux γ : Type} {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option ByteArray → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64)
    (grp : Grouping)
    (prover : (keySwitchKeyFirstUpperEncAttempt enc (chk := PublicCheck.pruned keySwitchS) slackBits
      (unitReading Stmt Geometry.keySwitch) fq2 Unit coord basis dual rho g data slots limbs gate
      circuit gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt)
      (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ Satisfies x w).Ω →
      Digest → Blake2sComp (Option ByteArray))
    (hmatch : (keySwitchKeyFirstUpperEncAttempt enc (chk := PublicCheck.pruned keySwitchS) slackBits
      (unitReading Stmt Geometry.keySwitch) fq2 Unit coord basis dual rho g data slots limbs gate
      circuit gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt)
      (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ Satisfies x
      w).Matches prover grp) :
    EventClose
      ((keySwitchKeyFirstUpperEncAttempt enc (chk := PublicCheck.pruned keySwitchS) slackBits
        (unitReading Stmt Geometry.keySwitch) fq2 Unit coord basis dual rho g data slots limbs gate
        circuit gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt)
        (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ Satisfies x
        w).bytesLaw pre prover post)
      (keySwitchKeyFirstUpperEncProfileSimGameChk enc (chk := PublicCheck.pruned keySwitchS)
          slackBits
        (unitReading Stmt Geometry.keySwitch) fq2 Unit coord basis dual rho g data slots limbs gate
        circuit gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt)
        (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ x 1 pre
        (encodedPost grp post))
      (2601 / 10 ^ 4 + 1 / 2 ^ 152 + 1 / 2 ^ 152) :=
  keySwitchKey_firstUpperEnc_publication_finite_security enc henc slackBits
    (unitReading Stmt Geometry.keySwitch) fq2 Unit coord basis dual rho g data slots limbs gate
    circuit gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt)
    (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ hf₁ hf₂ hf₃ facts.D
    facts.hslot facts.hpos facts.hwidth facts.hlen facts.hlimb facts.hshape facts.hread facts.hcirc
    facts.hrel (unitReading_hall Stmt Geometry.keySwitch) (fun _ => cap_length_lt _)
    (fun _ => cap_length_lt _) (show 0 + 603 ≤ 2 ^ 16 by norm_num) (capAll_length_lt stmt)
    (capAll_length_lt head) (fun _ _ _ => capAll_length_lt _) (fun _ _ => capAll_length_lt _)
    (fun _ _ => capAll_length_lt _) hw hpre hpost hQ₁ hQ₃ grp prover hmatch

/-- **One key switch authorization publication by a byte prover in the order of the Rust, at
the fixed choices of `ReleaseInstances.lean`**: the header `unitReading`, `Why := Unit`, and
serializers and header items cut to `2 ^ 64 - 1` bytes by `cap`. The hypotheses left are the
circuit record `facts`, the short framers, `Satisfies x w`, the observer's query budgets and
`Matches` for the byte prover, at the pruned check. The bound is that of
`keySwitchKey_firstUpper_publication_finite_security`; its first term `2601 / 10 ^ 4` makes it
weak.

`Matches` is stated for the attempt with the cut serializers; on a message of `2 ^ 64` bytes or
more they differ from `ser`, and nothing here shows that honest messages are shorter. The
circuit record is proved for no circuit of Hinoki, and `Matches` for no byte prover. This is a
statement about the model; it says nothing about the Rust prover. What a reader may conclude
and which differences stay are in the docstring of
`keySwitchKey_firstUpper_publication_finite_security_of_satisfies`. -/
theorem keySwitchKey_firstUpper_publication_finite_security_of_facts
    {Satisfies : Stmt → Wit → Prop} (hf₁ : f₁.Short) (hf₂ : f₂.Short) (hf₃ : f₃.Short)
    (facts : KeySwitchKeyCircuitFacts Satisfies coord basis dual rho data slots limbs gate
      circuit)
    {x : Stmt} {w : Wit} (hw : Satisfies x w)
    {Aux γ : Type} {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option ByteArray → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64)
    (grp : Grouping)
    (prover : (keySwitchKeyFirstUpperAttempt (chk := PublicCheck.pruned keySwitchS) slackBits
      (unitReading Stmt Geometry.keySwitch) fq2 Unit coord basis dual rho g data slots limbs gate
      circuit gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt)
      (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ Satisfies x w).Ω →
      Digest → Blake2sComp (Option ByteArray))
    (hmatch : (keySwitchKeyFirstUpperAttempt (chk := PublicCheck.pruned keySwitchS) slackBits
      (unitReading Stmt Geometry.keySwitch) fq2 Unit coord basis dual rho g data slots limbs gate
      circuit gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt)
      (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ Satisfies x
      w).Matches prover grp) :
    EventClose
      ((keySwitchKeyFirstUpperAttempt (chk := PublicCheck.pruned keySwitchS) slackBits
        (unitReading Stmt Geometry.keySwitch) fq2 Unit coord basis dual rho g data slots limbs gate
        circuit gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt)
        (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ Satisfies x
        w).bytesLaw pre prover post)
      (keySwitchKeyFirstUpperProfileSimGameChk (chk := PublicCheck.pruned keySwitchS) slackBits
        (unitReading Stmt Geometry.keySwitch) fq2 Unit coord basis dual rho g data slots limbs gate
        circuit gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt)
        (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ x 1 pre
        (encodedPost grp post))
      (2601 / 10 ^ 4 + 1 / 2 ^ 152 + 1 / 2 ^ 152) := by
  apply keySwitchKey_firstUpperEnc_publication_finite_security_of_facts
    plainOpeningEntries WorkChainLayout.short_plainOpeningEntries
  case hf₁ => exact hf₁
  case hf₂ => exact hf₂
  case hf₃ => exact hf₃
  case facts => exact facts
  case hw => exact hw
  case hpre => exact hpre
  case hpost => exact hpost
  case hQ₁ => exact hQ₁
  case hQ₃ => exact hQ₃
  case hmatch => exact hmatch

include henc in
/-- **One key switch authorization publication by a byte prover in the order of the Rust,
against the reference game that checks exact coverage, with no charge for the positions.** At
the fixed choices of `ReleaseInstances.lean`, if the byte prover matches the attempt of the
exact check (`Matches` for `keySwitchKeyFirstUpperEncAttempt` at `PublicCheck.exact`), the
observer's law against it is within `2 / 10 ^ 30 + 1 / 2 ^ 152 + 1 / 2 ^ 152` of the simulator
of the exact check. It is `keySwitchKey_publication_exact_lanePads_finite_security_of_facts`
for the games with the message absorbed before the search and the round challenge of the Pallas
gate read from 16 bytes, with the same bound, from
`Release.keySwitchKey_firstUpperEnc_release_exact_lanePads_finite_security`.

The hypotheses are those of `keySwitchKey_firstUpperEnc_publication_finite_security_of_facts`,
whose bound is `2601 / 10 ^ 4 + 1 / 2 ^ 152 + 1 / 2 ^ 152`, with `Matches` for the attempt of
the exact check: that check passes on every view on which the pruned test passes and possibly
on more (`PublicCheck.chk_le_exact`), so `Matches` asks for byte agreement on more oracle
tables. The exact check
is a classical decision, so the simulator is a law, not a program. The circuit record is
proved for no circuit of Hinoki, and `Matches` for no byte prover. This is a statement about
the model; it says nothing about the Rust prover. What a reader may conclude and which
differences stay are in the docstring of
`keySwitchKey_firstUpperEnc_publication_exact_lanePads_finite_security_of_satisfies`.

This is the statement of
`keySwitchKey_firstUpper_publication_exact_lanePads_finite_security_of_facts` for any entries `enc`
that the first opening adds to the transcript: a function of the opening without its salts whose
strings are short (`henc`).
`keySwitchKey_firstUpper_publication_exact_lanePads_finite_security_of_facts` is the case
`plainOpeningEntries`, one string for each field element and each sibling; `rustOpeningEntries` is
the framing of the Rust before #1511, the opened rows as one string and then the siblings as one;
`rustRowsOpeningEntries`, the rows alone, is that of the Rust at `2e9acf38a`. The statement says
nothing of which entries the prover of the Rust absorbs. -/
theorem keySwitchKey_firstUpperEnc_publication_exact_lanePads_finite_security_of_facts
    {Satisfies : Stmt → Wit → Prop} (hf₁ : f₁.Short) (hf₂ : f₂.Short) (hf₃ : f₃.Short)
    (facts : KeySwitchKeyCircuitFacts Satisfies coord basis dual rho data slots limbs gate
      circuit)
    {x : Stmt} {w : Wit} (hw : Satisfies x w)
    {Aux γ : Type} {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option ByteArray → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64)
    (grp : Grouping)
    (prover : (keySwitchKeyFirstUpperEncAttempt enc (chk := PublicCheck.exact keySwitchS) slackBits
      (unitReading Stmt Geometry.keySwitch) fq2 Unit coord basis dual rho g data slots limbs gate
      circuit gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt)
      (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ Satisfies x w).Ω →
      Digest → Blake2sComp (Option ByteArray))
    (hmatch : (keySwitchKeyFirstUpperEncAttempt enc (chk := PublicCheck.exact keySwitchS) slackBits
      (unitReading Stmt Geometry.keySwitch) fq2 Unit coord basis dual rho g data slots limbs gate
      circuit gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt)
      (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ Satisfies x
      w).Matches prover grp) :
    EventClose
      ((keySwitchKeyFirstUpperEncAttempt enc (chk := PublicCheck.exact keySwitchS) slackBits
        (unitReading Stmt Geometry.keySwitch) fq2 Unit coord basis dual rho g data slots limbs gate
        circuit gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt)
        (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ Satisfies x
        w).bytesLaw pre prover post)
      (keySwitchKeyFirstUpperEncProfileSimGameChk enc (chk := PublicCheck.exact keySwitchS)
          slackBits
        (unitReading Stmt Geometry.keySwitch) fq2 Unit coord basis dual rho g data slots limbs gate
        circuit gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt)
        (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ x 1 pre
        (encodedPost grp post))
      (2 / 10 ^ 30 + 1 / 2 ^ 152 + 1 / 2 ^ 152) :=
  keySwitchKey_firstUpperEnc_release_exact_lanePads_finite_security enc henc slackBits
    (unitReading Stmt Geometry.keySwitch) fq2 Unit coord basis dual rho g data slots limbs gate
    circuit gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt)
    (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ hf₁ hf₂ hf₃ facts.D
    facts.hslot facts.hpos facts.hwidth facts.hlen facts.hlimb facts.hshape facts.hread facts.hcirc
    facts.hrel (unitReading_hall Stmt Geometry.keySwitch) (fun _ => cap_length_lt _)
    (fun _ => cap_length_lt _) (show 0 + 603 ≤ 2 ^ 16 by norm_num) (capAll_length_lt stmt)
    (capAll_length_lt head) (fun _ _ _ => capAll_length_lt _) (fun _ _ => capAll_length_lt _)
    (fun _ _ => capAll_length_lt _) hw hpre (encodedPost_queryBound grp hpost) hQ₁ hQ₃
    (keySwitchKeyFirstUpperEncAttempt_agrees enc (chk := PublicCheck.exact keySwitchS)
        slackBits
      (unitReading Stmt Geometry.keySwitch) fq2 Unit coord basis dual rho g data slots limbs gate
      circuit gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt)
      (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ Satisfies x w pre grp
      prover post hmatch)

/-- **One key switch authorization publication by a byte prover in the order of the Rust,
against the reference game that checks exact coverage, with no charge for the positions.** At
the fixed choices of `ReleaseInstances.lean`, if the byte prover matches the attempt of the
exact check (`Matches` for `keySwitchKeyFirstUpperAttempt` at `PublicCheck.exact`), the
observer's law against it is within `2 / 10 ^ 30 + 1 / 2 ^ 152 + 1 / 2 ^ 152` of the simulator
of the exact check. It is `keySwitchKey_publication_exact_lanePads_finite_security_of_facts`
for the games with the message absorbed before the search and the round challenge of the Pallas
gate read from 16 bytes, with the same bound, from
`Release.keySwitchKey_firstUpper_release_exact_lanePads_finite_security`.

The hypotheses are those of `keySwitchKey_firstUpper_publication_finite_security_of_facts`,
whose bound is `2601 / 10 ^ 4 + 1 / 2 ^ 152 + 1 / 2 ^ 152`, with `Matches` for the attempt of
the exact check: that check passes on every view on which the pruned test passes and possibly
on more (`PublicCheck.chk_le_exact`), so `Matches` asks for byte agreement on more oracle
tables. The exact check
is a classical decision, so the simulator is a law, not a program. The circuit record is
proved for no circuit of Hinoki, and `Matches` for no byte prover. This is a statement about
the model; it says nothing about the Rust prover. What a reader may conclude and which
differences stay are in the docstring of
`keySwitchKey_firstUpper_publication_exact_lanePads_finite_security_of_satisfies`. -/
theorem keySwitchKey_firstUpper_publication_exact_lanePads_finite_security_of_facts
    {Satisfies : Stmt → Wit → Prop} (hf₁ : f₁.Short) (hf₂ : f₂.Short) (hf₃ : f₃.Short)
    (facts : KeySwitchKeyCircuitFacts Satisfies coord basis dual rho data slots limbs gate
      circuit)
    {x : Stmt} {w : Wit} (hw : Satisfies x w)
    {Aux γ : Type} {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option ByteArray → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64)
    (grp : Grouping)
    (prover : (keySwitchKeyFirstUpperAttempt (chk := PublicCheck.exact keySwitchS) slackBits
      (unitReading Stmt Geometry.keySwitch) fq2 Unit coord basis dual rho g data slots limbs gate
      circuit gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt)
      (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ Satisfies x w).Ω →
      Digest → Blake2sComp (Option ByteArray))
    (hmatch : (keySwitchKeyFirstUpperAttempt (chk := PublicCheck.exact keySwitchS) slackBits
      (unitReading Stmt Geometry.keySwitch) fq2 Unit coord basis dual rho g data slots limbs gate
      circuit gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt)
      (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ Satisfies x
      w).Matches prover grp) :
    EventClose
      ((keySwitchKeyFirstUpperAttempt (chk := PublicCheck.exact keySwitchS) slackBits
        (unitReading Stmt Geometry.keySwitch) fq2 Unit coord basis dual rho g data slots limbs gate
        circuit gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt)
        (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ Satisfies x
        w).bytesLaw pre prover post)
      (keySwitchKeyFirstUpperProfileSimGameChk (chk := PublicCheck.exact keySwitchS) slackBits
        (unitReading Stmt Geometry.keySwitch) fq2 Unit coord basis dual rho g data slots limbs gate
        circuit gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt)
        (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ x 1 pre
        (encodedPost grp post))
      (2 / 10 ^ 30 + 1 / 2 ^ 152 + 1 / 2 ^ 152) := by
  apply keySwitchKey_firstUpperEnc_publication_exact_lanePads_finite_security_of_facts
    plainOpeningEntries WorkChainLayout.short_plainOpeningEntries
  case hf₁ => exact hf₁
  case hf₂ => exact hf₂
  case hf₃ => exact hf₃
  case facts => exact facts
  case hw => exact hw
  case hpre => exact hpre
  case hpost => exact hpost
  case hQ₁ => exact hQ₁
  case hQ₃ => exact hQ₃
  case hmatch => exact hmatch

end FixedFirstUpper

/-! ## For a relation that the checker read -/

section RelationFirstUpper

variable (enc : PlainOpening → List Transcript.Entry)
  (henc : ∀ o, Short (enc o))

variable {Stmt Wit : Type} (slackBits : ℕ) (fq2 : Block → Fp64.Fq2) (g : F128ˣ)
  (data : Stmt → Wit → ℕ → Bool)
  (gate : Ctx Stmt (Unit × (Fin Geometry.keySwitch.pins → F128))
    (Fin Geometry.keySwitch.pins → F128) →
    (Fin 11 → PallasBaseField) → Gate PallasBaseField)
  (gateWeight : Ctx Stmt (Unit × (Fin Geometry.keySwitch.pins → F128))
    (Fin Geometry.keySwitch.pins → F128) →
    List F128 → ℕ → F128)
  (bindWeight : Ctx Stmt (Unit × (Fin Geometry.keySwitch.pins → F128))
    (Fin Geometry.keySwitch.pins → F128) →
    List (Event (Profile.keySwitchKey slackBits) PallasBaseField Fp64.Fq2) → ℕ → F128)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 13 + 2 ^ 13)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.keySwitch.pins → F128)
    (Chunk (sorts PallasBaseField Fp64.Fq2)) F128 → List UInt8)
  (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (f₁ f₂ f₃ : Framer)

include henc in
/-- **One key switch authorization publication by a byte prover in the order of the Rust, for a
relation that the checker read.** It is
`keySwitchKey_firstUpperEnc_publication_finite_security_of_facts` at the basis of the Rust and at
the slots, limbs and binary circuit of the relation `R` that `Spec.checkRelation` returned for
the sections `s` and the expansion `e`. The dimension hypotheses of the circuit record are
proved from the test. The hypotheses left are `hR`, the two facts of
`KeySwitchKeyRelationFacts`, the short framers, `Satisfies x w`, the observer's query budgets
and `Matches`, at the pruned check.

`hR` is proved for the sections of no key, the two facts for no relation and `Matches` for no
byte prover. The first term `2601 / 10 ^ 4` of the bound makes it weak. This is a statement
about the model; it says nothing about the Rust prover. What a reader may conclude and which
differences stay are in the docstring of
`keySwitchKey_firstUpperEnc_publication_finite_security_of_satisfies`.

This is the statement of `keySwitchKey_firstUpper_publication_finite_security_of_relation` for any
entries `enc` that the first opening adds to the transcript: a function of the opening without its
salts whose strings are short (`henc`).
`keySwitchKey_firstUpper_publication_finite_security_of_relation` is the case `plainOpeningEntries`,
one string for each field element and each sibling; `rustOpeningEntries` is the framing of the Rust
before #1511, the opened rows as one string and then the siblings as one; `rustRowsOpeningEntries`,
the rows alone, is that of the Rust at `2e9acf38a`. The statement says nothing of which entries the
prover of the Rust absorbs. -/
theorem keySwitchKey_firstUpperEnc_publication_finite_security_of_relation
    {Satisfies : Stmt → Wit → Prop} {s : Spec.Sections} {e : Spec.Expansion}
    {R : Spec.Relation} (hf₁ : f₁.Short) (hf₂ : f₂.Short) (hf₃ : f₃.Short)
    (hR : Spec.checkRelation .ks s e = .ok R)
    (facts : KeySwitchKeyRelationFacts (Hd := Unit) Satisfies data R gate)
    {x : Stmt} {w : Wit} (hw : Satisfies x w)
    {Aux γ : Type} {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option ByteArray → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64)
    (grp : Grouping)
    (prover : (keySwitchKeyFirstUpperEncAttempt enc (chk := PublicCheck.pruned keySwitchS) slackBits
      (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis RustBasis.dual
      RustBasis.rho g data R.slots.size (fun _ => limbs R) gate (fun _ => circuit F128 R) gateWeight
      bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr)
      (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ Satisfies x w).Ω →
      Digest → Blake2sComp (Option ByteArray))
    (hmatch : (keySwitchKeyFirstUpperEncAttempt enc (chk := PublicCheck.pruned keySwitchS) slackBits
      (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis RustBasis.dual
      RustBasis.rho g data R.slots.size (fun _ => limbs R) gate (fun _ => circuit F128 R) gateWeight
      bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr)
      (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ Satisfies x w).Matches prover grp) :
    EventClose
      ((keySwitchKeyFirstUpperEncAttempt enc (chk := PublicCheck.pruned keySwitchS) slackBits
        (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis
        RustBasis.dual RustBasis.rho g data R.slots.size (fun _ => limbs R) gate
        (fun _ => circuit F128 R) gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO)
        (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ Satisfies
        x w).bytesLaw pre prover post)
      (keySwitchKeyFirstUpperEncProfileSimGameChk enc (chk := PublicCheck.pruned keySwitchS)
          slackBits
        (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis
        RustBasis.dual RustBasis.rho g data R.slots.size (fun _ => limbs R) gate
        (fun _ => circuit F128 R) gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO)
        (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ x 1 pre
        (encodedPost grp post))
      (2601 / 10 ^ 4 + 1 / 2 ^ 152 + 1 / 2 ^ 152) :=
  keySwitchKey_firstUpperEnc_publication_finite_security_of_facts enc henc slackBits fq2 _ _ _ _ g
      data _ _ _ _
    gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ hf₁ hf₂ hf₃
    (keySwitchKeyCircuitFacts_of_relation (Spec.checkRelation_eq_ok.mp hR).2 facts) hw hpre hpost
    hQ₁ hQ₃ grp prover hmatch

/-- **One key switch authorization publication by a byte prover in the order of the Rust, for a
relation that the checker read.** It is
`keySwitchKey_firstUpper_publication_finite_security_of_facts` at the basis of the Rust and at
the slots, limbs and binary circuit of the relation `R` that `Spec.checkRelation` returned for
the sections `s` and the expansion `e`. The dimension hypotheses of the circuit record are
proved from the test. The hypotheses left are `hR`, the two facts of
`KeySwitchKeyRelationFacts`, the short framers, `Satisfies x w`, the observer's query budgets
and `Matches`, at the pruned check.

`hR` is proved for the sections of no key, the two facts for no relation and `Matches` for no
byte prover. The first term `2601 / 10 ^ 4` of the bound makes it weak. This is a statement
about the model; it says nothing about the Rust prover. What a reader may conclude and which
differences stay are in the docstring of
`keySwitchKey_firstUpper_publication_finite_security_of_satisfies`. -/
theorem keySwitchKey_firstUpper_publication_finite_security_of_relation
    {Satisfies : Stmt → Wit → Prop} {s : Spec.Sections} {e : Spec.Expansion}
    {R : Spec.Relation} (hf₁ : f₁.Short) (hf₂ : f₂.Short) (hf₃ : f₃.Short)
    (hR : Spec.checkRelation .ks s e = .ok R)
    (facts : KeySwitchKeyRelationFacts (Hd := Unit) Satisfies data R gate)
    {x : Stmt} {w : Wit} (hw : Satisfies x w)
    {Aux γ : Type} {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option ByteArray → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64)
    (grp : Grouping)
    (prover : (keySwitchKeyFirstUpperAttempt (chk := PublicCheck.pruned keySwitchS) slackBits
      (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis RustBasis.dual
      RustBasis.rho g data R.slots.size (fun _ => limbs R) gate (fun _ => circuit F128 R) gateWeight
      bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr)
      (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ Satisfies x w).Ω →
      Digest → Blake2sComp (Option ByteArray))
    (hmatch : (keySwitchKeyFirstUpperAttempt (chk := PublicCheck.pruned keySwitchS) slackBits
      (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis RustBasis.dual
      RustBasis.rho g data R.slots.size (fun _ => limbs R) gate (fun _ => circuit F128 R) gateWeight
      bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr)
      (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ Satisfies x w).Matches prover grp) :
    EventClose
      ((keySwitchKeyFirstUpperAttempt (chk := PublicCheck.pruned keySwitchS) slackBits
        (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis
        RustBasis.dual RustBasis.rho g data R.slots.size (fun _ => limbs R) gate
        (fun _ => circuit F128 R) gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO)
        (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ Satisfies
        x w).bytesLaw pre prover post)
      (keySwitchKeyFirstUpperProfileSimGameChk (chk := PublicCheck.pruned keySwitchS) slackBits
        (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis
        RustBasis.dual RustBasis.rho g data R.slots.size (fun _ => limbs R) gate
        (fun _ => circuit F128 R) gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO)
        (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ x 1 pre
        (encodedPost grp post))
      (2601 / 10 ^ 4 + 1 / 2 ^ 152 + 1 / 2 ^ 152) := by
  apply keySwitchKey_firstUpperEnc_publication_finite_security_of_relation
    plainOpeningEntries WorkChainLayout.short_plainOpeningEntries
  case hf₁ => exact hf₁
  case hf₂ => exact hf₂
  case hf₃ => exact hf₃
  case hR => exact hR
  case facts => exact facts
  case hw => exact hw
  case hpre => exact hpre
  case hpost => exact hpost
  case hQ₁ => exact hQ₁
  case hQ₃ => exact hQ₃
  case hmatch => exact hmatch

include henc in
/-- **One key switch authorization publication by a byte prover in the order of the Rust against
the exact check, for a relation that the checker read.** It is
`keySwitchKey_firstUpperEnc_publication_exact_lanePads_finite_security_of_facts` at the basis of
the Rust and at the slots, limbs and binary circuit of the relation `R` that
`Spec.checkRelation` returned. The hypotheses left are `hR`, the two facts of
`KeySwitchKeyRelationFacts`, the short framers, `Satisfies x w`, the observer's query budgets
and `Matches` for the attempt of the exact check.

`hR` is proved for the sections of no key, the two facts for no relation and `Matches` for no
byte prover. The exact check is a classical decision, so the simulator is a law, not a program.
This is a statement about the model; it says nothing about the Rust prover. What a reader may
conclude and which differences stay are in the docstring of
`keySwitchKey_firstUpperEnc_publication_exact_lanePads_finite_security_of_satisfies`.

This is the statement of
`keySwitchKey_firstUpper_publication_exact_lanePads_finite_security_of_relation` for any entries
`enc` that the first opening adds to the transcript: a function of the opening without its salts
whose strings are short (`henc`).
`keySwitchKey_firstUpper_publication_exact_lanePads_finite_security_of_relation` is the case
`plainOpeningEntries`, one string for each field element and each sibling; `rustOpeningEntries` is
the framing of the Rust before #1511, the opened rows as one string and then the siblings as one;
`rustRowsOpeningEntries`, the rows alone, is that of the Rust at `2e9acf38a`. The statement says
nothing of which entries the prover of the Rust absorbs. -/
theorem keySwitchKey_firstUpperEnc_publication_exact_lanePads_finite_security_of_relation
    {Satisfies : Stmt → Wit → Prop} {s : Spec.Sections} {e : Spec.Expansion}
    {R : Spec.Relation} (hf₁ : f₁.Short) (hf₂ : f₂.Short) (hf₃ : f₃.Short)
    (hR : Spec.checkRelation .ks s e = .ok R)
    (facts : KeySwitchKeyRelationFacts (Hd := Unit) Satisfies data R gate)
    {x : Stmt} {w : Wit} (hw : Satisfies x w)
    {Aux γ : Type} {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option ByteArray → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64)
    (grp : Grouping)
    (prover : (keySwitchKeyFirstUpperEncAttempt enc (chk := PublicCheck.exact keySwitchS) slackBits
      (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis RustBasis.dual
      RustBasis.rho g data R.slots.size (fun _ => limbs R) gate (fun _ => circuit F128 R) gateWeight
      bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr)
      (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ Satisfies x w).Ω →
      Digest → Blake2sComp (Option ByteArray))
    (hmatch : (keySwitchKeyFirstUpperEncAttempt enc (chk := PublicCheck.exact keySwitchS) slackBits
      (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis RustBasis.dual
      RustBasis.rho g data R.slots.size (fun _ => limbs R) gate (fun _ => circuit F128 R) gateWeight
      bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr)
      (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ Satisfies x w).Matches prover grp) :
    EventClose
      ((keySwitchKeyFirstUpperEncAttempt enc (chk := PublicCheck.exact keySwitchS) slackBits
        (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis
        RustBasis.dual RustBasis.rho g data R.slots.size (fun _ => limbs R) gate
        (fun _ => circuit F128 R) gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO)
        (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ Satisfies
        x w).bytesLaw pre prover post)
      (keySwitchKeyFirstUpperEncProfileSimGameChk enc (chk := PublicCheck.exact keySwitchS)
          slackBits
        (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis
        RustBasis.dual RustBasis.rho g data R.slots.size (fun _ => limbs R) gate
        (fun _ => circuit F128 R) gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO)
        (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ x 1 pre
        (encodedPost grp post))
      (2 / 10 ^ 30 + 1 / 2 ^ 152 + 1 / 2 ^ 152) :=
  keySwitchKey_firstUpperEnc_publication_exact_lanePads_finite_security_of_facts enc henc slackBits
      fq2 _ _ _ _
    g data _ _ _ _ gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃
    hf₁ hf₂ hf₃ (keySwitchKeyCircuitFacts_of_relation (Spec.checkRelation_eq_ok.mp hR).2 facts) hw
    hpre hpost hQ₁ hQ₃ grp prover hmatch

/-- **One key switch authorization publication by a byte prover in the order of the Rust against
the exact check, for a relation that the checker read.** It is
`keySwitchKey_firstUpper_publication_exact_lanePads_finite_security_of_facts` at the basis of
the Rust and at the slots, limbs and binary circuit of the relation `R` that
`Spec.checkRelation` returned. The hypotheses left are `hR`, the two facts of
`KeySwitchKeyRelationFacts`, the short framers, `Satisfies x w`, the observer's query budgets
and `Matches` for the attempt of the exact check.

`hR` is proved for the sections of no key, the two facts for no relation and `Matches` for no
byte prover. The exact check is a classical decision, so the simulator is a law, not a program.
This is a statement about the model; it says nothing about the Rust prover. What a reader may
conclude and which differences stay are in the docstring of
`keySwitchKey_firstUpper_publication_exact_lanePads_finite_security_of_satisfies`. -/
theorem keySwitchKey_firstUpper_publication_exact_lanePads_finite_security_of_relation
    {Satisfies : Stmt → Wit → Prop} {s : Spec.Sections} {e : Spec.Expansion}
    {R : Spec.Relation} (hf₁ : f₁.Short) (hf₂ : f₂.Short) (hf₃ : f₃.Short)
    (hR : Spec.checkRelation .ks s e = .ok R)
    (facts : KeySwitchKeyRelationFacts (Hd := Unit) Satisfies data R gate)
    {x : Stmt} {w : Wit} (hw : Satisfies x w)
    {Aux γ : Type} {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option ByteArray → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64)
    (grp : Grouping)
    (prover : (keySwitchKeyFirstUpperAttempt (chk := PublicCheck.exact keySwitchS) slackBits
      (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis RustBasis.dual
      RustBasis.rho g data R.slots.size (fun _ => limbs R) gate (fun _ => circuit F128 R) gateWeight
      bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr)
      (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ Satisfies x w).Ω →
      Digest → Blake2sComp (Option ByteArray))
    (hmatch : (keySwitchKeyFirstUpperAttempt (chk := PublicCheck.exact keySwitchS) slackBits
      (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis RustBasis.dual
      RustBasis.rho g data R.slots.size (fun _ => limbs R) gate (fun _ => circuit F128 R) gateWeight
      bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr)
      (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ Satisfies x w).Matches prover grp) :
    EventClose
      ((keySwitchKeyFirstUpperAttempt (chk := PublicCheck.exact keySwitchS) slackBits
        (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis
        RustBasis.dual RustBasis.rho g data R.slots.size (fun _ => limbs R) gate
        (fun _ => circuit F128 R) gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO)
        (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ Satisfies
        x w).bytesLaw pre prover post)
      (keySwitchKeyFirstUpperProfileSimGameChk (chk := PublicCheck.exact keySwitchS) slackBits
        (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis
        RustBasis.dual RustBasis.rho g data R.slots.size (fun _ => limbs R) gate
        (fun _ => circuit F128 R) gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO)
        (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ x 1 pre
        (encodedPost grp post))
      (2 / 10 ^ 30 + 1 / 2 ^ 152 + 1 / 2 ^ 152) := by
  apply keySwitchKey_firstUpperEnc_publication_exact_lanePads_finite_security_of_relation
    plainOpeningEntries WorkChainLayout.short_plainOpeningEntries
  case hf₁ => exact hf₁
  case hf₂ => exact hf₂
  case hf₃ => exact hf₃
  case hR => exact hR
  case facts => exact facts
  case hw => exact hw
  case hpre => exact hpre
  case hpost => exact hpost
  case hQ₁ => exact hQ₁
  case hQ₃ => exact hQ₃
  case hmatch => exact hmatch

end RelationFirstUpper

/-! ## From the satisfaction predicate of the specification -/

section SatisfiesFirstUpper

variable (enc : PlainOpening → List Transcript.Entry)
  (henc : ∀ o, Short (enc o))

variable {Stmt Wit : Type} (slackBits : ℕ) (fq2 : Block → Fp64.Fq2) (g : F128ˣ)

include henc in
/-- **One key switch authorization publication by a byte prover, in the order of the Rust, from
the satisfaction predicate of the specification: the observer's law is within
`2601 / 10 ^ 4 + 1 / 2 ^ 152 + 1 / 2 ^ 152` of the simulator.** It is
`keySwitchKey_firstUpperEnc_publication_finite_security_of_relation` with `Spec.Satisfies .ks s e`
on the bytes of the pair for `Satisfies`, the bits of the packed grid for `data`, and the
public cells of the instance for `pub`, and the gate `RelationModel.gate`. `Holds` is derived
by `RelationModel.holds_of_satisfies`, both halves from the checks of the specification. The
games are `keySwitchKeyFirstUpperEncProfileRealGameChk` and
`keySwitchKeyFirstUpperEncProfileSimGameChk` at the pruned check: the message absorbed before the
search, the round challenge of the Pallas gate read from 16 bytes. The constants are those of
`keySwitchKey_publication_finite_security_of_satisfies`.

**This is the publication theorem whose model transcript is the measured shape `first-upper`.**
The layout of its games is `keyFirstChains` at `keySwitchKeyUpperSites` with no header sample;
evaluated at empty headers and the framers `oneString` it is the shape that
`hinoki-check layout` aligns with captures of the Rust prover
(`LayoutReplay.ksFirstUpper_layout`, `ZK/notes/layout-replay.md`). The pinned statement
`keySwitchKey_publication_finite_security_of_satisfies` is at the shape `pinned`, which differs
from the KS capture of the note in the order of message and search (673 strings) and in the 11
round challenges of the Pallas gate.

**`Matches` is still false for a byte prover that follows the Rust**, by reading both sources and
not by a theorem: it asks for the bytes of the model's proof on every table on which the model
attempt succeeds, and where the two transcripts hash other strings the challenges differ. Of the
listed differences (`ZK/notes/message-before-search.md`), the order of message and search and the
challenge of 16 bytes are removed in these games. Six stay, and five of them at
`rustOpeningEntries` against the Rust before #1511 (and five at `rustRowsOpeningEntries`
against the Rust at `2e9acf38a`):

* prime sampling: the Rust samples primes in a loop that tests each candidate and absorbs the
  accepted ones, the model takes three samples without a test;
* the context sample: the Rust takes a fresh sample of 32 bytes after trace packing for the
  context of the opening, the model reuses a block of trace packing;
* the framing of the first opening, unless `enc` is `rustOpeningEntries`: the Rust before #1511
  absorbed the opened rows as one string and the siblings as another, which is
  `rustOpeningEntries`, and `plainOpeningEntries` has one string for each element. At
  `2e9acf38a` the Rust absorbs the rows alone, `rustRowsOpeningEntries`;
* the digest of the reduction transcript: the Rust absorbs it at the head of the transcript of
  the ring switch. In the model that place is the header after the root of the chain, the
  parameter `hdr` (here `capHdr hdr`), a function of the chain, the messages and the blocks;
  the digest is a value of the hash, so no header of the model is that string;
* Fp64 sampling: the Rust samples by rejection, the model decodes one sample, and the two differ
  on a table with a rejection alone;
* the absorbs that are not messages of the prover (labels, headers, values that the verifier
  computes): a framer can express them, the framers and the headers are parameters here, and
  none that gives the strings of the Rust is written.

The caps of the searches are of the model alone: on a table where a search is at its cap the
model attempt fails, and `Matches` asks nothing there.

**What the layout measurement supports, and what it does not.** The shape of these games is measured
at two entries: at `plainOpeningEntries` it is the instance `first-upper` of the layout replay, and
at `rustOpeningEntries`, where this statement is
`keySwitchKey_rustOpening_publication_finite_security_of_satisfies`, the instance `rust-opening`
(`LayoutReplay.rustOpeningShape`). That `rustOpeningShape` is the shape of the games at
`rustOpeningEntries` is by reading: its layout is that of `first-upper`, and the lines of its first
opening are written from `rustOpeningEntries` by the replay; no lemma relates the shape to a game.
On the KS capture of the note (a second capture of KS gives the same rows), every fixed token of
either shape outside the first opening has an event of the run of the same kind and length, in
order: 1185 tokens, 8 of them matched by their bytes. 24 events of the run have no token, 23 samples
of prime sampling and the context sample. At `first-upper` 2 tokens of the first opening have no
event. At `rust-opening` the first opening is matched too, as one string of a multiple of 16 bytes
and one of a multiple of 32; the numbers of rows and of siblings in them are not compared. So on
that run the strings absorbed before a search fall where this model sends its message, a round
challenge of the gate is a sample of 16 bytes, and outside the listed differences a comparison of
kinds and lengths finds no other. The measurement does not support `Matches`. It is a run of a
compiled function on captures, and no theorem. It compares kinds and lengths, and bytes for the
first root and for the string in the role of the context alone. 763 of the 1972 events of the prover
at `first-upper` and 761 at `rust-opening` (39 %) fall in places that the model leaves free and are
not compared at all: the digest and the absorbs that are not messages are among them, and the list
of differences is not known to be complete. It says nothing of the law of a sample, of a table other
than that of the run, or of the bytes of the proof. With the framers `LayoutReplay.ksCuts₁`,
`ksCuts₂`, `ksCuts₃` and headers of the lengths of `LayoutReplay.ksStrings` the shape is the
instance `rust`, which has no place: every event of the run outside prime sampling and the context
sample is then compared by kind and length, with lengths that are themselves read from captures
(`ComposedRustStrings.lean`).

The hypotheses are: `hR`, that `Spec.checkRelation` returned `R` for the sections; `hplain`,
that `R` has no bit product and no selection; `hw`, that the pair satisfies the specification;
the short framers; the observer's query budgets; and `Matches`. `hR` is proved for the sections
of no key, and the sections are parameters: nothing says they are those of the pinned key.

A reader may conclude: a byte prover that publishes the proof of the designed prover of these
games, with the pruned check, on every table on which that prover publishes, is within this
bound of a simulator that reads the statement alone, for a relation record that the checker of
the specification accepts and a pair that satisfies the specification. Nothing else. The first
term `2601 / 10 ^ 4` is the model's bound on an attempt that publishes nothing and makes the
bound weak; `keySwitchKey_firstUpperEnc_publication_exact_lanePads_finite_security_of_satisfies`
has `2 / 10 ^ 30` in its place. This is a statement about the model; it says nothing about the
Rust prover. Nothing on soundness.

This is the statement of `keySwitchKey_firstUpper_publication_finite_security_of_satisfies` for any
entries `enc` that the first opening adds to the transcript: a function of the opening without its
salts whose strings are short (`henc`).
`keySwitchKey_firstUpper_publication_finite_security_of_satisfies` is the case
`plainOpeningEntries`, one string for each field element and each sibling; `rustOpeningEntries` is
the framing of the Rust before #1511, the opened rows as one string and then the siblings as one;
`rustRowsOpeningEntries`, the rows alone, is that of the Rust at `2e9acf38a`. The statement says
nothing of which entries the prover of the Rust absorbs. -/
theorem keySwitchKey_firstUpperEnc_publication_finite_security_of_satisfies
    (inst : Stmt → ByteArray) (inputs grid values : Wit → ByteArray)
    (gateWeight : Ctx Stmt (Unit × (Fin Geometry.keySwitch.pins → F128))
      (Fin Geometry.keySwitch.pins → F128) →
      List F128 → ℕ → F128)
    (bindWeight : Ctx Stmt (Unit × (Fin Geometry.keySwitch.pins → F128))
      (Fin Geometry.keySwitch.pins → F128) →
      List (Event (Profile.keySwitchKey slackBits) PallasBaseField Fp64.Fq2) → ℕ → F128)
    (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 13 + 2 ^ 13)) → List Digest)
    (ser serO : RoundMsg (Fin Geometry.keySwitch.pins → F128)
      (Chunk (sorts PallasBaseField Fp64.Fq2)) F128 → List UInt8)
    (stmt head : List (List UInt8))
    (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
    (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
    (f₁ f₂ f₃ : Framer) (hf₁ : f₁.Short) (hf₂ : f₂.Short) (hf₃ : f₃.Short)
    {s : Spec.Sections} {e : Spec.Expansion} {R : Spec.Relation}
    (hR : Spec.checkRelation .ks s e = .ok R)
    (hplain : R.plain = true)
    {x : Stmt} {w : Wit} (hw : ksSatisfies s e inst inputs grid values x w)
    {Aux γ : Type} {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option ByteArray → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64)
    (grp : Grouping)
    (prover : (keySwitchKeyFirstUpperEncAttempt enc (chk := PublicCheck.pruned keySwitchS) slackBits
      (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis RustBasis.dual
      RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R)
      (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R)
      gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
      (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃
      (ksSatisfies s e inst inputs grid values) x w).Ω →
      Digest → Blake2sComp (Option ByteArray))
    (hmatch : (keySwitchKeyFirstUpperEncAttempt enc (chk := PublicCheck.pruned keySwitchS) slackBits
      (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis RustBasis.dual
      RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R)
      (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R)
      gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
      (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃
      (ksSatisfies s e inst inputs grid values) x w).Matches prover grp) :
    EventClose
      ((keySwitchKeyFirstUpperEncAttempt enc (chk := PublicCheck.pruned keySwitchS) slackBits
        (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis
        RustBasis.dual RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R)
        (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R)
        gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
        (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃
        (ksSatisfies s e inst inputs grid values) x w).bytesLaw pre prover post)
      (keySwitchKeyFirstUpperEncProfileSimGameChk enc (chk := PublicCheck.pruned keySwitchS)
          slackBits
        (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis
        RustBasis.dual RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R)
        (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R)
        gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
        (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ x 1 pre (encodedPost grp post))
      (2601 / 10 ^ 4 + 1 / 2 ^ 152 + 1 / 2 ^ 152) :=
  keySwitchKey_firstUpperEnc_publication_finite_security_of_relation enc henc slackBits fq2 g
      (gridData grid)
    (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) gateWeight bindWeight paths₁
    paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃
    (Satisfies := ksSatisfies s e inst inputs grid values) hf₁ hf₂ hf₃ hR
    (keySwitchKeyRelationFacts_of_holds (Satisfies := ksSatisfies s e inst inputs grid values)
      (data := gridData grid) (ksPublic R inst) hplain (Spec.checkRelation_eq_ok.mp hR).2
      (fun _ _ h => holds_of_satisfies (Spec.checkRelation_eq_ok.mp hR).1 hplain h))
    hw hpre hpost hQ₁ hQ₃ grp prover hmatch

/-- **One key switch authorization publication by a byte prover, in the order of the Rust, from
the satisfaction predicate of the specification: the observer's law is within
`2601 / 10 ^ 4 + 1 / 2 ^ 152 + 1 / 2 ^ 152` of the simulator.** It is
`keySwitchKey_firstUpper_publication_finite_security_of_relation` with `Spec.Satisfies .ks s e`
on the bytes of the pair for `Satisfies`, the bits of the packed grid for `data`, and the
public cells of the instance for `pub`, and the gate `RelationModel.gate`. `Holds` is derived
by `RelationModel.holds_of_satisfies`, both halves from the checks of the specification. The
games are `keySwitchKeyFirstUpperProfileRealGameChk` and
`keySwitchKeyFirstUpperProfileSimGameChk` at the pruned check: the message absorbed before the
search, the round challenge of the Pallas gate read from 16 bytes. The constants are those of
`keySwitchKey_publication_finite_security_of_satisfies`.

**This is the publication theorem whose model transcript is the measured shape `first-upper`.**
The layout of its games is `keyFirstChains` at `keySwitchKeyUpperSites` with no header sample;
evaluated at empty headers and the framers `oneString` it is the shape that
`hinoki-check layout` aligns with captures of the Rust prover
(`LayoutReplay.ksFirstUpper_layout`, `ZK/notes/layout-replay.md`). The pinned statement
`keySwitchKey_publication_finite_security_of_satisfies` is at the shape `pinned`, which differs
from the KS capture of the note in the order of message and search (673 strings) and in the 11
round challenges of the Pallas gate.

**`Matches` is still false for a byte prover that follows the Rust**, by reading both sources
and not by a theorem: it asks for the bytes of the model's proof on every table on which the
model attempt succeeds, and where the two transcripts hash other strings the challenges differ.
Of the listed differences (`ZK/notes/message-before-search.md`), the order of message and search
and the challenge of 16 bytes are removed in these games. Six stay:

* prime sampling: the Rust samples primes in a loop that tests each candidate and absorbs the
  accepted ones, the model takes three samples without a test;
* the context sample: the Rust takes a fresh sample of 32 bytes after trace packing for the
  context of the opening, the model reuses a block of trace packing;
* the framing of the first opening: the Rust absorbs the opened rows as one string and the
  siblings as another, the model one string for each element;
* the digest of the reduction transcript: the Rust absorbs it at the head of the transcript of
  the ring switch. In the model that place is the header after the root of the chain, the
  parameter `hdr` (here `capHdr hdr`), a function of the chain, the messages and the blocks;
  the digest is a value of the hash, so no header of the model is that string;
* Fp64 sampling: the Rust samples by rejection, the model decodes one sample, and the two differ
  on a table with a rejection alone;
* the absorbs that are not messages of the prover (labels, headers, values that the verifier
  computes): a framer can express them, the framers and the headers are parameters here, and
  none that gives the strings of the Rust is written.

The caps of the searches are of the model alone: on a table where a search is at its cap the
model attempt fails, and `Matches` asks nothing there.

**What the layout measurement supports, and what it does not.** On the KS capture of the note (a
second capture of KS gives the same rows), every fixed token of this shape outside the first
opening has an event of the run of the same kind and length, in order: 1185 tokens, 8 of them
matched by their bytes. 24 events of the run have no token, 23 samples of prime sampling and the
context sample, and 2 tokens of the first opening have no event. So on that run the strings
absorbed before a search fall where this model sends its message, a round challenge of the gate
is a sample of 16 bytes, and outside the listed differences a comparison of kinds and lengths
finds no other. The measurement does not support `Matches`. It is a run of a compiled function
on captures, and no theorem. It compares kinds and lengths, and bytes for the first root and for
the string in the role of the context alone. 763 of the 1972 events of the prover (39 %) fall in
places that the model leaves free and are not compared at all: the digest and the absorbs that
are not messages are among them, and the list of differences is not known to be complete. It
says nothing of the law of a sample, of a table other than that of the run, or of the bytes of
the proof.

The hypotheses are: `hR`, that `Spec.checkRelation` returned `R` for the sections; `hplain`,
that `R` has no bit product and no selection; `hw`, that the pair satisfies the specification;
the short framers; the observer's query budgets; and `Matches`. `hR` is proved for the sections
of no key, and the sections are parameters: nothing says they are those of the pinned key.

A reader may conclude: a byte prover that publishes the proof of the designed prover of these
games, with the pruned check, on every table on which that prover publishes, is within this
bound of a simulator that reads the statement alone, for a relation record that the checker of
the specification accepts and a pair that satisfies the specification. Nothing else. The first
term `2601 / 10 ^ 4` is the model's bound on an attempt that publishes nothing and makes the
bound weak; `keySwitchKey_firstUpper_publication_exact_lanePads_finite_security_of_satisfies`
has `2 / 10 ^ 30` in its place. This is a statement about the model; it says nothing about the
Rust prover. Nothing on soundness. -/
theorem keySwitchKey_firstUpper_publication_finite_security_of_satisfies
    (inst : Stmt → ByteArray) (inputs grid values : Wit → ByteArray)
    (gateWeight : Ctx Stmt (Unit × (Fin Geometry.keySwitch.pins → F128))
      (Fin Geometry.keySwitch.pins → F128) →
      List F128 → ℕ → F128)
    (bindWeight : Ctx Stmt (Unit × (Fin Geometry.keySwitch.pins → F128))
      (Fin Geometry.keySwitch.pins → F128) →
      List (Event (Profile.keySwitchKey slackBits) PallasBaseField Fp64.Fq2) → ℕ → F128)
    (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 13 + 2 ^ 13)) → List Digest)
    (ser serO : RoundMsg (Fin Geometry.keySwitch.pins → F128)
      (Chunk (sorts PallasBaseField Fp64.Fq2)) F128 → List UInt8)
    (stmt head : List (List UInt8))
    (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
    (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
    (f₁ f₂ f₃ : Framer) (hf₁ : f₁.Short) (hf₂ : f₂.Short) (hf₃ : f₃.Short)
    {s : Spec.Sections} {e : Spec.Expansion} {R : Spec.Relation}
    (hR : Spec.checkRelation .ks s e = .ok R)
    (hplain : R.plain = true)
    {x : Stmt} {w : Wit} (hw : ksSatisfies s e inst inputs grid values x w)
    {Aux γ : Type} {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option ByteArray → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64)
    (grp : Grouping)
    (prover : (keySwitchKeyFirstUpperAttempt (chk := PublicCheck.pruned keySwitchS) slackBits
      (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis RustBasis.dual
      RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R)
      (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R)
      gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
      (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃
      (ksSatisfies s e inst inputs grid values) x w).Ω →
      Digest → Blake2sComp (Option ByteArray))
    (hmatch : (keySwitchKeyFirstUpperAttempt (chk := PublicCheck.pruned keySwitchS) slackBits
      (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis RustBasis.dual
      RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R)
      (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R)
      gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
      (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃
      (ksSatisfies s e inst inputs grid values) x w).Matches prover grp) :
    EventClose
      ((keySwitchKeyFirstUpperAttempt (chk := PublicCheck.pruned keySwitchS) slackBits
        (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis
        RustBasis.dual RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R)
        (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R)
        gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
        (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃
        (ksSatisfies s e inst inputs grid values) x w).bytesLaw pre prover post)
      (keySwitchKeyFirstUpperProfileSimGameChk (chk := PublicCheck.pruned keySwitchS) slackBits
        (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis
        RustBasis.dual RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R)
        (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R)
        gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
        (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ x 1 pre (encodedPost grp post))
      (2601 / 10 ^ 4 + 1 / 2 ^ 152 + 1 / 2 ^ 152) := by
  apply keySwitchKey_firstUpperEnc_publication_finite_security_of_satisfies
    plainOpeningEntries WorkChainLayout.short_plainOpeningEntries
  case hf₁ => exact hf₁
  case hf₂ => exact hf₂
  case hf₃ => exact hf₃
  case hR => exact hR
  case hplain => exact hplain
  case hw => exact hw
  case hpre => exact hpre
  case hpost => exact hpost
  case hQ₁ => exact hQ₁
  case hQ₃ => exact hQ₃
  case hmatch => exact hmatch

include henc in
/-- **One key switch authorization publication by a byte prover, in the order of the Rust and
against the exact check, from the satisfaction predicate of the specification: the observer's
law is within `2 / 10 ^ 30 + 1 / 2 ^ 152 + 1 / 2 ^ 152` of the simulator.** It is
`keySwitchKey_firstUpperEnc_publication_exact_lanePads_finite_security_of_relation` with the three
instances of `keySwitchKey_firstUpperEnc_publication_finite_security_of_satisfies`, and the same
hypotheses: `hR`, `hplain`, `hw`, the short framers, the observer's query budgets and `Matches`
for the attempt of the exact check. The games are those with the message absorbed before the
search and the round challenge of the Pallas gate read from 16 bytes; the constants are those
of `keySwitchKey_publication_exact_lanePads_finite_security_of_satisfies`. The reference game
rejects an attempt only when the pads fail to cover the data, when a coin of `H0` is zero, or
when a step of the model prover stops; there is no charge for the opened positions.

**This is the publication theorem whose model transcript is the measured shape `first-upper`.**
The layout of its games is `keyFirstChains` at `keySwitchKeyUpperSites` with no header sample;
evaluated at empty headers and the framers `oneString` it is the shape that
`hinoki-check layout` aligns with captures of the Rust prover
(`LayoutReplay.ksFirstUpper_layout`, `ZK/notes/layout-replay.md`). The pinned statement
`keySwitchKey_publication_exact_lanePads_finite_security_of_satisfies` is at the shape `pinned`,
which differs from the KS capture of the note in the order of message and search (673 strings)
and in the 11 round challenges of the Pallas gate.

**`Matches` is still false for a byte prover that follows the Rust**, by reading both sources and
not by a theorem: it asks for the bytes of the model's proof on every table on which the model
attempt succeeds, and where the two transcripts hash other strings the challenges differ. Of the
listed differences (`ZK/notes/message-before-search.md`), the order of message and search and the
challenge of 16 bytes are removed in these games. Six stay, and five of them at
`rustOpeningEntries` against the Rust before #1511 (and five at `rustRowsOpeningEntries`
against the Rust at `2e9acf38a`):

* prime sampling: the Rust samples primes in a loop that tests each candidate and absorbs the
  accepted ones, the model takes three samples without a test;
* the context sample: the Rust takes a fresh sample of 32 bytes after trace packing for the
  context of the opening, the model reuses a block of trace packing;
* the framing of the first opening, unless `enc` is `rustOpeningEntries`: the Rust before #1511
  absorbed the opened rows as one string and the siblings as another, which is
  `rustOpeningEntries`, and `plainOpeningEntries` has one string for each element. At
  `2e9acf38a` the Rust absorbs the rows alone, `rustRowsOpeningEntries`;
* the digest of the reduction transcript: the Rust absorbs it at the head of the transcript of
  the ring switch. In the model that place is the header after the root of the chain, the
  parameter `hdr` (here `capHdr hdr`), a function of the chain, the messages and the blocks;
  the digest is a value of the hash, so no header of the model is that string;
* Fp64 sampling: the Rust samples by rejection, the model decodes one sample, and the two differ
  on a table with a rejection alone;
* the absorbs that are not messages of the prover (labels, headers, values that the verifier
  computes): a framer can express them, the framers and the headers are parameters here, and
  none that gives the strings of the Rust is written.

The caps of the searches are of the model alone: on a table where a search is at its cap the
model attempt fails, and `Matches` asks nothing there.

**What the layout measurement supports, and what it does not.** The shape of these games is measured
at two entries: at `plainOpeningEntries` it is the instance `first-upper` of the layout replay, and
at `rustOpeningEntries`, where this statement is
`keySwitchKey_rustOpening_publication_exact_lanePads_finite_security_of_satisfies`, the instance
`rust-opening` (`LayoutReplay.rustOpeningShape`). That `rustOpeningShape` is the shape of the games
at `rustOpeningEntries` is by reading: its layout is that of `first-upper`, and the lines of its
first opening are written from `rustOpeningEntries` by the replay; no lemma relates the shape to a
game. On the KS capture of the note (a second capture of KS gives the same rows), every fixed token
of either shape outside the first opening has an event of the run of the same kind and length, in
order: 1185 tokens, 8 of them matched by their bytes. 24 events of the run have no token, 23 samples
of prime sampling and the context sample. At `first-upper` 2 tokens of the first opening have no
event. At `rust-opening` the first opening is matched too, as one string of a multiple of 16 bytes
and one of a multiple of 32; the numbers of rows and of siblings in them are not compared. So on
that run the strings absorbed before a search fall where this model sends its message, a round
challenge of the gate is a sample of 16 bytes, and outside the listed differences a comparison of
kinds and lengths finds no other. The measurement does not support `Matches`. It is a run of a
compiled function on captures, and no theorem. It compares kinds and lengths, and bytes for the
first root and for the string in the role of the context alone. 763 of the 1972 events of the prover
at `first-upper` and 761 at `rust-opening` (39 %) fall in places that the model leaves free and are
not compared at all: the digest and the absorbs that are not messages are among them, and the list
of differences is not known to be complete. It says nothing of the law of a sample, of a table other
than that of the run, or of the bytes of the proof. With the framers `LayoutReplay.ksCuts₁`,
`ksCuts₂`, `ksCuts₃` and headers of the lengths of `LayoutReplay.ksStrings` the shape is the
instance `rust`, which has no place: every event of the run outside prime sampling and the context
sample is then compared by kind and length, with lengths that are themselves read from captures
(`ComposedRustStrings.lean`).

`Matches` is for the attempt of the exact check. That check passes on every view on which the
pruned test passes and possibly on more (`PublicCheck.chk_le_exact`), so `Matches` asks for
byte agreement on more oracle tables. The exact check is a classical decision, so the
reference game and the simulator are laws, not programs; the Rust has no rank check. `hR` is
proved for the sections of no key, and the sections are parameters: nothing says they are
those of the pinned key.

A reader may conclude: a byte prover that publishes the proof of the designed prover of these
games, with the exact check, on every table on which that prover publishes, is within this
bound of a simulator that reads the statement alone, for a relation record that the checker of
the specification accepts and a pair that satisfies the specification. Nothing else. This is a
statement about the model; it says nothing about the Rust prover. Nothing on soundness.

This is the statement of
`keySwitchKey_firstUpper_publication_exact_lanePads_finite_security_of_satisfies` for any entries
`enc` that the first opening adds to the transcript: a function of the opening without its salts
whose strings are short (`henc`).
`keySwitchKey_firstUpper_publication_exact_lanePads_finite_security_of_satisfies` is the case
`plainOpeningEntries`, one string for each field element and each sibling; `rustOpeningEntries` is
the framing of the Rust before #1511, the opened rows as one string and then the siblings as one;
`rustRowsOpeningEntries`, the rows alone, is that of the Rust at `2e9acf38a`. The statement says
nothing of which entries the prover of the Rust absorbs. -/
theorem keySwitchKey_firstUpperEnc_publication_exact_lanePads_finite_security_of_satisfies
    (inst : Stmt → ByteArray) (inputs grid values : Wit → ByteArray)
    (gateWeight : Ctx Stmt (Unit × (Fin Geometry.keySwitch.pins → F128))
      (Fin Geometry.keySwitch.pins → F128) →
      List F128 → ℕ → F128)
    (bindWeight : Ctx Stmt (Unit × (Fin Geometry.keySwitch.pins → F128))
      (Fin Geometry.keySwitch.pins → F128) →
      List (Event (Profile.keySwitchKey slackBits) PallasBaseField Fp64.Fq2) → ℕ → F128)
    (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 13 + 2 ^ 13)) → List Digest)
    (ser serO : RoundMsg (Fin Geometry.keySwitch.pins → F128)
      (Chunk (sorts PallasBaseField Fp64.Fq2)) F128 → List UInt8)
    (stmt head : List (List UInt8))
    (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
    (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
    (f₁ f₂ f₃ : Framer) (hf₁ : f₁.Short) (hf₂ : f₂.Short) (hf₃ : f₃.Short)
    {s : Spec.Sections} {e : Spec.Expansion} {R : Spec.Relation}
    (hR : Spec.checkRelation .ks s e = .ok R)
    (hplain : R.plain = true)
    {x : Stmt} {w : Wit} (hw : ksSatisfies s e inst inputs grid values x w)
    {Aux γ : Type} {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option ByteArray → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64)
    (grp : Grouping)
    (prover : (keySwitchKeyFirstUpperEncAttempt enc (chk := PublicCheck.exact keySwitchS) slackBits
      (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis RustBasis.dual
      RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R)
      (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R)
      gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
      (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃
      (ksSatisfies s e inst inputs grid values) x w).Ω →
      Digest → Blake2sComp (Option ByteArray))
    (hmatch : (keySwitchKeyFirstUpperEncAttempt enc (chk := PublicCheck.exact keySwitchS) slackBits
      (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis RustBasis.dual
      RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R)
      (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R)
      gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
      (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃
      (ksSatisfies s e inst inputs grid values) x w).Matches prover grp) :
    EventClose
      ((keySwitchKeyFirstUpperEncAttempt enc (chk := PublicCheck.exact keySwitchS) slackBits
        (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis
        RustBasis.dual RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R)
        (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R)
        gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
        (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃
        (ksSatisfies s e inst inputs grid values) x w).bytesLaw pre prover post)
      (keySwitchKeyFirstUpperEncProfileSimGameChk enc (chk := PublicCheck.exact keySwitchS)
          slackBits
        (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis
        RustBasis.dual RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R)
        (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R)
        gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
        (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ x 1 pre (encodedPost grp post))
      (2 / 10 ^ 30 + 1 / 2 ^ 152 + 1 / 2 ^ 152) :=
  keySwitchKey_firstUpperEnc_publication_exact_lanePads_finite_security_of_relation enc henc
      slackBits fq2 g
    (gridData grid) (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) gateWeight
    bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃
    (Satisfies := ksSatisfies s e inst inputs grid values) hf₁ hf₂ hf₃ hR
    (keySwitchKeyRelationFacts_of_holds (Satisfies := ksSatisfies s e inst inputs grid values)
      (data := gridData grid) (ksPublic R inst) hplain (Spec.checkRelation_eq_ok.mp hR).2
      (fun _ _ h => holds_of_satisfies (Spec.checkRelation_eq_ok.mp hR).1 hplain h))
    hw hpre hpost hQ₁ hQ₃ grp prover hmatch

/-- **One key switch authorization publication by a byte prover, in the order of the Rust and
against the exact check, from the satisfaction predicate of the specification: the observer's
law is within `2 / 10 ^ 30 + 1 / 2 ^ 152 + 1 / 2 ^ 152` of the simulator.** It is
`keySwitchKey_firstUpper_publication_exact_lanePads_finite_security_of_relation` with the three
instances of `keySwitchKey_firstUpper_publication_finite_security_of_satisfies`, and the same
hypotheses: `hR`, `hplain`, `hw`, the short framers, the observer's query budgets and `Matches`
for the attempt of the exact check. The games are those with the message absorbed before the
search and the round challenge of the Pallas gate read from 16 bytes; the constants are those
of `keySwitchKey_publication_exact_lanePads_finite_security_of_satisfies`. The reference game
rejects an attempt only when the pads fail to cover the data, when a coin of `H0` is zero, or
when a step of the model prover stops; there is no charge for the opened positions.

**This is the publication theorem whose model transcript is the measured shape `first-upper`.**
The layout of its games is `keyFirstChains` at `keySwitchKeyUpperSites` with no header sample;
evaluated at empty headers and the framers `oneString` it is the shape that
`hinoki-check layout` aligns with captures of the Rust prover
(`LayoutReplay.ksFirstUpper_layout`, `ZK/notes/layout-replay.md`). The pinned statement
`keySwitchKey_publication_exact_lanePads_finite_security_of_satisfies` is at the shape `pinned`,
which differs from the KS capture of the note in the order of message and search (673 strings)
and in the 11 round challenges of the Pallas gate.

**`Matches` is still false for a byte prover that follows the Rust**, by reading both sources
and not by a theorem: it asks for the bytes of the model's proof on every table on which the
model attempt succeeds, and where the two transcripts hash other strings the challenges differ.
Of the listed differences (`ZK/notes/message-before-search.md`), the order of message and search
and the challenge of 16 bytes are removed in these games. Six stay:

* prime sampling: the Rust samples primes in a loop that tests each candidate and absorbs the
  accepted ones, the model takes three samples without a test;
* the context sample: the Rust takes a fresh sample of 32 bytes after trace packing for the
  context of the opening, the model reuses a block of trace packing;
* the framing of the first opening: the Rust absorbs the opened rows as one string and the
  siblings as another, the model one string for each element;
* the digest of the reduction transcript: the Rust absorbs it at the head of the transcript of
  the ring switch. In the model that place is the header after the root of the chain, the
  parameter `hdr` (here `capHdr hdr`), a function of the chain, the messages and the blocks;
  the digest is a value of the hash, so no header of the model is that string;
* Fp64 sampling: the Rust samples by rejection, the model decodes one sample, and the two differ
  on a table with a rejection alone;
* the absorbs that are not messages of the prover (labels, headers, values that the verifier
  computes): a framer can express them, the framers and the headers are parameters here, and
  none that gives the strings of the Rust is written.

The caps of the searches are of the model alone: on a table where a search is at its cap the
model attempt fails, and `Matches` asks nothing there.

**What the layout measurement supports, and what it does not.** On the KS capture of the note (a
second capture of KS gives the same rows), every fixed token of this shape outside the first
opening has an event of the run of the same kind and length, in order: 1185 tokens, 8 of them
matched by their bytes. 24 events of the run have no token, 23 samples of prime sampling and the
context sample, and 2 tokens of the first opening have no event. So on that run the strings
absorbed before a search fall where this model sends its message, a round challenge of the gate
is a sample of 16 bytes, and outside the listed differences a comparison of kinds and lengths
finds no other. The measurement does not support `Matches`. It is a run of a compiled function
on captures, and no theorem. It compares kinds and lengths, and bytes for the first root and for
the string in the role of the context alone. 763 of the 1972 events of the prover (39 %) fall in
places that the model leaves free and are not compared at all: the digest and the absorbs that
are not messages are among them, and the list of differences is not known to be complete. It
says nothing of the law of a sample, of a table other than that of the run, or of the bytes of
the proof.

`Matches` is for the attempt of the exact check. That check passes on every view on which the
pruned test passes and possibly on more (`PublicCheck.chk_le_exact`), so `Matches` asks for
byte agreement on more oracle tables. The exact check is a classical decision, so the
reference game and the simulator are laws, not programs; the Rust has no rank check. `hR` is
proved for the sections of no key, and the sections are parameters: nothing says they are
those of the pinned key.

A reader may conclude: a byte prover that publishes the proof of the designed prover of these
games, with the exact check, on every table on which that prover publishes, is within this
bound of a simulator that reads the statement alone, for a relation record that the checker of
the specification accepts and a pair that satisfies the specification. Nothing else. This is a
statement about the model; it says nothing about the Rust prover. Nothing on soundness. -/
theorem keySwitchKey_firstUpper_publication_exact_lanePads_finite_security_of_satisfies
    (inst : Stmt → ByteArray) (inputs grid values : Wit → ByteArray)
    (gateWeight : Ctx Stmt (Unit × (Fin Geometry.keySwitch.pins → F128))
      (Fin Geometry.keySwitch.pins → F128) →
      List F128 → ℕ → F128)
    (bindWeight : Ctx Stmt (Unit × (Fin Geometry.keySwitch.pins → F128))
      (Fin Geometry.keySwitch.pins → F128) →
      List (Event (Profile.keySwitchKey slackBits) PallasBaseField Fp64.Fq2) → ℕ → F128)
    (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 13 + 2 ^ 13)) → List Digest)
    (ser serO : RoundMsg (Fin Geometry.keySwitch.pins → F128)
      (Chunk (sorts PallasBaseField Fp64.Fq2)) F128 → List UInt8)
    (stmt head : List (List UInt8))
    (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
    (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
    (f₁ f₂ f₃ : Framer) (hf₁ : f₁.Short) (hf₂ : f₂.Short) (hf₃ : f₃.Short)
    {s : Spec.Sections} {e : Spec.Expansion} {R : Spec.Relation}
    (hR : Spec.checkRelation .ks s e = .ok R)
    (hplain : R.plain = true)
    {x : Stmt} {w : Wit} (hw : ksSatisfies s e inst inputs grid values x w)
    {Aux γ : Type} {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option ByteArray → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64)
    (grp : Grouping)
    (prover : (keySwitchKeyFirstUpperAttempt (chk := PublicCheck.exact keySwitchS) slackBits
      (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis RustBasis.dual
      RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R)
      (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R)
      gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
      (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃
      (ksSatisfies s e inst inputs grid values) x w).Ω →
      Digest → Blake2sComp (Option ByteArray))
    (hmatch : (keySwitchKeyFirstUpperAttempt (chk := PublicCheck.exact keySwitchS) slackBits
      (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis RustBasis.dual
      RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R)
      (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R)
      gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
      (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃
      (ksSatisfies s e inst inputs grid values) x w).Matches prover grp) :
    EventClose
      ((keySwitchKeyFirstUpperAttempt (chk := PublicCheck.exact keySwitchS) slackBits
        (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis
        RustBasis.dual RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R)
        (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R)
        gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
        (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃
        (ksSatisfies s e inst inputs grid values) x w).bytesLaw pre prover post)
      (keySwitchKeyFirstUpperProfileSimGameChk (chk := PublicCheck.exact keySwitchS) slackBits
        (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis
        RustBasis.dual RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R)
        (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R)
        gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
        (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ x 1 pre (encodedPost grp post))
      (2 / 10 ^ 30 + 1 / 2 ^ 152 + 1 / 2 ^ 152) := by
  apply keySwitchKey_firstUpperEnc_publication_exact_lanePads_finite_security_of_satisfies
    plainOpeningEntries WorkChainLayout.short_plainOpeningEntries
  case hf₁ => exact hf₁
  case hf₂ => exact hf₂
  case hf₃ => exact hf₃
  case hR => exact hR
  case hplain => exact hplain
  case hw => exact hw
  case hpre => exact hpre
  case hpost => exact hpost
  case hQ₁ => exact hQ₁
  case hQ₃ => exact hQ₃
  case hmatch => exact hmatch

/-- **One publication at key switch authorization with the first opening framed as the Rust frames
it**, at the pruned check: `keySwitchKey_firstUpperEnc_publication_finite_security_of_satisfies` at
the entries `rustOpeningEntries`, the opened rows as one string and then the siblings as one
(`pcs/beep/mod.rs:1001` and `:1607` at common `2b8f971e4`, before upstream #1511; at `2e9acf38a` the
siblings are not absorbed, and the statements at the rows alone are
`keySwitchKey_rustRowsContext_publication_…`). The games, the hypotheses and the bound are those of
that statement at these entries, and its hypothesis `henc` is
`WorkChainLayout.short_rustOpeningEntries`. The docstring of that statement has the hypotheses and
what the layout measurement supports.

**`Matches` is still false for a byte prover that follows the Rust**, by reading both sources and
not by a theorem. At these entries five of the listed differences remain: prime sampling, the
context sample, the digest of the reduction transcript handed to the ring switch, Fp64 sampling, and
the absorbs that are not messages of the prover (the framers and the headers are parameters here,
and none that gives the strings of the Rust is written). The caps of the searches are of the model
alone.

A reader may conclude: a byte prover that publishes the proof of the designed prover of these games,
with the pruned check, on every table on which that prover publishes, is within this bound of a
simulator that reads the statement alone, for a relation record that the checker of the
specification accepts and a pair that satisfies the specification, when the first opening adds
`rustOpeningEntries` to the transcript. Nothing else. The first term `2601 / 10 ^ 4` is the model's
bound on an attempt that publishes nothing and makes the bound weak;
`keySwitchKey_rustOpening_publication_exact_lanePads_finite_security_of_satisfies` has `2 / 10 ^ 30`
in its place. That the prover of the Rust absorbs these entries is read from its source and is no
theorem; `rustOpeningEntries` cuts a string at `2 ^ 64 - 1` bytes, and the Rust has no such cut.
This is a statement about the model; it says nothing about the Rust prover. Nothing on soundness. -/
theorem keySwitchKey_rustOpening_publication_finite_security_of_satisfies
    (inst : Stmt → ByteArray) (inputs grid values : Wit → ByteArray)
    (gateWeight : Ctx Stmt (Unit × (Fin Geometry.keySwitch.pins → F128))
      (Fin Geometry.keySwitch.pins → F128) →
      List F128 → ℕ → F128)
    (bindWeight : Ctx Stmt (Unit × (Fin Geometry.keySwitch.pins → F128))
      (Fin Geometry.keySwitch.pins → F128) →
      List (Event (Profile.keySwitchKey slackBits) PallasBaseField Fp64.Fq2) → ℕ → F128)
    (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 13 + 2 ^ 13)) → List Digest)
    (ser serO : RoundMsg (Fin Geometry.keySwitch.pins → F128)
      (Chunk (sorts PallasBaseField Fp64.Fq2)) F128 → List UInt8)
    (stmt head : List (List UInt8))
    (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
    (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
    (f₁ f₂ f₃ : Framer) (hf₁ : f₁.Short) (hf₂ : f₂.Short) (hf₃ : f₃.Short)
    {s : Spec.Sections} {e : Spec.Expansion} {R : Spec.Relation}
    (hR : Spec.checkRelation .ks s e = .ok R)
    (hplain : R.plain = true)
    {x : Stmt} {w : Wit} (hw : ksSatisfies s e inst inputs grid values x w)
    {Aux γ : Type} {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option ByteArray → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64)
    (grp : Grouping)
    (prover : (keySwitchKeyFirstUpperEncAttempt rustOpeningEntries
      (chk := PublicCheck.pruned keySwitchS) slackBits
      (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis RustBasis.dual
      RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R)
      (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R)
      gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
      (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃
      (ksSatisfies s e inst inputs grid values) x w).Ω →
      Digest → Blake2sComp (Option ByteArray))
    (hmatch : (keySwitchKeyFirstUpperEncAttempt rustOpeningEntries
      (chk := PublicCheck.pruned keySwitchS) slackBits
      (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis RustBasis.dual
      RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R)
      (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R)
      gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
      (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃
      (ksSatisfies s e inst inputs grid values) x w).Matches prover grp) :
    EventClose
      ((keySwitchKeyFirstUpperEncAttempt rustOpeningEntries
        (chk := PublicCheck.pruned keySwitchS) slackBits
        (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis
        RustBasis.dual RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R)
        (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R)
        gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
        (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃
        (ksSatisfies s e inst inputs grid values) x w).bytesLaw pre prover post)
      (keySwitchKeyFirstUpperEncProfileSimGameChk rustOpeningEntries
        (chk := PublicCheck.pruned keySwitchS)
          slackBits
        (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis
        RustBasis.dual RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R)
        (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R)
        gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
        (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ x 1 pre (encodedPost grp post))
      (2601 / 10 ^ 4 + 1 / 2 ^ 152 + 1 / 2 ^ 152) := by
  apply keySwitchKey_firstUpperEnc_publication_finite_security_of_satisfies
    rustOpeningEntries WorkChainLayout.short_rustOpeningEntries
  case hf₁ => exact hf₁
  case hf₂ => exact hf₂
  case hf₃ => exact hf₃
  case hR => exact hR
  case hplain => exact hplain
  case hw => exact hw
  case hpre => exact hpre
  case hpost => exact hpost
  case hQ₁ => exact hQ₁
  case hQ₃ => exact hQ₃
  case hmatch => exact hmatch

/-- **One publication at key switch authorization with the first opening framed as the Rust frames
it**, at the exact check:
`keySwitchKey_firstUpperEnc_publication_exact_lanePads_finite_security_of_satisfies` at the entries
`rustOpeningEntries`, the opened rows as one string and then the siblings as one
(`pcs/beep/mod.rs:1001` and `:1607` at common `2b8f971e4`, before upstream #1511; at `2e9acf38a` the
siblings are not absorbed, and the statements at the rows alone are
`keySwitchKey_rustRowsContext_publication_…`). The games, the hypotheses and the bound are those of
that statement at these entries, and its hypothesis `henc` is
`WorkChainLayout.short_rustOpeningEntries`. The docstring of that statement has the hypotheses and
what the layout measurement supports.

**`Matches` is still false for a byte prover that follows the Rust**, by reading both sources and
not by a theorem. At these entries five of the listed differences remain: prime sampling, the
context sample, the digest of the reduction transcript handed to the ring switch, Fp64 sampling, and
the absorbs that are not messages of the prover (the framers and the headers are parameters here,
and none that gives the strings of the Rust is written). The caps of the searches are of the model
alone.

A reader may conclude: a byte prover that publishes the proof of the designed prover of these games,
with the exact check, on every table on which that prover publishes, is within this bound of a
simulator that reads the statement alone, for a relation record that the checker of the
specification accepts and a pair that satisfies the specification, when the first opening adds
`rustOpeningEntries` to the transcript. Nothing else. The first term `2 / 10 ^ 30` is the model's
bound on an attempt that publishes nothing, at the exact check. That the prover of the Rust absorbs
these entries is read from its source and is no theorem; `rustOpeningEntries` cuts a string at
`2 ^ 64 - 1` bytes, and the Rust has no such cut. This is a statement about the model; it says
nothing about the Rust prover. Nothing on soundness. -/
theorem keySwitchKey_rustOpening_publication_exact_lanePads_finite_security_of_satisfies
    (inst : Stmt → ByteArray) (inputs grid values : Wit → ByteArray)
    (gateWeight : Ctx Stmt (Unit × (Fin Geometry.keySwitch.pins → F128))
      (Fin Geometry.keySwitch.pins → F128) →
      List F128 → ℕ → F128)
    (bindWeight : Ctx Stmt (Unit × (Fin Geometry.keySwitch.pins → F128))
      (Fin Geometry.keySwitch.pins → F128) →
      List (Event (Profile.keySwitchKey slackBits) PallasBaseField Fp64.Fq2) → ℕ → F128)
    (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 13 + 2 ^ 13)) → List Digest)
    (ser serO : RoundMsg (Fin Geometry.keySwitch.pins → F128)
      (Chunk (sorts PallasBaseField Fp64.Fq2)) F128 → List UInt8)
    (stmt head : List (List UInt8))
    (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
    (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
    (f₁ f₂ f₃ : Framer) (hf₁ : f₁.Short) (hf₂ : f₂.Short) (hf₃ : f₃.Short)
    {s : Spec.Sections} {e : Spec.Expansion} {R : Spec.Relation}
    (hR : Spec.checkRelation .ks s e = .ok R)
    (hplain : R.plain = true)
    {x : Stmt} {w : Wit} (hw : ksSatisfies s e inst inputs grid values x w)
    {Aux γ : Type} {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option ByteArray → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64)
    (grp : Grouping)
    (prover : (keySwitchKeyFirstUpperEncAttempt rustOpeningEntries
      (chk := PublicCheck.exact keySwitchS) slackBits
      (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis RustBasis.dual
      RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R)
      (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R)
      gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
      (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃
      (ksSatisfies s e inst inputs grid values) x w).Ω →
      Digest → Blake2sComp (Option ByteArray))
    (hmatch : (keySwitchKeyFirstUpperEncAttempt rustOpeningEntries
      (chk := PublicCheck.exact keySwitchS) slackBits
      (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis RustBasis.dual
      RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R)
      (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R)
      gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
      (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃
      (ksSatisfies s e inst inputs grid values) x w).Matches prover grp) :
    EventClose
      ((keySwitchKeyFirstUpperEncAttempt rustOpeningEntries
        (chk := PublicCheck.exact keySwitchS) slackBits
        (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis
        RustBasis.dual RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R)
        (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R)
        gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
        (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃
        (ksSatisfies s e inst inputs grid values) x w).bytesLaw pre prover post)
      (keySwitchKeyFirstUpperEncProfileSimGameChk rustOpeningEntries
        (chk := PublicCheck.exact keySwitchS)
          slackBits
        (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis
        RustBasis.dual RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R)
        (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R)
        gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
        (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ x 1 pre (encodedPost grp post))
      (2 / 10 ^ 30 + 1 / 2 ^ 152 + 1 / 2 ^ 152) := by
  apply keySwitchKey_firstUpperEnc_publication_exact_lanePads_finite_security_of_satisfies
    rustOpeningEntries WorkChainLayout.short_rustOpeningEntries
  case hf₁ => exact hf₁
  case hf₂ => exact hf₂
  case hf₃ => exact hf₃
  case hR => exact hR
  case hplain => exact hplain
  case hw => exact hw
  case hpre => exact hpre
  case hpost => exact hpost
  case hQ₁ => exact hQ₁
  case hQ₃ => exact hQ₃
  case hmatch => exact hmatch

end SatisfiesFirstUpper

end PQZcash.Hinoki.TraceRefinement.Internal.Fixed
