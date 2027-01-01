module
public import PQZcash.Hinoki.TraceRefinement.Internal.ComposedSatisfies
public import PQZcash.Hinoki.ZK.KeyRomFirstUpper

@[expose] public section

/-!
# Zero knowledge at key switch authorization in the order of the Rust, from the specification

`ComposedSatisfies.lean` states one publication by a byte prover at key switch authorization
with the circuit side taken from the specification: `Spec.checkRelation` returned a relation
record `R`, `R.plain`, and `Spec.Satisfies` for the pair (`ksSatisfies`). Its games are those
of the pinned endpoints: the decoder `rustDecoder`, the layout `keyWorkChains`, the message
sent at the `coin` step.

This file takes the circuit side in the same way, word for word, and states **the
zero-knowledge term alone** for the games of `KeyRomFirstUpper.lean`: the message absorbed
before the search and the round challenge of the Pallas gate read from 16 bytes.

## Result

* `keySwitchKey_firstUpper_profile_rom_chk_finite_security_of_satisfies`: the real game and the
  simulated game of the designed prover are within `1 / 2 ^ 152`, for at most `2 ^ 10`
  attempts. It is `keySwitchKey_firstUpper_profile_rom_chk_finite_security` at the fixed
  choices of `ReleaseInstances.lean` (the header `unitReading`, `Why := Unit`, serializers and
  header items cut by `cap`), at the basis of the Rust, and at the slots, limbs, gate and
  binary circuit of `R`.

## This is not the publication statement

`keySwitchKey_publication_finite_security_of_satisfies` is built from three ingredients
(`Release.lean`, `Composed.lean`). This file has the first. The second exists for these games
and is not used here; the third does not exist.

1. **Zero knowledge of the model games** (`keySwitchKey_profile_rom_finite_security` at one
   attempt). Stated here, in the order of the Rust, for up to `2 ^ 10` attempts.
2. **The bound on an attempt that publishes nothing** (`keySwitchKey_profile_exhaustion_prob_le`
   at one attempt, the term `2601 / 10 ^ 4` and one of the two terms `1 / 2 ^ 152`). Not stated
   here. For the games of this file it is
   `Recovery.keySwitchKey_firstUpper_profile_exhaustion_prob_le`
   (`ZK/KeyRomFirstUpperComplete.lean`), with the same constant, for the pruned check and with
   the facts on the compiled circuit as hypotheses. It is not yet stated with the circuit side
   from the specification, and no statement combines it with the first ingredient.
3. **A byte prover that agrees with the model attempt** (`SeededAttempt`, `Matches`,
   `SeededAttempt.agrees`, and the encoding `encodedPost` of the proof under a grouping). Not
   stated here. The real game below is the game of the model, and its observer is given the
   proof of the model, a `Blake2sPlainProof₃`, not bytes. No `SeededAttempt` is built for the
   games of `KeyRomFirstUpper.lean`.

So the statement compares two games of the model. Without ingredients 2 and 3 together it is
not a bound for a byte prover that agrees with the model only when the model attempt
succeeds, which is what `Matches` gives.

## Only key switch authorization

At IronwoodJoinSplit with two inputs the circuit side is taken from the specification too, for
the games of the pinned endpoints (`ComposedSatisfiesJs2.lean`, with the gate `gateExtra`).
The statement of that profile in the order of the Rust
(`joinSplit2_firstUpper_profile_rom_chk_finite_security`, `KeyRomFirstUpperProfiles.lean`) is
not stated with that circuit side, here or elsewhere: its facts on the compiled circuit are
hypotheses.

## Hypotheses that remain

`hR`, `hplain` and `hw` as in `ComposedSatisfies.lean`: `hR` is proved for the sections of no
key. The framers `f₁`, `f₂`, `f₃` are parameters and are short (`hf₁`, `hf₂`, `hf₃`); that
some framers give the strings of the Rust is not shown. The observer's query budgets.

## What a reader may conclude

Success-only zero knowledge of the designed prover at key switch authorization, with the
check of a `PublicCheck`, at the cap of `2 ^ 16` of the model on a search of the compact
proof, for a relation record that the checker of the specification accepts. Nothing else. No
pruned wrapper, no instance theorem that the hypotheses are jointly satisfiable and no
uncapped form are stated. The prover is the designed one, not the Rust's: of the listed
differences from the transcript of the Rust, the order of message and search and the
challenge of 16 bytes are removed, and all the others stay (the digest of the reduction
transcript handed to the ring switch, the context sample, prime sampling, Fp64 sampling, the
framing of the first opening, the absorbs that are not messages, the caps of the searches;
`ZK/notes/message-before-search.md`). `MatchesPublication` is not proved.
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

variable {Stmt Wit : Type} (slackBits : ℕ) (fq2 : Block → Fp64.Fq2) (g : F128ˣ)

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
the bound on an attempt that publishes nothing, which is stated for these games at the pruned
check with the circuit facts as hypotheses
(`Recovery.keySwitchKey_firstUpper_profile_exhaustion_prob_le`), and it
lacks a byte prover: no `SeededAttempt`, no `Matches`, and the observer is given the proof of
the model, not bytes (module docstring).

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
  have hwf := (Spec.checkRelation_eq_ok.mp hR).2
  have facts := keySwitchKeyCircuitFacts_of_relation (Hd := Unit) hwf
    (keySwitchKeyRelationFacts_of_holds (Satisfies := ksSatisfies s e inst inputs grid values)
      (data := gridData grid) (ksPublic R inst) hplain hwf
      (fun _ _ h => holds_of_satisfies (Spec.checkRelation_eq_ok.mp hR).1 hplain h))
  exact keySwitchKey_firstUpper_profile_rom_chk_finite_security slackBits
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

end FirstUpper

end PQZcash.Hinoki.TraceRefinement.Internal.Fixed
