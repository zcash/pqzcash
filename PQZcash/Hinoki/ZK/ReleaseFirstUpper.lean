module

public import PQZcash.Hinoki.ZK.Check.KeyRomFirstUpperComplete
public import PQZcash.Hinoki.ZK.Check.KeySwitchFree
public import PQZcash.Hinoki.ZK.ReleaseInstances

@[expose] public section

/-!
# One publication at key switch authorization, in the order of the Rust

`Release.lean` and `Check/Release.lean` compare one publication with the simulator of the model
games of the pinned endpoints, where the prover sends its message at the `coin` step after a
search and a round challenge of the Pallas gate is read from 64 bytes. This file does the same
for the games of `KeyRomFirstUpper.lean` at key switch authorization: the message absorbed
before the search and the round challenge read from 16 bytes, as the Rust has them
(`keySwitchKeyFirstUpperProfileRealGameChk`, `keySwitchKeyFirstUpperProfileSimGameChk`).

The argument is that of `Release.lean`. Run the checked model once and privately mark whether it
published a proof. Erasing the mark gives the game with the observer; reading the mark gives the
experiment of the exhaustion bound (`mark_marginals`). On the paths where the check failed the
release may do anything, at the cost of the mass of those paths, paid once
(`Release.simulation`). The two inputs are the zero-knowledge statement
`keySwitchKey_firstUpper_profile_rom_chk_finite_security` and the exhaustion bounds of
`KeyRomFirstUpperComplete.lean` and `Check/KeyRomFirstUpperComplete.lean`, each at one attempt.

## Results

* `keySwitchKey_firstUpper_release_chk_finite_security`: for every `PublicCheck`, the error is
  the probability that the reference attempt publishes no proof, plus `1 / 2 ^ 152`.
* `keySwitchKey_firstUpper_release_finite_security`: **at the pruned check**, within
  `2601 / 10 ^ 4 + 1 / 2 ^ 152 + 1 / 2 ^ 152`. The zero-knowledge statement holds for every
  `PublicCheck`; the bound `2601 / 10 ^ 4` on an attempt that publishes nothing is proved for
  the pruned check, so the statement is at that check.
* `keySwitchKey_firstUpper_release_rare_chk_finite_security`: for every `PublicCheck`, from a
  bound `CheckFailsRare` on its test, within `pS + 2 / 10 ^ 30 + 1 / 2 ^ 152 + 1 / 2 ^ 152`.
* `keySwitchKey_firstUpper_release_exact_lanePads_finite_security`: at the exact check, within
  `2 / 10 ^ 30 + 1 / 2 ^ 152 + 1 / 2 ^ 152`, with no charge for the opened positions.
* `keySwitchKey_firstUpper_release_finite_security_of_facts`: the statement at the pruned check
  at the fixed choices of `ReleaseInstances.lean` (the header `unitReading`, `Why := Unit`,
  serializers and header items cut by `cap`), with the circuit hypotheses in one record.

The constants are those of the pinned statements of this key (`keySwitchKey_release_*`): no term
reads the order of message and search or the number of bytes of a round challenge of the gate.

## What is not shown

The premise `agree` compares the release with the reference game of the check. It is a
hypothesis, proved for no release; for a byte prover it follows from `MatchesPublication`
(`TraceRefinement/Internal/ComposedFirstUpper.lean`), which is proved for no byte prover. The
facts on the compiled circuit are hypotheses and are proved for no circuit of Hinoki. The
framers `f₁`, `f₂`, `f₃` are parameters and are short; that some framers give the strings of the
Rust is not shown. The games are those of the designed prover with the caps of the model on a
search. Of the listed differences from the transcript of the Rust, the order of message and
search and the challenge of 16 bytes are removed, and the others stay: the digest of the
reduction transcript handed to the ring switch, the context sample, prime sampling, Fp64
sampling, the framing of the first opening, the absorbs that are not messages, the caps of the
searches (`notes/message-before-search.md`). Only key switch authorization is stated; the other
six profiles have no release statement in this order. Nothing here is a statement about an
execution of the Rust prover, and nothing is about soundness.

## For any entries of the first opening

A declaration of this file with `Enc` in its name is the declaration of the name without it for any
entries `enc` that the first opening adds to the transcript, a function of the opening without its
salts (`WorkChainLayout.plainRulesEnc`). The declaration without `Enc` is the case
`plainOpeningEntries`, one string for each field element and each sibling; a theorem without `Enc`
is proved from the general one, and its statement is as it was. The Rust absorbs the opened rows as
one string and the siblings as one, which is `rustOpeningEntries`. The general forms claim what the
others claim and no more: nothing says which entries the prover of the Rust absorbs, no lemma
relates two choices of entries, and at `rustOpeningEntries` the other listed differences from the
transcript of the Rust stay. Only the statements of the key switch authorization in the order of the
Rust, and the generic statements under them, have this form.
-/

namespace PQZcash.Hinoki.ZK.Release
open PQZcash.Oracle
open scoped ENNReal

open Recovery PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks
  RustDecoder Recovery.FinalInstance CompElliptic.Fields.Pasta GoodProb NovelCoins

section KeySwitchKey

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
  {Aux γ : Type} (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (f₁ f₂ f₃ : Framer)

variable [chk : PublicCheck keySwitchS] in
include henc in
/-- **One attempt at key switch authorization in the order of the Rust, charged with the
rejections of the reference game of a `PublicCheck`.** The release `actual` is within the
probability that one reference attempt publishes no proof, plus `1 / 2 ^ 152`, of the simulator
of that game. The games are `keySwitchKeyFirstUpperEncProfileRealGameChk` and
`keySwitchKeyFirstUpperEncProfileSimGameChk`: the message absorbed before the search, the round
challenge of the Pallas gate read from 16 bytes. The simulator uses only the statement and the
public model parameters. It is `keySwitchKey_release_chk_finite_security` for these games; the
hypotheses on the circuit, the encoding and the queries are those of
`keySwitchKey_firstUpperEnc_profile_rom_chk_finite_security`.

`agree` compares the release with the reference game of the check and is proved for no
release; at the exact check that game is a law, not an execution. The facts on the compiled
circuit are assumed. A reader may conclude only this comparison of a release that agrees with
the model attempt where it publishes; the error term is not bounded here. Of the listed
differences from the transcript of the Rust, the order of message and search and the challenge
of 16 bytes are removed, and the others stay (module docstring).

This is the statement of `keySwitchKey_firstUpper_release_chk_finite_security` for any entries `enc`
that the first opening adds to the transcript: a function of the opening without its salts whose
strings are short (`henc`). `keySwitchKey_firstUpper_release_chk_finite_security` is the case
`plainOpeningEntries`, one string for each field element and each sibling; `rustOpeningEntries` is
the framing of the Rust before #1511, the opened rows as one string and then the siblings as one;
`rustRowsOpeningEntries`, the rows alone, is that of the Rust at `2e9acf38a`. The statement says
nothing of which entries the prover of the Rust absorbs. -/
theorem keySwitchKey_firstUpperEnc_release_chk_finite_security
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
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64)
    {actual : PMF (Option γ)}
    (agree : Agrees actual
      (keySwitchKeyFirstUpperEncProfileRealGameChk enc slackBits R₀ fq2 Why coord basis dual rho g
          data
        slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁
        hdrO₂ f₁ f₂ f₃ Satisfies x w 1 pre (mark post))) :
    EventClose actual
      (keySwitchKeyFirstUpperEncProfileSimGameChk enc slackBits R₀ fq2 Why coord basis dual rho g
          data
        slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁
        hdrO₂ f₁ f₂ f₃ x 1 pre post)
      ((keySwitchKeyFirstUpperEncProfileRealGameChk enc slackBits R₀ fq2 Why coord basis dual rho g
          data
        slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁
        hdrO₂ f₁ f₂ f₃ Satisfies x w 1 pre fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure
          {some false} + 1 / 2 ^ 152) := by
  let real {β : Type} (k : Option Blake2sPlainProof₃ → Aux → Blake2sComp β) :=
    keySwitchKeyFirstUpperEncProfileRealGameChk enc slackBits R₀ fq2 Why coord basis dual rho g data
        slots
      limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ f₁
      f₂ f₃ Satisfies x w 1 pre k
  have hm :
      (real (mark post)).map (Option.map Prod.snd) = real post ∧
      (real (mark post)).map (Option.map Prod.fst) =
        real (fun o _ => MultiOracleComp.pure o.isSome) := by
    unfold real keySwitchKeyFirstUpperEncProfileRealGameChk keySwitchFirstUpperEncPallasRealGameChk
      keySwitchFirstUpperEncRealGameChk keyFirstUpperEncRealGameChk keyPlainEncRealGameAtChk
      fsPlainSeededGame seededGame
    apply mark_marginals (post := post)
  refine simulation (run := real (mark post)) ?_ (le_of_eq ?_) agree
  · rw [hm.1]
    exact keySwitchKey_firstUpperEnc_profile_rom_chk_finite_security enc henc slackBits R₀ fq2 Why
        coord basis
      dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt
      head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ hf₁ hf₂ hf₃ D hslot hpos hwidth hlen hlimb hshape hread hcirc
      hrel hall₀ hser hserO hn hstmt hhead hhdr hhdrO₁ hhdrO₂ hw (c := 1) (by decide) hpre hpost hQ₁
      hQ₃
  · rw [hm.2]

variable [chk : PublicCheck keySwitchS] in
/-- **One attempt at key switch authorization in the order of the Rust, charged with the
rejections of the reference game of a `PublicCheck`.** The release `actual` is within the
probability that one reference attempt publishes no proof, plus `1 / 2 ^ 152`, of the simulator
of that game. The games are `keySwitchKeyFirstUpperProfileRealGameChk` and
`keySwitchKeyFirstUpperProfileSimGameChk`: the message absorbed before the search, the round
challenge of the Pallas gate read from 16 bytes. The simulator uses only the statement and the
public model parameters. It is `keySwitchKey_release_chk_finite_security` for these games; the
hypotheses on the circuit, the encoding and the queries are those of
`keySwitchKey_firstUpper_profile_rom_chk_finite_security`.

`agree` compares the release with the reference game of the check and is proved for no
release; at the exact check that game is a law, not an execution. The facts on the compiled
circuit are assumed. A reader may conclude only this comparison of a release that agrees with
the model attempt where it publishes; the error term is not bounded here. Of the listed
differences from the transcript of the Rust, the order of message and search and the challenge
of 16 bytes are removed, and the others stay (module docstring). -/
theorem keySwitchKey_firstUpper_release_chk_finite_security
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
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64)
    {actual : PMF (Option γ)}
    (agree : Agrees actual
      (keySwitchKeyFirstUpperProfileRealGameChk slackBits R₀ fq2 Why coord basis dual rho g data
        slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁
        hdrO₂ f₁ f₂ f₃ Satisfies x w 1 pre (mark post))) :
    EventClose actual
      (keySwitchKeyFirstUpperProfileSimGameChk slackBits R₀ fq2 Why coord basis dual rho g data
        slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁
        hdrO₂ f₁ f₂ f₃ x 1 pre post)
      ((keySwitchKeyFirstUpperProfileRealGameChk slackBits R₀ fq2 Why coord basis dual rho g data
        slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁
        hdrO₂ f₁ f₂ f₃ Satisfies x w 1 pre fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure
          {some false} + 1 / 2 ^ 152) := by
  apply keySwitchKey_firstUpperEnc_release_chk_finite_security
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
  case agree => exact agree

include henc in
/-- **One attempt at key switch authorization in the order of the Rust, at the pruned check:
the release is within `2601 / 10 ^ 4 + 1 / 2 ^ 152 + 1 / 2 ^ 152` of the simulator.** The games
are `keySwitchKeyFirstUpperEncProfileRealGameChk` and `keySwitchKeyFirstUpperEncProfileSimGameChk`
at
`PublicCheck.pruned keySwitchS`: the message absorbed before the search, the round challenge of
the Pallas gate read from 16 bytes. The simulator uses only the statement and the public model
parameters. It is `keySwitchKey_release_finite_security` for these games, with the same
constants.

**At the pruned check.** The zero-knowledge statement
(`keySwitchKey_firstUpperEnc_profile_rom_chk_finite_security`) holds for every `PublicCheck`. The
bound on an attempt that publishes nothing
(`keySwitchKey_firstUpperEnc_profile_exhaustion_prob_le`) is proved for the pruned check, so this
statement is at that check; each is used at one attempt. `2601 / 10 ^ 4` is the model's bound
on an attempt that publishes nothing and makes the statement weak: `13 / 50` of it is a proved
upper bound on the opened positions, not their rate.
`keySwitchKey_firstUpperEnc_release_exact_lanePads_finite_security` has `2 / 10 ^ 30` in its
place, against the exact check.

`agree` compares two real executions, the release and the marked reference game, and is proved
for no release. The facts on the compiled circuit (`hshape`, `hread`, `hcirc`, `hrel` and the
limbs) are assumed and proved for no circuit of Hinoki; `hn` asks `R₀.nh + 603 ≤ 2 ^ 16`, and
the framers are short.

A reader may conclude: a release that agrees with the attempt of the designed prover of these games
wherever that attempt publishes is within this bound of a simulator that reads the statement alone,
for an observer with at most `2 ^ 64` queries to each oracle before and after the proof, under the
assumed circuit facts. Nothing else. Not claimed: that the prover of the Rust is such a release. Of
the listed differences from the transcript of the Rust, the order of message and search and the
challenge of 16 bytes are removed, and the others stay: the digest of the reduction transcript
handed to the ring switch, the context sample, prime sampling, Fp64 sampling, the framing of the
first opening unless `enc` is `rustOpeningEntries`, the absorbs that are not messages, the caps of
the searches; and the framers and the headers are parameters. Nothing on soundness.

This is the statement of `keySwitchKey_firstUpper_release_finite_security` for any entries `enc`
that the first opening adds to the transcript: a function of the opening without its salts whose
strings are short (`henc`). `keySwitchKey_firstUpper_release_finite_security` is the case
`plainOpeningEntries`, one string for each field element and each sibling; `rustOpeningEntries` is
the framing of the Rust before #1511, the opened rows as one string and then the siblings as one;
`rustRowsOpeningEntries`, the rows alone, is that of the Rust at `2e9acf38a`. The statement says
nothing of which entries the prover of the Rust absorbs. -/
theorem keySwitchKey_firstUpperEnc_release_finite_security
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
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64)
    {actual : PMF (Option γ)}
    (agree : Agrees actual
      (keySwitchKeyFirstUpperEncProfileRealGameChk enc (chk := PublicCheck.pruned keySwitchS)
          slackBits R₀
        fq2 Why coord basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁
        paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ Satisfies x w 1 pre (mark post))) :
    EventClose actual
      (keySwitchKeyFirstUpperEncProfileSimGameChk enc (chk := PublicCheck.pruned keySwitchS)
          slackBits R₀
        fq2 Why coord basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁
        paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ x 1 pre post)
      (2601 / 10 ^ 4 + 1 / 2 ^ 152 + 1 / 2 ^ 152) :=
  (keySwitchKey_firstUpperEnc_release_chk_finite_security enc henc (chk := PublicCheck.pruned
      keySwitchS)
      slackBits R₀ fq2 Why coord basis dual rho g data slots limbs gate circuit gateWeight
      bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ hf₁ hf₂ hf₃ D hslot hpos
      hwidth hlen hlimb hshape hread hcirc hrel hall₀ hser hserO hn hstmt hhead hhdr hhdrO₁ hhdrO₂
      hw hpre hpost hQ₁ hQ₃ agree).mono
    (add_le_add (by
      simpa only [pow_one] using keySwitchKey_firstUpperEnc_profile_exhaustion_prob_le enc henc
          slackBits R₀ fq2
          Why coord basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁
          paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ hf₁ hf₂ hf₃ D hslot hpos hwidth hlen
          hlimb hshape hread hcirc hrel hall₀ hser hserO hn hstmt hhead hhdr hhdrO₁ hhdrO₂ hw
          (c := 1) (by decide) hpre hQ₁) le_rfl)

/-- **One attempt at key switch authorization in the order of the Rust, at the pruned check:
the release is within `2601 / 10 ^ 4 + 1 / 2 ^ 152 + 1 / 2 ^ 152` of the simulator.** The games
are `keySwitchKeyFirstUpperProfileRealGameChk` and `keySwitchKeyFirstUpperProfileSimGameChk` at
`PublicCheck.pruned keySwitchS`: the message absorbed before the search, the round challenge of
the Pallas gate read from 16 bytes. The simulator uses only the statement and the public model
parameters. It is `keySwitchKey_release_finite_security` for these games, with the same
constants.

**At the pruned check.** The zero-knowledge statement
(`keySwitchKey_firstUpper_profile_rom_chk_finite_security`) holds for every `PublicCheck`. The
bound on an attempt that publishes nothing
(`keySwitchKey_firstUpper_profile_exhaustion_prob_le`) is proved for the pruned check, so this
statement is at that check; each is used at one attempt. `2601 / 10 ^ 4` is the model's bound
on an attempt that publishes nothing and makes the statement weak: `13 / 50` of it is a proved
upper bound on the opened positions, not their rate.
`keySwitchKey_firstUpper_release_exact_lanePads_finite_security` has `2 / 10 ^ 30` in its
place, against the exact check.

`agree` compares two real executions, the release and the marked reference game, and is proved
for no release. The facts on the compiled circuit (`hshape`, `hread`, `hcirc`, `hrel` and the
limbs) are assumed and proved for no circuit of Hinoki; `hn` asks `R₀.nh + 603 ≤ 2 ^ 16`, and
the framers are short.

A reader may conclude: a release that agrees with the attempt of the designed prover of these
games wherever that attempt publishes is within this bound of a simulator that reads the
statement alone, for an observer with at most `2 ^ 64` queries to each oracle before and after
the proof, under the assumed circuit facts. Nothing else. Not claimed: that the prover of the
Rust is such a release. Of the listed differences from the transcript of the Rust, the order of
message and search and the challenge of 16 bytes are removed, and the others stay: the digest
of the reduction transcript handed to the ring switch, the context sample, prime sampling, Fp64
sampling, the framing of the first opening, the absorbs that are not messages, the caps of the
searches; and the framers and the headers are parameters. Nothing on soundness. -/
theorem keySwitchKey_firstUpper_release_finite_security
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
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64)
    {actual : PMF (Option γ)}
    (agree : Agrees actual
      (keySwitchKeyFirstUpperProfileRealGameChk (chk := PublicCheck.pruned keySwitchS) slackBits R₀
        fq2 Why coord basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁
        paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ Satisfies x w 1 pre (mark post))) :
    EventClose actual
      (keySwitchKeyFirstUpperProfileSimGameChk (chk := PublicCheck.pruned keySwitchS) slackBits R₀
        fq2 Why coord basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁
        paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ x 1 pre post)
      (2601 / 10 ^ 4 + 1 / 2 ^ 152 + 1 / 2 ^ 152) := by
  apply keySwitchKey_firstUpperEnc_release_finite_security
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
  case agree => exact agree

variable [chk : PublicCheck keySwitchS] in
include henc in
/-- **One attempt at key switch authorization in the order of the Rust, from a bound on the
test of a `PublicCheck`.** If under the model law of the coins the test fails or `H0'` fails
with probability at most `pS` plus the terms of the field coins (`hrare`), the release is
within `pS + 2 / 10 ^ 30 + 1 / 2 ^ 152 + 1 / 2 ^ 152` of the simulator. The term `2 / 10 ^ 30`
covers the stops of the model prover that do not depend on the test. It is
`keySwitchKey_release_rare_chk_finite_security` for the games with the message absorbed before
the search and the short round challenge, with the same bound; the other hypotheses are those
of `keySwitchKey_firstUpperEnc_release_chk_finite_security`. `hrare` is a hypothesis; `agree` is
proved for no release, and the facts on the compiled circuit are assumed.

This is the statement of `keySwitchKey_firstUpper_release_rare_chk_finite_security` for any entries
`enc` that the first opening adds to the transcript: a function of the opening without its salts
whose strings are short (`henc`). `keySwitchKey_firstUpper_release_rare_chk_finite_security` is the
case `plainOpeningEntries`, one string for each field element and each sibling; `rustOpeningEntries`
is the framing of the Rust before #1511, the opened rows as one string and then the siblings as one;
`rustRowsOpeningEntries`, the rows alone, is that of the Rust at `2e9acf38a`. The statement says
nothing of which entries the prover of the Rust absorbs. -/
theorem keySwitchKey_firstUpperEnc_release_rare_chk_finite_security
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
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64)
    {pS : ℝ≥0∞}
    (hrare : CheckFailsRare (keySwitchLayout (Profile.keySwitchKey slackBits) 2941
      (keySwitchKey_words_le slackBits))
      Novel.beta128 (2 ^ 13) (2 ^ 13) keySwitch_queries₀_le keySwitch_queries₁_le ⟨0, by decide⟩
      ⟨1, by decide⟩ (pS + (57 / 2 ^ 128 + (30 * 6784 / 2 ^ 128 + 17957 / 2 ^ 128))))
    {actual : PMF (Option γ)}
    (agree : Agrees actual
      (keySwitchKeyFirstUpperEncProfileRealGameChk enc slackBits R₀ fq2 Why coord basis dual rho g
          data
        slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁
        hdrO₂ f₁ f₂ f₃ Satisfies x w 1 pre (mark post))) :
    EventClose actual
      (keySwitchKeyFirstUpperEncProfileSimGameChk enc slackBits R₀ fq2 Why coord basis dual rho g
          data
        slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁
        hdrO₂ f₁ f₂ f₃ x 1 pre post)
      (pS + 2 / 10 ^ 30 + 1 / 2 ^ 152 + 1 / 2 ^ 152) :=
  (keySwitchKey_firstUpperEnc_release_chk_finite_security enc henc slackBits R₀ fq2 Why coord basis
      dual rho g
      data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁
      hdrO₂ f₁ f₂ f₃ hf₁ hf₂ hf₃ D hslot hpos hwidth hlen hlimb hshape hread hcirc hrel hall₀ hser
      hserO hn hstmt hhead hhdr hhdrO₁ hhdrO₂ hw hpre hpost hQ₁ hQ₃ agree).mono
    (add_le_add (by
      simpa only [pow_one] using keySwitchKey_firstUpperEnc_profile_exhaustion_chk_prob_le enc henc
          slackBits R₀
          fq2 Why coord basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁
          paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ hf₁ hf₂ hf₃ D hslot hpos hwidth hlen
          hlimb hshape hread hcirc hrel hall₀ hser hserO hn hstmt hhead hhdr hhdrO₁ hhdrO₂ hw hrare
          (c := 1) (by decide) hpre hQ₁) le_rfl)

variable [chk : PublicCheck keySwitchS] in
/-- **One attempt at key switch authorization in the order of the Rust, from a bound on the
test of a `PublicCheck`.** If under the model law of the coins the test fails or `H0'` fails
with probability at most `pS` plus the terms of the field coins (`hrare`), the release is
within `pS + 2 / 10 ^ 30 + 1 / 2 ^ 152 + 1 / 2 ^ 152` of the simulator. The term `2 / 10 ^ 30`
covers the stops of the model prover that do not depend on the test. It is
`keySwitchKey_release_rare_chk_finite_security` for the games with the message absorbed before
the search and the short round challenge, with the same bound; the other hypotheses are those
of `keySwitchKey_firstUpper_release_chk_finite_security`. `hrare` is a hypothesis; `agree` is
proved for no release, and the facts on the compiled circuit are assumed. -/
theorem keySwitchKey_firstUpper_release_rare_chk_finite_security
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
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64)
    {pS : ℝ≥0∞}
    (hrare : CheckFailsRare (keySwitchLayout (Profile.keySwitchKey slackBits) 2941
      (keySwitchKey_words_le slackBits))
      Novel.beta128 (2 ^ 13) (2 ^ 13) keySwitch_queries₀_le keySwitch_queries₁_le ⟨0, by decide⟩
      ⟨1, by decide⟩ (pS + (57 / 2 ^ 128 + (30 * 6784 / 2 ^ 128 + 17957 / 2 ^ 128))))
    {actual : PMF (Option γ)}
    (agree : Agrees actual
      (keySwitchKeyFirstUpperProfileRealGameChk slackBits R₀ fq2 Why coord basis dual rho g data
        slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁
        hdrO₂ f₁ f₂ f₃ Satisfies x w 1 pre (mark post))) :
    EventClose actual
      (keySwitchKeyFirstUpperProfileSimGameChk slackBits R₀ fq2 Why coord basis dual rho g data
        slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁
        hdrO₂ f₁ f₂ f₃ x 1 pre post)
      (pS + 2 / 10 ^ 30 + 1 / 2 ^ 152 + 1 / 2 ^ 152) := by
  apply keySwitchKey_firstUpperEnc_release_rare_chk_finite_security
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
  case hrare => exact hrare
  case agree => exact agree

include henc in
/-- **One attempt at key switch authorization in the order of the Rust, against the game that
checks exact coverage, with no charge for the positions: the release is within
`2 / 10 ^ 30 + 1 / 2 ^ 152 + 1 / 2 ^ 152` of the simulator.** The reference game rejects an
attempt only when the pads fail to cover the data, when a coin of `H0` is zero, or when a step
of the model prover stops. It is `keySwitchKey_firstUpperEnc_release_rare_chk_finite_security`
with `pS = 0`, from `keySwitch_exact_checkFailsRare_lanePads`: at the key switch the pads cover
the data at every pattern of opened positions, outside an event of the field coins. It is
`keySwitchKey_release_exact_lanePads_finite_security` for the games with the message absorbed
before the search and the round challenge of the Pallas gate read from 16 bytes, with the same
bound.

`agree` compares the release with the reference game of the exact check and is proved for no
release. The exact check passes on every view on which the pruned test passes and possibly on
more (`PublicCheck.chk_le_exact`), so `agree` asks for agreement on more runs than in
`keySwitchKey_firstUpperEnc_release_finite_security`. The exact check is a classical decision: the
reference game and the simulator are laws, not programs. The facts on the compiled circuit are
assumed and proved for no circuit of Hinoki, and the framers are short.

A reader may conclude: a release that agrees with the attempt of the designed prover of these games,
with the exact check, wherever that attempt publishes is within this bound of a simulator that reads
the statement alone, under the assumed circuit facts. Nothing else. Not claimed: that the prover of
the Rust is such a release; the Rust has no rank check. Of the listed differences from the
transcript of the Rust, the order of message and search and the challenge of 16 bytes are removed,
and the others stay: the digest of the reduction transcript handed to the ring switch, the context
sample, prime sampling, Fp64 sampling, the framing of the first opening unless `enc` is
`rustOpeningEntries`, the absorbs that are not messages, the caps of the searches; and the framers
and the headers are parameters. Nothing on soundness.

This is the statement of `keySwitchKey_firstUpper_release_exact_lanePads_finite_security` for any
entries `enc` that the first opening adds to the transcript: a function of the opening without its
salts whose strings are short (`henc`).
`keySwitchKey_firstUpper_release_exact_lanePads_finite_security` is the case `plainOpeningEntries`,
one string for each field element and each sibling; `rustOpeningEntries` is the framing of the Rust
before #1511, the opened rows as one string and then the siblings as one; `rustRowsOpeningEntries`,
the rows alone, is that of the Rust at `2e9acf38a`. The statement says nothing of which entries the
prover of the Rust absorbs. -/
theorem keySwitchKey_firstUpperEnc_release_exact_lanePads_finite_security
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
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64)
    {actual : PMF (Option γ)}
    (agree : Agrees actual
      (keySwitchKeyFirstUpperEncProfileRealGameChk enc (chk := PublicCheck.exact keySwitchS)
          slackBits R₀
        fq2 Why coord basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁
        paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ Satisfies x w 1 pre (mark post))) :
    EventClose actual
      (keySwitchKeyFirstUpperEncProfileSimGameChk enc (chk := PublicCheck.exact keySwitchS)
          slackBits R₀
        fq2 Why coord basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁
        paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ x 1 pre post)
      (2 / 10 ^ 30 + 1 / 2 ^ 152 + 1 / 2 ^ 152) :=
  (keySwitchKey_firstUpperEnc_release_rare_chk_finite_security enc henc (chk := PublicCheck.exact
      keySwitchS)
      slackBits R₀ fq2 Why coord basis dual rho g data slots limbs gate circuit gateWeight
      bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ hf₁ hf₂ hf₃ D hslot hpos
      hwidth hlen hlimb hshape hread hcirc hrel hall₀ hser hserO hn hstmt hhead hhdr hhdrO₁ hhdrO₂
      hw hpre hpost hQ₁ hQ₃ (pS := 0)
      (CheckFailsRare.mono (chk := PublicCheck.exact keySwitchS)
        (keySwitch_exact_checkFailsRare_lanePads _) keySwitch_level₀Bound_le) agree).mono
    (le_of_eq (by rw [zero_add]))

/-- **One attempt at key switch authorization in the order of the Rust, against the game that
checks exact coverage, with no charge for the positions: the release is within
`2 / 10 ^ 30 + 1 / 2 ^ 152 + 1 / 2 ^ 152` of the simulator.** The reference game rejects an
attempt only when the pads fail to cover the data, when a coin of `H0` is zero, or when a step
of the model prover stops. It is `keySwitchKey_firstUpper_release_rare_chk_finite_security`
with `pS = 0`, from `keySwitch_exact_checkFailsRare_lanePads`: at the key switch the pads cover
the data at every pattern of opened positions, outside an event of the field coins. It is
`keySwitchKey_release_exact_lanePads_finite_security` for the games with the message absorbed
before the search and the round challenge of the Pallas gate read from 16 bytes, with the same
bound.

`agree` compares the release with the reference game of the exact check and is proved for no
release. The exact check passes on every view on which the pruned test passes and possibly on
more (`PublicCheck.chk_le_exact`), so `agree` asks for agreement on more runs than in
`keySwitchKey_firstUpper_release_finite_security`. The exact check is a classical decision: the
reference game and the simulator are laws, not programs. The facts on the compiled circuit are
assumed and proved for no circuit of Hinoki, and the framers are short.

A reader may conclude: a release that agrees with the attempt of the designed prover of these
games, with the exact check, wherever that attempt publishes is within this bound of a
simulator that reads the statement alone, under the assumed circuit facts. Nothing else. Not
claimed: that the prover of the Rust is such a release; the Rust has no rank check. Of the
listed differences from the transcript of the Rust, the order of message and search and the
challenge of 16 bytes are removed, and the others stay: the digest of the reduction transcript
handed to the ring switch, the context sample, prime sampling, Fp64 sampling, the framing of
the first opening, the absorbs that are not messages, the caps of the searches; and the framers
and the headers are parameters. Nothing on soundness. -/
theorem keySwitchKey_firstUpper_release_exact_lanePads_finite_security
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
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64)
    {actual : PMF (Option γ)}
    (agree : Agrees actual
      (keySwitchKeyFirstUpperProfileRealGameChk (chk := PublicCheck.exact keySwitchS) slackBits R₀
        fq2 Why coord basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁
        paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ Satisfies x w 1 pre (mark post))) :
    EventClose actual
      (keySwitchKeyFirstUpperProfileSimGameChk (chk := PublicCheck.exact keySwitchS) slackBits R₀
        fq2 Why coord basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁
        paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ x 1 pre post)
      (2 / 10 ^ 30 + 1 / 2 ^ 152 + 1 / 2 ^ 152) := by
  apply keySwitchKey_firstUpperEnc_release_exact_lanePads_finite_security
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
  case agree => exact agree

end KeySwitchKey

/-! ## At the fixed choices of `ReleaseInstances.lean` -/

section Fixed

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
  {Aux γ : Type} (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (f₁ f₂ f₃ : Framer)

include henc in
/-- **One attempt at key switch authorization in the order of the Rust, at the pruned check and
at the fixed choices of `ReleaseInstances.lean`**: the header `unitReading`, `Why := Unit` and
every serializer and header string cut by `cap`. The header, encoding and length hypotheses of
`keySwitchKey_firstUpperEnc_release_finite_security` are proved; what remains is the circuit
record `facts`, the short framers, `Satisfies x w`, the query budgets and the `Agrees` premise.
The bound is the same, `2601 / 10 ^ 4 + 1 / 2 ^ 152 + 1 / 2 ^ 152`, and its first term makes it
weak. With `unitReading` the step list has its `603` samples and no header sample.

`facts` is proved for no circuit of Hinoki and `agree` for no release. A reader may conclude
what `keySwitchKey_firstUpperEnc_release_finite_security` allows, at these choices; the listed
differences from the transcript of the Rust that stay are those of its docstring.

This is the statement of `keySwitchKey_firstUpper_release_finite_security_of_facts` for any entries
`enc` that the first opening adds to the transcript: a function of the opening without its salts
whose strings are short (`henc`). `keySwitchKey_firstUpper_release_finite_security_of_facts` is the
case `plainOpeningEntries`, one string for each field element and each sibling; `rustOpeningEntries`
is the framing of the Rust before #1511, the opened rows as one string and then the siblings as one;
`rustRowsOpeningEntries`, the rows alone, is that of the Rust at `2e9acf38a`. The statement says
nothing of which entries the prover of the Rust absorbs. -/
theorem keySwitchKey_firstUpperEnc_release_finite_security_of_facts
    {Satisfies : Stmt → Wit → Prop} (hf₁ : f₁.Short) (hf₂ : f₂.Short) (hf₃ : f₃.Short)
    (facts : KeySwitchKeyCircuitFacts Satisfies coord basis dual rho data slots limbs gate
      circuit)
    {x : Stmt} {w : Wit} (hw : Satisfies x w)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64)
    {actual : PMF (Option γ)}
    (agree : Agrees actual
      (keySwitchKeyFirstUpperEncProfileRealGameChk enc (chk := PublicCheck.pruned keySwitchS)
          slackBits
        (unitReading Stmt Geometry.keySwitch) fq2 Unit coord basis dual rho g data slots limbs gate
        circuit gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt)
        (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ Satisfies x w 1 pre
        (mark post))) :
    EventClose actual
      (keySwitchKeyFirstUpperEncProfileSimGameChk enc (chk := PublicCheck.pruned keySwitchS)
          slackBits
        (unitReading Stmt Geometry.keySwitch) fq2 Unit coord basis dual rho g data slots limbs gate
        circuit gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt)
        (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ x 1 pre post)
      (2601 / 10 ^ 4 + 1 / 2 ^ 152 + 1 / 2 ^ 152) :=
  keySwitchKey_firstUpperEnc_release_finite_security enc henc slackBits (unitReading Stmt
      Geometry.keySwitch)
    fq2 Unit coord basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁
    paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁)
    (capHdrO hdrO₂) f₁ f₂ f₃ hf₁ hf₂ hf₃ facts.D facts.hslot facts.hpos facts.hwidth facts.hlen
    facts.hlimb facts.hshape facts.hread facts.hcirc facts.hrel
    (unitReading_hall Stmt Geometry.keySwitch) (fun _ => cap_length_lt _) (fun _ => cap_length_lt _)
    (show 0 + 603 ≤ 2 ^ 16 by norm_num) (capAll_length_lt stmt) (capAll_length_lt head)
    (fun _ _ _ => capAll_length_lt _) (fun _ _ => capAll_length_lt _)
    (fun _ _ => capAll_length_lt _) hw hpre hpost hQ₁ hQ₃ agree

/-- **One attempt at key switch authorization in the order of the Rust, at the pruned check and
at the fixed choices of `ReleaseInstances.lean`**: the header `unitReading`, `Why := Unit` and
every serializer and header string cut by `cap`. The header, encoding and length hypotheses of
`keySwitchKey_firstUpper_release_finite_security` are proved; what remains is the circuit
record `facts`, the short framers, `Satisfies x w`, the query budgets and the `Agrees` premise.
The bound is the same, `2601 / 10 ^ 4 + 1 / 2 ^ 152 + 1 / 2 ^ 152`, and its first term makes it
weak. With `unitReading` the step list has its `603` samples and no header sample.

`facts` is proved for no circuit of Hinoki and `agree` for no release. A reader may conclude
what `keySwitchKey_firstUpper_release_finite_security` allows, at these choices; the listed
differences from the transcript of the Rust that stay are those of its docstring. -/
theorem keySwitchKey_firstUpper_release_finite_security_of_facts
    {Satisfies : Stmt → Wit → Prop} (hf₁ : f₁.Short) (hf₂ : f₂.Short) (hf₃ : f₃.Short)
    (facts : KeySwitchKeyCircuitFacts Satisfies coord basis dual rho data slots limbs gate
      circuit)
    {x : Stmt} {w : Wit} (hw : Satisfies x w)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64)
    {actual : PMF (Option γ)}
    (agree : Agrees actual
      (keySwitchKeyFirstUpperProfileRealGameChk (chk := PublicCheck.pruned keySwitchS) slackBits
        (unitReading Stmt Geometry.keySwitch) fq2 Unit coord basis dual rho g data slots limbs gate
        circuit gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt)
        (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ Satisfies x w 1 pre
        (mark post))) :
    EventClose actual
      (keySwitchKeyFirstUpperProfileSimGameChk (chk := PublicCheck.pruned keySwitchS) slackBits
        (unitReading Stmt Geometry.keySwitch) fq2 Unit coord basis dual rho g data slots limbs gate
        circuit gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt)
        (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ x 1 pre post)
      (2601 / 10 ^ 4 + 1 / 2 ^ 152 + 1 / 2 ^ 152) := by
  apply keySwitchKey_firstUpperEnc_release_finite_security_of_facts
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
  case agree => exact agree

end Fixed

end PQZcash.Hinoki.ZK.Release
