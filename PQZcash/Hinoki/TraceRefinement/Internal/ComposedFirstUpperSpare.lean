module
public import PQZcash.Hinoki.TraceRefinement.Internal.ComposedFirstUpper
public import PQZcash.Hinoki.ZK.ReleaseFirstUpperSpare

@[expose] public section

/-!
# One publication at key switch authorization in the order of the Rust, with spare blocks

`ComposedFirstUpper.lean` states one publication by a byte prover at key switch authorization
in the order of the Rust, from the specification. This file restates its statements for any
entries of the first opening with *spare blocks*: blocks of the game that no coin reads
(`ZK/KeyPlainRomSpare.lean`), at the sites and the spare blocks of a record
`X : KeySwitchSpare` (`ZK/KeyRomFirstUpperSpare.lean`). The bounds do not change.

The record is a parameter here. The statements at the record of the context sample of the
ring switch and at the strings of the Rust by their lengths are in `ComposedRustContext.lean`.

Each declaration names the one it restates. The text of these declarations was generated from
the text of those and is maintained by hand from here on.

Not claimed. That a byte prover matches the attempt (`Matches`), which is proved for no byte
prover. Which block of the transcript of the Rust is a spare block. Nothing on soundness.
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

section Attempt

variable (X : KeySwitchSpare)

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

/-- `keySwitchKeyFirstUpperEncAttemptSpec` with spare blocks: the attempt of
`keySwitchKeyFirstUpperSpareProfileRealGameChk` at the sites and the spare blocks of the record `X`,
with the equation that identifies the game at one attempt with its checked game. The fields are read
off the unfolded game definition by unification (`SeededAttempt.game_mk`). The definition claims
nothing. -/
noncomputable def keySwitchKeyFirstUpperSpareAttemptSpec (Satisfies : Stmt → Wit → Prop) (x : Stmt)
    (w : Wit) :
    {A : SeededAttempt 13 13 paths₁ paths₂ // ∀ {Aux γ : Type} (pre : Blake2sComp Aux)
      (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ),
      keySwitchKeyFirstUpperSpareProfileRealGameChk X.sp X.sites enc slackBits R₀ fq2 Why coord
          basis dual rho g
          data
        slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁
        hdrO₂ f₁ f₂ f₃ Satisfies x w 1 pre post = A.game pre post} := by
  unfold keySwitchKeyFirstUpperSpareProfileRealGameChk keySwitchFirstUpperSparePallasRealGameChk
    keySwitchFirstUpperSpareRealGameChk keyFirstUpperSpareRealGameChk keyPlainSpareRealGameAtChk
  exact ⟨⟨_, _, _, _, _, _⟩, fun pre post => SeededAttempt.game_mk _ _ _ _ pre post⟩

/-- **The model attempt of the key switch authorization game in the order of the Rust, with spare
blocks**, for the check of a `PublicCheck`: `keySwitchKeyFirstUpperEncAttempt` at the sites and the
spare blocks of the record `X`. The definition claims nothing; that a byte prover matches this
attempt is the hypothesis `Matches` of the publication statements and is proved for no byte prover.
-/
noncomputable def keySwitchKeyFirstUpperSpareAttempt (Satisfies : Stmt → Wit → Prop) (x : Stmt)
    (w : Wit) : SeededAttempt 13 13 paths₁ paths₂ :=
  (keySwitchKeyFirstUpperSpareAttemptSpec X enc slackBits R₀ fq2 Why coord basis dual rho g data
      slots
      limbs
    gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃
    Satisfies x w).1

/-- At one attempt `keySwitchKeyFirstUpperSpareProfileRealGameChk` is the checked game of
`keySwitchKeyFirstUpperSpareAttempt`: the statement of `keySwitchKeyFirstUpperEncAttempt_game` with
spare blocks. -/
theorem keySwitchKeyFirstUpperSpareAttempt_game (Satisfies : Stmt → Wit → Prop) (x : Stmt) (w : Wit)
    {Aux γ : Type} (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    keySwitchKeyFirstUpperSpareProfileRealGameChk X.sp X.sites enc slackBits R₀ fq2 Why coord basis
        dual rho g data
        slots
      limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ f₁
      f₂ f₃ Satisfies x w 1 pre post =
      (keySwitchKeyFirstUpperSpareAttempt X enc slackBits R₀ fq2 Why coord basis dual rho g data
          slots
          limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃
        Satisfies x w).game pre post :=
  (keySwitchKeyFirstUpperSpareAttemptSpec X enc slackBits R₀ fq2 Why coord basis dual rho g data
      slots
      limbs
    gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃
    Satisfies x w).2 pre post

/-- `Matches` for the attempt with spare blocks gives the `Agrees` premise of the release bounds of
`ZK/ReleaseFirstUpperSpare.lean`: the statement of `keySwitchKeyFirstUpperEncAttempt_agrees` for
`keySwitchKeyFirstUpperSpareAttempt`. `Matches` is a hypothesis and is proved for no byte prover. -/
theorem keySwitchKeyFirstUpperSpareAttempt_agrees (Satisfies : Stmt → Wit → Prop) (x : Stmt)
    (w : Wit) {Aux γ : Type} (pre : Blake2sComp Aux) (grp : Grouping)
    (prover : (keySwitchKeyFirstUpperSpareAttempt X enc slackBits R₀ fq2 Why coord basis dual rho g
        data
        slots
      limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ f₁
      f₂ f₃ Satisfies x w).Ω →
      Digest → Blake2sComp (Option ByteArray))
    (post : Option ByteArray → Aux → Blake2sComp γ)
    (hmatch : (keySwitchKeyFirstUpperSpareAttempt X enc slackBits R₀ fq2 Why coord basis dual rho g
        data
        slots
      limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ f₁
      f₂ f₃ Satisfies x w).Matches prover grp) :
    Agrees
      ((keySwitchKeyFirstUpperSpareAttempt X enc slackBits R₀ fq2 Why coord basis dual rho g data
          slots
          limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃
        Satisfies x w).bytesLaw pre prover post)
      (keySwitchKeyFirstUpperSpareProfileRealGameChk X.sp X.sites enc slackBits R₀ fq2 Why coord
          basis dual rho g
          data
        slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁
        hdrO₂ f₁ f₂ f₃ Satisfies x w 1 pre (mark (encodedPost grp post))) := by
  rw [keySwitchKeyFirstUpperSpareAttempt_game X enc]
  exact SeededAttempt.agrees _ pre prover post grp hmatch

omit chk in
include henc in
/-- **One key switch authorization publication by a byte prover in the order of the Rust, with spare
blocks: within `2601 / 10 ^ 4 + 1 / 2 ^ 152 + 1 / 2 ^ 152` of the simulator, at the pruned check.**
The statement of `keySwitchKey_firstUpperEnc_publication_finite_security` for the attempt
`keySwitchKeyFirstUpperSpareAttempt` and the simulator
`keySwitchKeyFirstUpperSpareProfileSimGameChk` at the sites and the spare blocks of the record `X`.
`hn` asks `R₀.nh + roundBlocks 128 X.sp 603 ≤ 2 ^ 16`. The first term makes the bound weak.
`Matches` is proved for no byte prover. Not claimed: that the prover of the Rust is the prover of
these games; which block of the transcript of the Rust is a spare block; anything on soundness.

A reader may conclude only what the statement named above gives, for games with spare blocks: a byte
prover that matches the attempt of these games is within this bound of a simulator that reads the
statement alone. The differences from the transcript of the Rust that are left, by reading both
sources and not by a theorem: prime sampling; the digest of the reduction transcript handed to the
ring switch; Fp64 sampling; the absorbs that are not messages, for which the headers, the framers
and the serialisations are parameters; the context sample of the ring switch, unless the sites and
the spare blocks are those of `Recovery.keySwitchContext`; the framing of the first opening, unless
the entries are `rustOpeningEntries`. The caps of the searches are the model's. -/
theorem keySwitchKey_firstUpperSpare_publication_finite_security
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
    (hn : R₀.nh + roundBlocks 128 X.sp 603 ≤ 2 ^ 16)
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
    (prover : (keySwitchKeyFirstUpperSpareAttempt X enc (chk := PublicCheck.pruned keySwitchS)
        slackBits
        R₀ fq2
      Why coord basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂
      ser serO stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ Satisfies x w).Ω →
      Digest → Blake2sComp (Option ByteArray))
    (hmatch : (keySwitchKeyFirstUpperSpareAttempt X enc (chk := PublicCheck.pruned keySwitchS)
        slackBits
        R₀ fq2
      Why coord basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂
      ser serO stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ Satisfies x w).Matches prover grp) :
    EventClose
      ((keySwitchKeyFirstUpperSpareAttempt X enc (chk := PublicCheck.pruned keySwitchS) slackBits
          R₀ fq2
          Why
        coord basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser
        serO stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ Satisfies x w).bytesLaw pre prover post)
      (keySwitchKeyFirstUpperSpareProfileSimGameChk X.sp X.sites enc (chk := PublicCheck.pruned
          keySwitchS)
          slackBits R₀
        fq2 Why coord basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁
        paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ x 1 pre (encodedPost grp post))
      (2601 / 10 ^ 4 + 1 / 2 ^ 152 + 1 / 2 ^ 152) :=
  keySwitchKey_firstUpperSpare_release_finite_security X.sp X.sites enc henc slackBits R₀ fq2 Why
      coord basis dual
      rho g data
    slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂
    f₁ f₂ f₃ hf₁ hf₂ hf₃ D hslot hpos hwidth hlen hlimb hshape hread hcirc hrel hall₀ hser hserO
        X.sized hn
    hstmt hhead hhdr hhdrO₁ hhdrO₂ hw hpre (encodedPost_queryBound grp hpost) hQ₁ hQ₃
    (keySwitchKeyFirstUpperSpareAttempt_agrees X enc (chk := PublicCheck.pruned keySwitchS)
        slackBits R₀ fq2
      Why coord basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂
      ser serO stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ Satisfies x w pre grp prover post hmatch)

end Attempt

section FixedFirstUpper

variable (X : KeySwitchSpare)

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
/-- **One key switch authorization publication by a byte prover in the order of the Rust with spare
blocks, at the fixed choices of `ReleaseInstances.lean`, at the pruned check.** The statement of
`keySwitchKey_firstUpperEnc_publication_finite_security_of_facts` for the attempt
`keySwitchKeyFirstUpperSpareAttempt` and the simulator
`keySwitchKeyFirstUpperSpareProfileSimGameChk` at the sites and the spare blocks of the record `X`:
the header `unitReading`, `Why := Unit`, and serializers and header items cut by `cap`. The circuit
record `facts` is assumed. `Matches` is proved for no byte prover. Not claimed: that the prover of
the Rust is the prover of these games; which block of the transcript of the Rust is a spare block;
anything on soundness.

A reader may conclude only what the statement named above gives, for games with spare blocks: a byte
prover that matches the attempt of these games is within this bound of a simulator that reads the
statement alone. The differences from the transcript of the Rust that are left, by reading both
sources and not by a theorem: prime sampling; the digest of the reduction transcript handed to the
ring switch; Fp64 sampling; the absorbs that are not messages, for which the headers, the framers
and the serialisations are parameters; the context sample of the ring switch, unless the sites and
the spare blocks are those of `Recovery.keySwitchContext`; the framing of the first opening, unless
the entries are `rustOpeningEntries`. The caps of the searches are the model's. -/
theorem keySwitchKey_firstUpperSpare_publication_finite_security_of_facts
    {Satisfies : Stmt → Wit → Prop} (hf₁ : f₁.Short) (hf₂ : f₂.Short) (hf₃ : f₃.Short)
    (facts : KeySwitchKeyCircuitFacts Satisfies coord basis dual rho data slots limbs gate
      circuit)
    {x : Stmt} {w : Wit} (hw : Satisfies x w)
    {Aux γ : Type} {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option ByteArray → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64)
    (grp : Grouping)
    (prover : (keySwitchKeyFirstUpperSpareAttempt X enc (chk := PublicCheck.pruned keySwitchS)
        slackBits
      (unitReading Stmt Geometry.keySwitch) fq2 Unit coord basis dual rho g data slots limbs gate
      circuit gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt)
      (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ Satisfies x w).Ω →
      Digest → Blake2sComp (Option ByteArray))
    (hmatch : (keySwitchKeyFirstUpperSpareAttempt X enc (chk := PublicCheck.pruned keySwitchS)
        slackBits
      (unitReading Stmt Geometry.keySwitch) fq2 Unit coord basis dual rho g data slots limbs gate
      circuit gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt)
      (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ Satisfies x
      w).Matches prover grp) :
    EventClose
      ((keySwitchKeyFirstUpperSpareAttempt X enc (chk := PublicCheck.pruned keySwitchS) slackBits
        (unitReading Stmt Geometry.keySwitch) fq2 Unit coord basis dual rho g data slots limbs gate
        circuit gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt)
        (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ Satisfies x
        w).bytesLaw pre prover post)
      (keySwitchKeyFirstUpperSpareProfileSimGameChk X.sp X.sites enc (chk := PublicCheck.pruned
          keySwitchS)
          slackBits
        (unitReading Stmt Geometry.keySwitch) fq2 Unit coord basis dual rho g data slots limbs gate
        circuit gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt)
        (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ x 1 pre
        (encodedPost grp post))
      (2601 / 10 ^ 4 + 1 / 2 ^ 152 + 1 / 2 ^ 152) :=
  keySwitchKey_firstUpperSpare_publication_finite_security X enc henc slackBits
    (unitReading Stmt Geometry.keySwitch) fq2 Unit coord basis dual rho g data slots limbs gate
    circuit gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt)
    (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ hf₁ hf₂ hf₃ facts.D
    facts.hslot facts.hpos facts.hwidth facts.hlen facts.hlimb facts.hshape facts.hread facts.hcirc
    facts.hrel (unitReading_hall Stmt Geometry.keySwitch) (fun _ => cap_length_lt _)
    (fun _ => cap_length_lt _) ((Nat.zero_add _).le.trans X.le) (capAll_length_lt stmt)
    (capAll_length_lt head) (fun _ _ _ => capAll_length_lt _) (fun _ _ => capAll_length_lt _)
    (fun _ _ => capAll_length_lt _) hw hpre hpost hQ₁ hQ₃ grp prover hmatch

include henc in
/-- **One key switch authorization publication by a byte prover in the order of the Rust with spare
blocks, at the fixed choices of `ReleaseInstances.lean`, at the exact check: within `2 / 10 ^ 30 + 1
/ 2 ^ 152 + 1 / 2 ^ 152`.** The statement of
`keySwitchKey_firstUpperEnc_publication_exact_lanePads_finite_security_of_facts` for the attempt
`keySwitchKeyFirstUpperSpareAttempt` and the simulator
`keySwitchKeyFirstUpperSpareProfileSimGameChk` at the sites and the spare blocks of the record `X`.
The circuit record `facts` is assumed. `Matches` is proved for no byte prover. Not claimed: that the
prover of the Rust is the prover of these games; which block of the transcript of the Rust is a
spare block; anything on soundness.

A reader may conclude only what the statement named above gives, for games with spare blocks: a byte
prover that matches the attempt of these games is within this bound of a simulator that reads the
statement alone. The differences from the transcript of the Rust that are left, by reading both
sources and not by a theorem: prime sampling; the digest of the reduction transcript handed to the
ring switch; Fp64 sampling; the absorbs that are not messages, for which the headers, the framers
and the serialisations are parameters; the context sample of the ring switch, unless the sites and
the spare blocks are those of `Recovery.keySwitchContext`; the framing of the first opening, unless
the entries are `rustOpeningEntries`. The caps of the searches are the model's. -/
theorem keySwitchKey_firstUpperSpare_publication_exact_lanePads_finite_security_of_facts
    {Satisfies : Stmt → Wit → Prop} (hf₁ : f₁.Short) (hf₂ : f₂.Short) (hf₃ : f₃.Short)
    (facts : KeySwitchKeyCircuitFacts Satisfies coord basis dual rho data slots limbs gate
      circuit)
    {x : Stmt} {w : Wit} (hw : Satisfies x w)
    {Aux γ : Type} {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option ByteArray → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64)
    (grp : Grouping)
    (prover : (keySwitchKeyFirstUpperSpareAttempt X enc (chk := PublicCheck.exact keySwitchS)
        slackBits
      (unitReading Stmt Geometry.keySwitch) fq2 Unit coord basis dual rho g data slots limbs gate
      circuit gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt)
      (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ Satisfies x w).Ω →
      Digest → Blake2sComp (Option ByteArray))
    (hmatch : (keySwitchKeyFirstUpperSpareAttempt X enc (chk := PublicCheck.exact keySwitchS)
        slackBits
      (unitReading Stmt Geometry.keySwitch) fq2 Unit coord basis dual rho g data slots limbs gate
      circuit gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt)
      (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ Satisfies x
      w).Matches prover grp) :
    EventClose
      ((keySwitchKeyFirstUpperSpareAttempt X enc (chk := PublicCheck.exact keySwitchS) slackBits
        (unitReading Stmt Geometry.keySwitch) fq2 Unit coord basis dual rho g data slots limbs gate
        circuit gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt)
        (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ Satisfies x
        w).bytesLaw pre prover post)
      (keySwitchKeyFirstUpperSpareProfileSimGameChk X.sp X.sites enc (chk := PublicCheck.exact
          keySwitchS)
          slackBits
        (unitReading Stmt Geometry.keySwitch) fq2 Unit coord basis dual rho g data slots limbs gate
        circuit gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt)
        (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ x 1 pre
        (encodedPost grp post))
      (2 / 10 ^ 30 + 1 / 2 ^ 152 + 1 / 2 ^ 152) :=
  keySwitchKey_firstUpperSpare_release_exact_lanePads_finite_security X.sp X.sites enc henc
      slackBits
    (unitReading Stmt Geometry.keySwitch) fq2 Unit coord basis dual rho g data slots limbs gate
    circuit gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt)
    (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ hf₁ hf₂ hf₃ facts.D
    facts.hslot facts.hpos facts.hwidth facts.hlen facts.hlimb facts.hshape facts.hread facts.hcirc
    facts.hrel (unitReading_hall Stmt Geometry.keySwitch) (fun _ => cap_length_lt _)
    (fun _ => cap_length_lt _) X.sized
    ((Nat.zero_add _).le.trans X.le) (capAll_length_lt stmt)
    (capAll_length_lt head) (fun _ _ _ => capAll_length_lt _) (fun _ _ => capAll_length_lt _)
    (fun _ _ => capAll_length_lt _) hw hpre (encodedPost_queryBound grp hpost) hQ₁ hQ₃
    (keySwitchKeyFirstUpperSpareAttempt_agrees X enc (chk := PublicCheck.exact keySwitchS)
        slackBits
      (unitReading Stmt Geometry.keySwitch) fq2 Unit coord basis dual rho g data slots limbs gate
      circuit gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt)
      (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ Satisfies x w pre grp
      prover post hmatch)

end FixedFirstUpper

section RelationFirstUpper

variable (X : KeySwitchSpare)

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
/-- **One key switch authorization publication by a byte prover in the order of the Rust with spare
blocks, for a relation that the checker read, at the pruned check.** The statement of
`keySwitchKey_firstUpperEnc_publication_finite_security_of_relation` for the attempt
`keySwitchKeyFirstUpperSpareAttempt` and the simulator
`keySwitchKeyFirstUpperSpareProfileSimGameChk` at the sites and the spare blocks of the record `X`.
`hR` is proved for the sections of no key and the two facts of `KeySwitchKeyRelationFacts` for no
relation. `Matches` is proved for no byte prover. Not claimed: that the prover of the Rust is the
prover of these games; which block of the transcript of the Rust is a spare block; anything on
soundness.

A reader may conclude only what the statement named above gives, for games with spare blocks: a byte
prover that matches the attempt of these games is within this bound of a simulator that reads the
statement alone. The differences from the transcript of the Rust that are left, by reading both
sources and not by a theorem: prime sampling; the digest of the reduction transcript handed to the
ring switch; Fp64 sampling; the absorbs that are not messages, for which the headers, the framers
and the serialisations are parameters; the context sample of the ring switch, unless the sites and
the spare blocks are those of `Recovery.keySwitchContext`; the framing of the first opening, unless
the entries are `rustOpeningEntries`. The caps of the searches are the model's. -/
theorem keySwitchKey_firstUpperSpare_publication_finite_security_of_relation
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
    (prover : (keySwitchKeyFirstUpperSpareAttempt X enc (chk := PublicCheck.pruned keySwitchS)
        slackBits
      (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis RustBasis.dual
      RustBasis.rho g data R.slots.size (fun _ => limbs R) gate (fun _ => circuit F128 R) gateWeight
      bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr)
      (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ Satisfies x w).Ω →
      Digest → Blake2sComp (Option ByteArray))
    (hmatch : (keySwitchKeyFirstUpperSpareAttempt X enc (chk := PublicCheck.pruned keySwitchS)
        slackBits
      (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis RustBasis.dual
      RustBasis.rho g data R.slots.size (fun _ => limbs R) gate (fun _ => circuit F128 R) gateWeight
      bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr)
      (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ Satisfies x w).Matches prover grp) :
    EventClose
      ((keySwitchKeyFirstUpperSpareAttempt X enc (chk := PublicCheck.pruned keySwitchS) slackBits
        (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis
        RustBasis.dual RustBasis.rho g data R.slots.size (fun _ => limbs R) gate
        (fun _ => circuit F128 R) gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO)
        (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ Satisfies
        x w).bytesLaw pre prover post)
      (keySwitchKeyFirstUpperSpareProfileSimGameChk X.sp X.sites enc (chk := PublicCheck.pruned
          keySwitchS)
          slackBits
        (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis
        RustBasis.dual RustBasis.rho g data R.slots.size (fun _ => limbs R) gate
        (fun _ => circuit F128 R) gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO)
        (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ x 1 pre
        (encodedPost grp post))
      (2601 / 10 ^ 4 + 1 / 2 ^ 152 + 1 / 2 ^ 152) :=
  keySwitchKey_firstUpperSpare_publication_finite_security_of_facts X enc henc slackBits fq2 _ _ _
      _ g
      data _ _ _ _
    gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ hf₁ hf₂ hf₃
    (keySwitchKeyCircuitFacts_of_relation (Spec.checkRelation_eq_ok.mp hR).2 facts) hw hpre hpost
    hQ₁ hQ₃ grp prover hmatch

include henc in
/-- **One key switch authorization publication by a byte prover in the order of the Rust with spare
blocks, for a relation that the checker read, at the exact check.** The statement of
`keySwitchKey_firstUpperEnc_publication_exact_lanePads_finite_security_of_relation` for the attempt
`keySwitchKeyFirstUpperSpareAttempt` and the simulator
`keySwitchKeyFirstUpperSpareProfileSimGameChk` at the sites and the spare blocks of the record `X`.
`hR` is proved for the sections of no key and the two facts of `KeySwitchKeyRelationFacts` for no
relation. `Matches` is proved for no byte prover. Not claimed: that the prover of the Rust is the
prover of these games; which block of the transcript of the Rust is a spare block; anything on
soundness.

A reader may conclude only what the statement named above gives, for games with spare blocks: a byte
prover that matches the attempt of these games is within this bound of a simulator that reads the
statement alone. The differences from the transcript of the Rust that are left, by reading both
sources and not by a theorem: prime sampling; the digest of the reduction transcript handed to the
ring switch; Fp64 sampling; the absorbs that are not messages, for which the headers, the framers
and the serialisations are parameters; the context sample of the ring switch, unless the sites and
the spare blocks are those of `Recovery.keySwitchContext`; the framing of the first opening, unless
the entries are `rustOpeningEntries`. The caps of the searches are the model's. -/
theorem keySwitchKey_firstUpperSpare_publication_exact_lanePads_finite_security_of_relation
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
    (prover : (keySwitchKeyFirstUpperSpareAttempt X enc (chk := PublicCheck.exact keySwitchS)
        slackBits
      (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis RustBasis.dual
      RustBasis.rho g data R.slots.size (fun _ => limbs R) gate (fun _ => circuit F128 R) gateWeight
      bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr)
      (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ Satisfies x w).Ω →
      Digest → Blake2sComp (Option ByteArray))
    (hmatch : (keySwitchKeyFirstUpperSpareAttempt X enc (chk := PublicCheck.exact keySwitchS)
        slackBits
      (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis RustBasis.dual
      RustBasis.rho g data R.slots.size (fun _ => limbs R) gate (fun _ => circuit F128 R) gateWeight
      bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr)
      (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ Satisfies x w).Matches prover grp) :
    EventClose
      ((keySwitchKeyFirstUpperSpareAttempt X enc (chk := PublicCheck.exact keySwitchS) slackBits
        (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis
        RustBasis.dual RustBasis.rho g data R.slots.size (fun _ => limbs R) gate
        (fun _ => circuit F128 R) gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO)
        (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ Satisfies
        x w).bytesLaw pre prover post)
      (keySwitchKeyFirstUpperSpareProfileSimGameChk X.sp X.sites enc (chk := PublicCheck.exact
          keySwitchS)
          slackBits
        (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis
        RustBasis.dual RustBasis.rho g data R.slots.size (fun _ => limbs R) gate
        (fun _ => circuit F128 R) gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO)
        (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ x 1 pre
        (encodedPost grp post))
      (2 / 10 ^ 30 + 1 / 2 ^ 152 + 1 / 2 ^ 152) :=
  keySwitchKey_firstUpperSpare_publication_exact_lanePads_finite_security_of_facts X enc henc
      slackBits
      fq2 _ _ _ _
    g data _ _ _ _ gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃
    hf₁ hf₂ hf₃ (keySwitchKeyCircuitFacts_of_relation (Spec.checkRelation_eq_ok.mp hR).2 facts) hw
    hpre hpost hQ₁ hQ₃ grp prover hmatch

end RelationFirstUpper

section SatisfiesFirstUpper

variable (X : KeySwitchSpare)

variable (enc : PlainOpening → List Transcript.Entry)
  (henc : ∀ o, Short (enc o))

variable {Stmt Wit : Type} (slackBits : ℕ) (fq2 : Block → Fp64.Fq2) (g : F128ˣ)

include henc in
/-- **One key switch authorization publication by a byte prover in the order of the Rust with spare
blocks, from the satisfaction predicate of the specification: within `2601 / 10 ^ 4 + 1 / 2 ^ 152 +
1 / 2 ^ 152` of the simulator, at the pruned check.** The statement of
`keySwitchKey_firstUpperEnc_publication_finite_security_of_satisfies` for the attempt
`keySwitchKeyFirstUpperSpareAttempt` and the simulator
`keySwitchKeyFirstUpperSpareProfileSimGameChk` at the sites and the spare blocks of the record `X`.
The hypotheses left are `hR`, `hplain`, `ksSatisfies` for the pair, the short framers, the budgets
of the observer and `Matches`. `Matches` is proved for no byte prover. Not claimed: that the prover
of the Rust is the prover of these games; which block of the transcript of the Rust is a spare
block; anything on soundness.

A reader may conclude only what the statement named above gives, for games with spare blocks: a byte
prover that matches the attempt of these games is within this bound of a simulator that reads the
statement alone. The differences from the transcript of the Rust that are left, by reading both
sources and not by a theorem: prime sampling; the digest of the reduction transcript handed to the
ring switch; Fp64 sampling; the absorbs that are not messages, for which the headers, the framers
and the serialisations are parameters; the context sample of the ring switch, unless the sites and
the spare blocks are those of `Recovery.keySwitchContext`; the framing of the first opening, unless
the entries are `rustOpeningEntries`. The caps of the searches are the model's. -/
theorem keySwitchKey_firstUpperSpare_publication_finite_security_of_satisfies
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
    (prover : (keySwitchKeyFirstUpperSpareAttempt X enc (chk := PublicCheck.pruned keySwitchS)
        slackBits
      (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis RustBasis.dual
      RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R)
      (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R)
      gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
      (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃
      (ksSatisfies s e inst inputs grid values) x w).Ω →
      Digest → Blake2sComp (Option ByteArray))
    (hmatch : (keySwitchKeyFirstUpperSpareAttempt X enc (chk := PublicCheck.pruned keySwitchS)
        slackBits
      (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis RustBasis.dual
      RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R)
      (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R)
      gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
      (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃
      (ksSatisfies s e inst inputs grid values) x w).Matches prover grp) :
    EventClose
      ((keySwitchKeyFirstUpperSpareAttempt X enc (chk := PublicCheck.pruned keySwitchS) slackBits
        (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis
        RustBasis.dual RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R)
        (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R)
        gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
        (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃
        (ksSatisfies s e inst inputs grid values) x w).bytesLaw pre prover post)
      (keySwitchKeyFirstUpperSpareProfileSimGameChk X.sp X.sites enc (chk := PublicCheck.pruned
          keySwitchS)
          slackBits
        (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis
        RustBasis.dual RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R)
        (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R)
        gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
        (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ x 1 pre (encodedPost grp post))
      (2601 / 10 ^ 4 + 1 / 2 ^ 152 + 1 / 2 ^ 152) :=
  keySwitchKey_firstUpperSpare_publication_finite_security_of_relation X enc henc slackBits fq2 g
      (gridData grid)
    (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) gateWeight bindWeight paths₁
    paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃
    (Satisfies := ksSatisfies s e inst inputs grid values) hf₁ hf₂ hf₃ hR
    (keySwitchKeyRelationFacts_of_holds (Satisfies := ksSatisfies s e inst inputs grid values)
      (data := gridData grid) (ksPublic R inst) hplain (Spec.checkRelation_eq_ok.mp hR).2
      (fun _ _ h => holds_of_satisfies (Spec.checkRelation_eq_ok.mp hR).1 hplain h))
    hw hpre hpost hQ₁ hQ₃ grp prover hmatch

include henc in
/-- **One key switch authorization publication by a byte prover in the order of the Rust with spare
blocks, from the satisfaction predicate of the specification: within `2 / 10 ^ 30 + 1 / 2 ^ 152 + 1
/ 2 ^ 152` of the simulator, at the exact check.** The statement of
`keySwitchKey_firstUpperEnc_publication_exact_lanePads_finite_security_of_satisfies` for the attempt
`keySwitchKeyFirstUpperSpareAttempt` and the simulator
`keySwitchKeyFirstUpperSpareProfileSimGameChk` at the sites and the spare blocks of the record `X`.
The hypotheses left are `hR`, `hplain`, `ksSatisfies` for the pair, the short framers, the budgets
of the observer and `Matches`. `Matches` is proved for no byte prover. Not claimed: that the prover
of the Rust is the prover of these games; which block of the transcript of the Rust is a spare
block; anything on soundness.

A reader may conclude only what the statement named above gives, for games with spare blocks: a byte
prover that matches the attempt of these games is within this bound of a simulator that reads the
statement alone. The differences from the transcript of the Rust that are left, by reading both
sources and not by a theorem: prime sampling; the digest of the reduction transcript handed to the
ring switch; Fp64 sampling; the absorbs that are not messages, for which the headers, the framers
and the serialisations are parameters; the context sample of the ring switch, unless the sites and
the spare blocks are those of `Recovery.keySwitchContext`; the framing of the first opening, unless
the entries are `rustOpeningEntries`. The caps of the searches are the model's. -/
theorem keySwitchKey_firstUpperSpare_publication_exact_lanePads_finite_security_of_satisfies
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
    (prover : (keySwitchKeyFirstUpperSpareAttempt X enc (chk := PublicCheck.exact keySwitchS)
        slackBits
      (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis RustBasis.dual
      RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R)
      (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R)
      gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
      (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃
      (ksSatisfies s e inst inputs grid values) x w).Ω →
      Digest → Blake2sComp (Option ByteArray))
    (hmatch : (keySwitchKeyFirstUpperSpareAttempt X enc (chk := PublicCheck.exact keySwitchS)
        slackBits
      (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis RustBasis.dual
      RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R)
      (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R)
      gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
      (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃
      (ksSatisfies s e inst inputs grid values) x w).Matches prover grp) :
    EventClose
      ((keySwitchKeyFirstUpperSpareAttempt X enc (chk := PublicCheck.exact keySwitchS) slackBits
        (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis
        RustBasis.dual RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R)
        (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R)
        gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
        (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃
        (ksSatisfies s e inst inputs grid values) x w).bytesLaw pre prover post)
      (keySwitchKeyFirstUpperSpareProfileSimGameChk X.sp X.sites enc (chk := PublicCheck.exact
          keySwitchS)
          slackBits
        (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis
        RustBasis.dual RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R)
        (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R)
        gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
        (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ x 1 pre (encodedPost grp post))
      (2 / 10 ^ 30 + 1 / 2 ^ 152 + 1 / 2 ^ 152) :=
  keySwitchKey_firstUpperSpare_publication_exact_lanePads_finite_security_of_relation X enc henc
      slackBits fq2 g
    (gridData grid) (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) gateWeight
    bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃
    (Satisfies := ksSatisfies s e inst inputs grid values) hf₁ hf₂ hf₃ hR
    (keySwitchKeyRelationFacts_of_holds (Satisfies := ksSatisfies s e inst inputs grid values)
      (data := gridData grid) (ksPublic R inst) hplain (Spec.checkRelation_eq_ok.mp hR).2
      (fun _ _ h => holds_of_satisfies (Spec.checkRelation_eq_ok.mp hR).1 hplain h))
    hw hpre hpost hQ₁ hQ₃ grp prover hmatch

/-- **One publication at key switch authorization with the first opening framed as the Rust frames
it and spare blocks, at the pruned check.** The statement of
`keySwitchKey_rustOpening_publication_finite_security_of_satisfies` at the sites and the spare
blocks of the record `X`: `keySwitchKey_firstUpperSpare_publication_finite_security_of_satisfies` at
`rustOpeningEntries`. The framers and the headers stay parameters. `Matches` is proved for no byte
prover. Not claimed: that the prover of the Rust is the prover of these games; which block of the
transcript of the Rust is a spare block; anything on soundness.

A reader may conclude only what the statement named above gives, for games with spare blocks: a byte
prover that matches the attempt of these games is within this bound of a simulator that reads the
statement alone. The differences from the transcript of the Rust that are left, by reading both
sources and not by a theorem: prime sampling; the digest of the reduction transcript handed to the
ring switch; Fp64 sampling; the absorbs that are not messages, for which the headers, the framers
and the serialisations are parameters; the context sample of the ring switch, unless the sites and
the spare blocks are those of `Recovery.keySwitchContext`; the framing of the first opening, unless
the entries are `rustOpeningEntries`. The caps of the searches are the model's. -/
theorem keySwitchKey_rustOpeningSpare_publication_finite_security_of_satisfies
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
    (prover : (keySwitchKeyFirstUpperSpareAttempt X rustOpeningEntries
      (chk := PublicCheck.pruned keySwitchS) slackBits
      (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis RustBasis.dual
      RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R)
      (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R)
      gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
      (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃
      (ksSatisfies s e inst inputs grid values) x w).Ω →
      Digest → Blake2sComp (Option ByteArray))
    (hmatch : (keySwitchKeyFirstUpperSpareAttempt X rustOpeningEntries
      (chk := PublicCheck.pruned keySwitchS) slackBits
      (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis RustBasis.dual
      RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R)
      (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R)
      gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
      (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃
      (ksSatisfies s e inst inputs grid values) x w).Matches prover grp) :
    EventClose
      ((keySwitchKeyFirstUpperSpareAttempt X rustOpeningEntries
        (chk := PublicCheck.pruned keySwitchS) slackBits
        (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis
        RustBasis.dual RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R)
        (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R)
        gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
        (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃
        (ksSatisfies s e inst inputs grid values) x w).bytesLaw pre prover post)
      (keySwitchKeyFirstUpperSpareProfileSimGameChk X.sp X.sites rustOpeningEntries
        (chk := PublicCheck.pruned keySwitchS)
          slackBits
        (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis
        RustBasis.dual RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R)
        (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R)
        gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
        (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ x 1 pre (encodedPost grp post))
      (2601 / 10 ^ 4 + 1 / 2 ^ 152 + 1 / 2 ^ 152) := by
  apply keySwitchKey_firstUpperSpare_publication_finite_security_of_satisfies X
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
it and spare blocks, at the exact check.** The statement of
`keySwitchKey_rustOpening_publication_exact_lanePads_finite_security_of_satisfies` at the sites and
the spare blocks of the record `X`:
`keySwitchKey_firstUpperSpare_publication_exact_lanePads_finite_security_of_satisfies` at
`rustOpeningEntries`. The framers and the headers stay parameters. `Matches` is proved for no byte
prover. Not claimed: that the prover of the Rust is the prover of these games; which block of the
transcript of the Rust is a spare block; anything on soundness.

A reader may conclude only what the statement named above gives, for games with spare blocks: a byte
prover that matches the attempt of these games is within this bound of a simulator that reads the
statement alone. The differences from the transcript of the Rust that are left, by reading both
sources and not by a theorem: prime sampling; the digest of the reduction transcript handed to the
ring switch; Fp64 sampling; the absorbs that are not messages, for which the headers, the framers
and the serialisations are parameters; the context sample of the ring switch, unless the sites and
the spare blocks are those of `Recovery.keySwitchContext`; the framing of the first opening, unless
the entries are `rustOpeningEntries`. The caps of the searches are the model's. -/
theorem keySwitchKey_rustOpeningSpare_publication_exact_lanePads_finite_security_of_satisfies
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
    (prover : (keySwitchKeyFirstUpperSpareAttempt X rustOpeningEntries
      (chk := PublicCheck.exact keySwitchS) slackBits
      (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis RustBasis.dual
      RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R)
      (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R)
      gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
      (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃
      (ksSatisfies s e inst inputs grid values) x w).Ω →
      Digest → Blake2sComp (Option ByteArray))
    (hmatch : (keySwitchKeyFirstUpperSpareAttempt X rustOpeningEntries
      (chk := PublicCheck.exact keySwitchS) slackBits
      (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis RustBasis.dual
      RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R)
      (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R)
      gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
      (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃
      (ksSatisfies s e inst inputs grid values) x w).Matches prover grp) :
    EventClose
      ((keySwitchKeyFirstUpperSpareAttempt X rustOpeningEntries
        (chk := PublicCheck.exact keySwitchS) slackBits
        (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis
        RustBasis.dual RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R)
        (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R)
        gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
        (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃
        (ksSatisfies s e inst inputs grid values) x w).bytesLaw pre prover post)
      (keySwitchKeyFirstUpperSpareProfileSimGameChk X.sp X.sites rustOpeningEntries
        (chk := PublicCheck.exact keySwitchS)
          slackBits
        (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis
        RustBasis.dual RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R)
        (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R)
        gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
        (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) f₁ f₂ f₃ x 1 pre (encodedPost grp post))
      (2 / 10 ^ 30 + 1 / 2 ^ 152 + 1 / 2 ^ 152) := by
  apply keySwitchKey_firstUpperSpare_publication_exact_lanePads_finite_security_of_satisfies X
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
