module

public import PQZcash.Hinoki.ZK.KeyOpeningRomPlain
public import PQZcash.Hinoki.ZK.KeySwitchValidity.PlainRom

@[expose] public section

/-!
# Zero knowledge in the random-oracle model at the opening of the key switch validity

`KeyOpeningRomPlain.lean` bounds the distance between `keyPlainRealGame` and `keyPlainSimGame`
for any opening of a key (`key_rom_successOnly_finite_security`) and evaluates the bound at the
five keys of `KeyOpening.lean`. This file evaluates it at the opening of the key switch validity
(`KeySwitchValidity/Opening.lean`): the two games, the bound in closed form, and the numeral
`1 / 2 ^ 149` for at most `2 ^ 10` attempts and `2 ^ 64` queries to each oracle in each phase of
the observer. No proof of a general theorem is repeated.

This is statement 3 of three that are kept apart. The first tree has no salts, and each attempt
draws one seed for the salts of the second tree.

## The numbers

| | `keySwitchValidity` |
| --- | --- |
| Trees | `2 ^ 19`, `2 ^ 17` columns |
| Squeezes of the binding points and the opening | 239 |
| Blocks of an attempt, at most | 113968368 |
| `c * X * (2 ^ 23 + 8 * Tt)`, at most | `2 ^ 107` |
| Distance of the games, at most | `1 / 2 ^ 149` |

The constants `H = 19`, `M = 2 ^ 21` and `A = 2 ^ 23` of the general theorem are those used at
IronwoodJoinSplit with five inputs and at the Orchard key switch, whose second tree has `2 ^ 18`
columns. They are upper bounds, and they hold at the smaller second tree of this key.

## What stays a hypothesis

**The profile is a parameter here.** `TF`, the facts on the steps of the clear prover with
tables, is proved for no Hinoki circuit. `hT`, the sizes of the sites of the step list, is not a
site-by-site reading of the Rust. The others are `hblocks` or `hdata`, `hall₀`, the lengths of
the encodings, `hn`, a satisfying witness and the budgets. `KeySwitchValidity/ProfileRom.lean`
fixes the profile of the key.

The statements are about two games of the model. The geometry is a literal copied from a key
probe, there is no trace capture of this key, and no theorem says that a Rust prover plays
`keySwitchValidityRealGame`.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder
  GoodProb LeafRank
open scoped ENNReal


section Sizes

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd : Type} {p : Profile} {header : Stmt → HC → Hd}
  (fq2 : Block → Fq2) (Why : Type) {Aux γ : Type} (T : StepSites) (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))


section KeySwitchValidity

variable (R₀ : HeaderReading Stmt HC Hd header Geometry.keySwitchValidity)
  {P : Compiled p Fp Fq2 Stmt (Hd × (Fin Geometry.keySwitchValidity.pins → F128))
    (Fin Geometry.keySwitchValidity.pins → F128)}
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 19 + 2 ^ 17)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.keySwitchValidity.pins → F128) (Chunk (sorts Fp Fq2)) F128 →
    List UInt8)
  (Src : Source p Fp Fq2 Stmt (Hd × (Fin Geometry.keySwitchValidity.pins → F128))
    (Fin Geometry.keySwitchValidity.pins → F128))

/-- **The real game at the key switch validity.** `keyPlainRealGame` at
`Geometry.keySwitchValidity`, the placement `keySwitchValidityS`, the layout
`keySwitchValidityLayout` and the pivots `keySwitchValidityPiv`, with trees of `2 ^ 19` and `2 ^ 17`
columns, the caps `64` of the two loops of the positions and wide challenges of `64` blocks, the cap
`128` of the searches that have none in the Rust, and the bits `keySwitchValidityBits` of the 20
searches of the opening. The sites `T` of the step list are a parameter. -/
noncomputable def keySwitchValidityRealGame
    (hblocks : (dataWords p P.witnessWords + 255) / 256 = 451)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit
      (Hd × (Fin Geometry.keySwitchValidity.pins → F128)) (Fin Geometry.keySwitchValidity.pins →
          F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (x : Stmt) (w : Wit) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  keyPlainRealGame R₀ fq2 64 19 17 64 64 keySwitchValidity_queries₀_le keySwitchValidity_queries₁_le
      Why
    (keySwitchValidityLayout p P.witnessWords hblocks) keySwitchValidityPiv paths₁ paths₂ ser serO
        Src
        T
    128 keySwitchValidityBits stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w c pre post

/-- **The simulated game at the key switch validity.** `keyPlainSimGame` at the
parameters of `keySwitchValidityRealGame`. Neither a witness nor a relation is an argument. -/
noncomputable def keySwitchValiditySimGame
    (hblocks : (dataWords p P.witnessWords + 255) / 256 = 451) (x : Stmt)
    (c : ℕ) (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    PMF (Option γ) :=
  keyPlainSimGame R₀ fq2 64 19 17 64 64 keySwitchValidity_queries₀_le keySwitchValidity_queries₁_le
      Why
    (keySwitchValidityLayout p P.witnessWords hblocks) keySwitchValidityPiv paths₁ paths₂ ser serO T
        128
    keySwitchValidityBits stmt head hdr hdrO₁ hdrO₂ frame x c pre post

/-- **Zero knowledge of the designed prover in the random-oracle model at the key switch validity,
for a step list with given sizes.** For every profile `p` and compiled relation whose committed
words fill `451` blocks of 256 words (`hblocks`), every pair `x`, `w` that satisfies `Sat`, and
sites `T` of the step list with `cbits.length` searches of the compact proof and `nc` searches of
the circuit transcript: `keySwitchValidityRealGame` and `keySwitchValiditySimGame` give every event
probabilities that differ by at most `c * X * (2 ^ 23 + 8 * Tt) / 2 ^ 256`, with
`X = Q₁ + Q₃ + c * (Tt + 2 ^ 21)`. `Tt` is any bound on the blocks of one attempt (`hTt`): `R₀.nh`
header samples and the samples of the step list of `p`, `239` squeezes of the binding points and the
opening, the digests and the roots of the streams, and the blocks of the searches.

This is statement 3 of three, `key_rom_successOnly_finite_security` at this opening, with the sizes
of the opening proved (`keySwitchValidity_openSized`) and the conditions of the first tree without
salts proved (`keySwitchValidity_leafRoom`, `keySwitchValidity_squeezes`, `columnGuess_small`).
**The profile is a parameter, and what the theorem needs of it are hypotheses**: `TF`, the facts on
the steps of the clear prover with tables, proved here for no circuit; `hT`, the sizes of the sites
of the step list, which are not a site-by-site reading of the Rust. The others: `hall₀`; the lengths
`hser`, `hserO`, `hstmt`, `hhead`, `hhdr`, `hhdrO₁`, `hhdrO₂`, `hframe`; `hsize`; `hX`; the budgets.

Where each number is read from.

* The geometry `Geometry.keySwitchValidity` (`37` and `28` positions, the DEEP counts, `463` final
  words) and the trees of `2 ^ 19` and `2 ^ 17` columns follow the DKT26 policy on the occupied
  prefix of `118528` words with 3072 pad words, written for four folds at level 1
  (`policy_key_switch_validity` of `TraceRefinement/Internal/ZKWide.lean`,
  `KeySwitchValidity/Opening.lean`), as the key probe of common `a71b2fe4` measured.
* The bits `keySwitchValidityBits`: the DKT26 levels at the occupied words of the key
  (`policyBits_keySwitchValidity`), with 14 bits per fold at level 0 and 11 at level 1, as the key
  probe of common `a71b2fe4` measured (`KeySwitchValidity/Sites.lean`).
* The placement `keySwitchValidityS`: the fixed placement with its region of 3072 words, the design
  of `notes/fixed-placement.md`; the key probe of common `a71b2fe4` printed the same region, the
  same reserve of 1280 words and the same first block-pad block, 88. That the Rust places each
  pad where this placement does is not proved. The reject of every zero coin and the public check
  are of the model, not of the Rust.
* The sites of the opening, the step list of a profile and the decoder: readings at `aebabca8`, with
  the geometry and the profile as parameters.
* The hash suite: `8fd5d966`. The leaves of the first tree, without salts: `18b3a519`.
* The caps `64` and `128`, the wide challenges of `64` blocks and the pivots: the model.

The scope and what is not shown are those of `key_rom_successOnly_finite_security`: a success-only
view of one published proof, a statement fixed before the oracles are drawn, classical random
oracles, and no completeness. -/
theorem keySwitchValidity_rom_successOnly_finite_security
    (hblocks : (dataWords p P.witnessWords + 255) / 256 = 451)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit
      (Hd × (Fin Geometry.keySwitchValidity.pins → F128)) (Fin Geometry.keySwitchValidity.pins →
          F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.keySwitchValidity.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 64 19 17 64 64
        keySwitchValidity_queries₀_le keySwitchValidity_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64) {Tt : ℕ}
    (hTt : keyBlocks cbits.length nc 20 128 keySwitchValidityBits
      (R₀.nh + nRounds (kind p) rustCnt (schedule p) + 239) ≤ Tt)
    (hsize : Tt ≤ 2 ^ 64) {x : Stmt} {w : Wit} (hw : Sat x w) (c Q₁ Q₃ : ℕ)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ Q₁) (hQ₃ : ∀ j, q₃ j ≤ Q₃)
    (hX : Q₁ + Q₃ + c * (Tt + 2 ^ 21) ≤ 2 ^ 236) :
    EventClose
      (keySwitchValidityRealGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
          Src
        hblocks Cm M₀ Sat x w c pre post)
      (keySwitchValiditySimGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
        hblocks x c pre post)
      (((c * (Q₁ + Q₃ + c * (Tt + 2 ^ 21)) * (2 ^ 23 + 8 * Tt) : ℕ) : ℝ≥0∞) / 2 ^ 256) := by
  have e : R₀.nh + Geometry.keySwitchValidity.pins + nRounds (kind p) rustCnt (schedule p) + 35 + 66
      + 136 = R₀.nh + nRounds (kind p) rustCnt (schedule p) + 239 := by
    have h2 : Geometry.keySwitchValidity.pins = 2 := rfl
    omega
  exact key_rom_successOnly_finite_security R₀ fq2 64 19 17 64 64 keySwitchValidity_queries₀_le
    keySwitchValidity_queries₁_le Why _ _ paths₁ paths₂ ser serO Src T 128 keySwitchValidityBits
        stmt
        head hdr
    hdrO₁ hdrO₂ frame keySwitchValidity_leafRoom (by norm_num) ⟨0, by decide⟩ rfl
    (keySwitchValidity_squeezes 0).2.2.2 (columnGuess_small (by decide)) Cm M₀ Sat TF hall₀ (by
        decide)
    hser hserO keySwitchValidity_openSized hT
    (fun i => (keySwitchValidityBits_le i).trans_lt (by norm_num)) hstmt hhead hhdr hhdrO₁ hhdrO₂
        hframe
    (by rw [e]; exact hTt) hsize (H := 19) (M := 2 ^ 21) (A := 2 ^ 23) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hw c Q₁ Q₃ hpre hpost hQ₁ hQ₃
    ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hX)).trans (by norm_num))

/-- **The key switch validity, for a step list of at most the sizes of the key: the real game and
the simulated game of the designed prover are within `1 / 2 ^ 149`, for at most `2 ^ 10` attempts
and an observer that asks each oracle at most `2 ^ 64` times before the proof and `2 ^ 64` times
after it.** `keySwitchValidity_rom_successOnly_finite_security` with its distance evaluated, for a
step list with at most `395` searches of the compact proof and at most `44` of the circuit
transcript (`hcb`, `hnc`) and at most `2 ^ 16` samples of the header reading and the step list
together (`hn`). Then an attempt reads at most `113968368` blocks (`keySwitchValidity_keyBlocks`),
and `c * X * (2 ^ 23 + 8 * Tt)` is at most `2 ^ 107`. The number is a bound that is proved, not the
distance of the two games.

**The bounds `hcb`, `hnc` fix counts of searches, not a profile**: `p` is a parameter, `TF` and `hT`
are hypotheses, and no theorem says that the relation of this key has a profile and sites that
satisfy them. The readings, the scope and what is not shown are those of
`keySwitchValidity_rom_successOnly_finite_security`. -/
theorem keySwitchValidity_rom_numeric_successOnly_finite_security_of_le
    (hblocks : (dataWords p P.witnessWords + 255) / 256 = 451)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit
      (Hd × (Fin Geometry.keySwitchValidity.pins → F128)) (Fin Geometry.keySwitchValidity.pins →
          F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.keySwitchValidity.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 64 19 17 64 64
        keySwitchValidity_queries₀_le keySwitchValidity_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 395) (hnc : nc ≤ 44)
    (hn : R₀.nh + nRounds (kind p) rustCnt (schedule p) ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Sat x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    EventClose
      (keySwitchValidityRealGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
          Src
        hblocks Cm M₀ Sat x w c pre post)
      (keySwitchValiditySimGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
        hblocks x c pre post)
      (1 / 2 ^ 149) := by
  have h16 : (2 : ℕ) ^ 16 = 65536 := by norm_num
  have hTt : keyBlocks cbits.length nc 20 128 keySwitchValidityBits
      (R₀.nh + nRounds (kind p) rustCnt (schedule p) + 239) ≤ 113968368 := by
    refine ((keyBlocks_mono 20 128 keySwitchValidityBits hcb hnc le_rfl).trans_eq
      (keySwitchValidity_keyBlocks _)).trans ?_
    omega
  exact (keySwitchValidity_rom_successOnly_finite_security fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame
      R₀
    paths₁ paths₂ ser serO Src hblocks Cm M₀ Sat TF hall₀ hser hserO hT hstmt hhead hhdr hhdrO₁
    hhdrO₂ hframe hTt (by norm_num) hw c (2 ^ 64) (2 ^ 64) hpre hpost hQ₁ hQ₃
    ((Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _).trans (by norm_num))).mono
    (key_numeric_error_bound_le hc (e := 107) (by norm_num) (by norm_num))

/-- **The key switch validity: the real game and the simulated game of the designed prover are
within `1 / 2 ^ 149`**, for at most `2 ^ 10` attempts and `2 ^ 64` queries to each oracle before and
after the proof. `keySwitchValidity_rom_numeric_successOnly_finite_security_of_le` at the sizes of
this key: `115377` data words (`hdata`), which fill the `451` blocks of the opening, and `459`
searches, `395` of the compact proof (`hcb`), 20 of the opening and `44` of the circuit transcript
(`hT`).

The three numbers are measurements of the production key and of one honest proof of it at common
`a71b2fe4` (`KeySizes.keySwitchValidity`, `KeySwitchValidity/Sites.lean`). **They fix a data length
and counts of searches, not a profile**: `p` is a parameter, `TF` (the facts on the steps of the
clear prover) and `hT` (the sizes of the sites of the step list) are hypotheses, and no theorem says
that the relation of this key has a profile and sites that satisfy them. The readings behind the
numbers of the opening, the scope and what is not shown are at
`keySwitchValidity_rom_successOnly_finite_security`. -/
theorem keySwitchValidity_rom_numeric_successOnly_finite_security
    (hdata : dataWords p P.witnessWords = 115377)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit
      (Hd × (Fin Geometry.keySwitchValidity.pins → F128)) (Fin Geometry.keySwitchValidity.pins →
          F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.keySwitchValidity.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 64 19 17 64 64
        keySwitchValidity_queries₀_le keySwitchValidity_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {cbits : List ℕ} (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits 44)
    (hcb : cbits.length = 395)
    (hn : R₀.nh + nRounds (kind p) rustCnt (schedule p) ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Sat x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    EventClose
      (keySwitchValidityRealGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
          Src
        (congrArg (fun n => (n + 255) / 256) hdata) Cm M₀ Sat x w c pre post)
      (keySwitchValiditySimGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
        (congrArg (fun n => (n + 255) / 256) hdata) x c pre post)
      (1 / 2 ^ 149) :=
  keySwitchValidity_rom_numeric_successOnly_finite_security_of_le fq2 Why T stmt head hdr hdrO₁
      hdrO₂
      frame
    R₀ paths₁ paths₂ ser serO Src
    (congrArg (fun n => (n + 255) / 256) hdata) Cm M₀ Sat TF hall₀ hser hserO hT hcb.le le_rfl hn
    hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hc hpre hpost hQ₁ hQ₃

end KeySwitchValidity

end Sizes

end Recovery

end PQZcash.Hinoki.ZK
