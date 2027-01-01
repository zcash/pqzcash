module

public import PQZcash.Hinoki.ZK.KeyOpeningRomPlain
public import PQZcash.Hinoki.ZK.KeySwitchOrchard.PlainRom

@[expose] public section

/-!
# Zero knowledge in the random-oracle model at the opening of the Orchard key switch

`KeyOpeningRomPlain.lean` bounds the distance between `keyPlainRealGame` and `keyPlainSimGame`
for any opening of a key (`key_rom_successOnly_finite_security`) and evaluates the bound at the
five keys of `KeyOpening.lean`. This file evaluates it at the opening of the Orchard key switch
(`KeySwitchOrchard/Opening.lean`): the two games, the bound in closed form, and the numeral
`1 / 2 ^ 149` for at most `2 ^ 10` attempts and `2 ^ 64` queries to each oracle in each phase of
the observer. No proof of a general theorem is repeated.

This is statement 3 of three that are kept apart. The first tree has no salts, and each attempt
draws one seed for the salts of the second tree.

## The numbers

| | `keySwitchOrchard` |
| --- | --- |
| Trees | `2 ^ 19`, `2 ^ 18` columns |
| Squeezes of the binding points and the opening | 231 |
| Blocks of an attempt, at most | 114427094 |
| `c * X * (2 ^ 23 + 8 * Tt)`, at most | `2 ^ 107` |
| Distance of the games, at most | `1 / 2 ^ 149` |

The constants `H = 19`, `M = 2 ^ 21` and `A = 2 ^ 23` of the general theorem are those of
IronwoodJoinSplit with five inputs, which has trees of the same sizes.

## What stays a hypothesis

**The profile is a parameter here.** `TF`, the facts on the steps of the clear prover with
tables, is proved for no Hinoki circuit. `hT`, the sizes of the sites of the step list, is not a
site-by-site reading of the Rust. The others are `hblocks` or `hdata`, `hall₀`, the lengths of
the encodings, `hn`, a satisfying witness and the budgets. `KeySwitchOrchard/ProfileRom.lean`
fixes the profile of the key.

The statements are about two games of the model. The geometry is a literal copied from a key
probe, there is no trace capture of this key, and no theorem says that a Rust prover plays
`keySwitchOrchardRealGame`.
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


section KeySwitchOrchard

variable (R₀ : HeaderReading Stmt HC Hd header Geometry.keySwitchOrchard)
  {P : Compiled p Fp Fq2 Stmt (Hd × (Fin Geometry.keySwitchOrchard.pins → F128))
    (Fin Geometry.keySwitchOrchard.pins → F128)}
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 19 + 2 ^ 18)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.keySwitchOrchard.pins → F128) (Chunk (sorts Fp Fq2)) F128 →
    List UInt8)
  (Src : Source p Fp Fq2 Stmt (Hd × (Fin Geometry.keySwitchOrchard.pins → F128))
    (Fin Geometry.keySwitchOrchard.pins → F128))

/-- **The real game at the Orchard key switch.** `keyPlainRealGame` at `Geometry.keySwitchOrchard`,
the placement `keySwitchOrchardS`, the layout `keySwitchOrchardLayout` and the pivots
`keySwitchOrchardPiv`, with trees of `2 ^ 19` and `2 ^ 18` columns, the caps `64` of the two loops
of the positions and wide challenges of `64` blocks, the cap `128` of the searches that have none in
the Rust, and the bits `keySwitchOrchardBits` of the 18 searches of the opening. The sites `T` of
the step list are a parameter. -/
noncomputable def keySwitchOrchardRealGame
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 979)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit
      (Hd × (Fin Geometry.keySwitchOrchard.pins → F128)) (Fin Geometry.keySwitchOrchard.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (x : Stmt) (w : Wit) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  keyPlainRealGame R₀ fq2 64 19 18 64 64 keySwitchOrchard_queries₀_le keySwitchOrchard_queries₁_le
      Why
    (keySwitchOrchardLayout p P.witnessWords hblocks) keySwitchOrchardPiv paths₁ paths₂ ser serO Src
        T
    128 keySwitchOrchardBits stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w c pre post

/-- **The simulated game at the Orchard key switch.** `keyPlainSimGame` at the
parameters of `keySwitchOrchardRealGame`. Neither a witness nor a relation is an argument. -/
noncomputable def keySwitchOrchardSimGame
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 979) (x : Stmt)
    (c : ℕ) (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    PMF (Option γ) :=
  keyPlainSimGame R₀ fq2 64 19 18 64 64 keySwitchOrchard_queries₀_le keySwitchOrchard_queries₁_le
      Why
    (keySwitchOrchardLayout p P.witnessWords hblocks) keySwitchOrchardPiv paths₁ paths₂ ser serO T
        128
    keySwitchOrchardBits stmt head hdr hdrO₁ hdrO₂ frame x c pre post

/-- **Zero knowledge of the designed prover in the random-oracle model at the Orchard key switch,
for a step list with given sizes.** For every profile `p` and compiled relation whose committed
words fill `979` blocks of 128 words (`hblocks`), every pair `x`, `w` that satisfies `Sat`, and
sites `T` of the step list with `cbits.length` searches of the compact proof and `nc` searches of
the circuit transcript: `keySwitchOrchardRealGame` and `keySwitchOrchardSimGame` give every event
probabilities that differ by at most `c * X * (2 ^ 23 + 8 * Tt) / 2 ^ 256`, with
`X = Q₁ + Q₃ + c * (Tt + 2 ^ 21)`. `Tt` is any bound on the blocks of one attempt (`hTt`): `R₀.nh`
header samples and the samples of the step list of `p`, `231` squeezes of the binding points and the
opening, the digests and the roots of the streams, and the blocks of the searches.

This is statement 3 of three, `key_rom_successOnly_finite_security` at this opening, with the sizes
of the opening proved (`keySwitchOrchard_openSized`) and the conditions of the first tree without
salts proved (`keySwitchOrchard_leafRoom`, `keySwitchOrchard_squeezes`, `columnGuess_small`). **The
profile is a parameter, and what the theorem needs of it are hypotheses**: `TF`, the facts on the
steps of the clear prover with tables, proved here for no circuit; `hT`, the sizes of the sites of
the step list, which are not a site-by-site reading of the Rust. The others: `hall₀`; the lengths
`hser`, `hserO`, `hstmt`, `hhead`, `hhdr`, `hhdrO₁`, `hhdrO₂`, `hframe`; `hsize`; `hX`; the budgets.

Where each number is read from.

* The geometry `Geometry.keySwitchOrchard` (`37` and `28` positions, the DEEP counts, `1003` final
  words) and the trees of `2 ^ 19` and `2 ^ 18` columns follow the DKT26 policy on the occupied
  prefix of `128384` words with 3072 pad words (`Spec.policy_key_switch_orchard`,
  `KeySwitchOrchard/Opening.lean`), as the key probe of common `a71b2fe4` measured.
* The bits `keySwitchOrchardBits`: the DKT26 levels at the occupied words of the key
  (`policyBits_keySwitchOrchard`), with 14 bits per fold at level 0 and 12 at level 1, as the key
  probe of common `a71b2fe4` measured (`KeySwitchOrchard/Sites.lean`).
* The placement `keySwitchOrchardS`: the fixed placement with its region of 3072 words, the design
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
theorem keySwitchOrchard_rom_successOnly_finite_security
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 979)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit
      (Hd × (Fin Geometry.keySwitchOrchard.pins → F128)) (Fin Geometry.keySwitchOrchard.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.keySwitchOrchard.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 64 19 18 64 64
        keySwitchOrchard_queries₀_le keySwitchOrchard_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64) {Tt : ℕ}
    (hTt : keyBlocks cbits.length nc 18 128 keySwitchOrchardBits
      (R₀.nh + nRounds (kind p) rustCnt (schedule p) + 231) ≤ Tt)
    (hsize : Tt ≤ 2 ^ 64) {x : Stmt} {w : Wit} (hw : Sat x w) (c Q₁ Q₃ : ℕ)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ Q₁) (hQ₃ : ∀ j, q₃ j ≤ Q₃)
    (hX : Q₁ + Q₃ + c * (Tt + 2 ^ 21) ≤ 2 ^ 236) :
    EventClose
      (keySwitchOrchardRealGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
          Src
        hblocks Cm M₀ Sat x w c pre post)
      (keySwitchOrchardSimGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
        hblocks x c pre post)
      (((c * (Q₁ + Q₃ + c * (Tt + 2 ^ 21)) * (2 ^ 23 + 8 * Tt) : ℕ) : ℝ≥0∞) / 2 ^ 256) := by
  have e : R₀.nh + Geometry.keySwitchOrchard.pins + nRounds (kind p) rustCnt (schedule p) + 35 + 66
      +
      128 = R₀.nh + nRounds (kind p) rustCnt (schedule p) + 231 := by
    have h2 : Geometry.keySwitchOrchard.pins = 2 := rfl
    omega
  exact key_rom_successOnly_finite_security R₀ fq2 64 19 18 64 64 keySwitchOrchard_queries₀_le
    keySwitchOrchard_queries₁_le Why _ _ paths₁ paths₂ ser serO Src T 128 keySwitchOrchardBits stmt
        head hdr
    hdrO₁ hdrO₂ frame keySwitchOrchard_leafRoom (by norm_num) ⟨0, by decide⟩ rfl
    (keySwitchOrchard_squeezes 0).2.2.2 (columnGuess_small (by decide)) Cm M₀ Sat TF hall₀ (by
        decide)
    hser hserO keySwitchOrchard_openSized hT
    (fun i => (keySwitchOrchardBits_le i).trans_lt (by norm_num)) hstmt hhead hhdr hhdrO₁ hhdrO₂
        hframe
    (by rw [e]; exact hTt) hsize (H := 19) (M := 2 ^ 21) (A := 2 ^ 23) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hw c Q₁ Q₃ hpre hpost hQ₁ hQ₃
    ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hX)).trans (by norm_num))

/-- **The Orchard key switch, for a step list of at most the sizes of the key: the real game and the
simulated game of the designed prover are within `1 / 2 ^ 149`, for at most `2 ^ 10` attempts and an
observer that asks each oracle at most `2 ^ 64` times before the proof and `2 ^ 64` times after
it.** `keySwitchOrchard_rom_successOnly_finite_security` with its distance evaluated, for a step
list with at most `395` searches of the compact proof and at most `44` of the circuit transcript
(`hcb`, `hnc`) and at most `2 ^ 16` samples of the header reading and the step list together (`hn`).
Then an attempt reads at most `114427094` blocks (`keySwitchOrchard_keyBlocks`), and
`c * X * (2 ^ 23 + 8 * Tt)` is at most `2 ^ 107`. The number is a bound that is proved, not the
distance of the two games.

**The bounds `hcb`, `hnc` fix counts of searches, not a profile**: `p` is a parameter, `TF` and `hT`
are hypotheses, and no theorem says that the relation of this key has a profile and sites that
satisfy them. The readings, the scope and what is not shown are those of
`keySwitchOrchard_rom_successOnly_finite_security`. -/
theorem keySwitchOrchard_rom_numeric_successOnly_finite_security_of_le
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 979)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit
      (Hd × (Fin Geometry.keySwitchOrchard.pins → F128)) (Fin Geometry.keySwitchOrchard.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.keySwitchOrchard.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 64 19 18 64 64
        keySwitchOrchard_queries₀_le keySwitchOrchard_queries₁_le p).laws Sat)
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
      (keySwitchOrchardRealGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
          Src
        hblocks Cm M₀ Sat x w c pre post)
      (keySwitchOrchardSimGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
        hblocks x c pre post)
      (1 / 2 ^ 149) := by
  have h16 : (2 : ℕ) ^ 16 = 65536 := by norm_num
  have hTt : keyBlocks cbits.length nc 18 128 keySwitchOrchardBits
      (R₀.nh + nRounds (kind p) rustCnt (schedule p) + 231) ≤ 114427094 := by
    refine ((keyBlocks_mono 18 128 keySwitchOrchardBits hcb hnc le_rfl).trans_eq
      (keySwitchOrchard_keyBlocks _)).trans ?_
    omega
  exact (keySwitchOrchard_rom_successOnly_finite_security fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame
      R₀
    paths₁ paths₂ ser serO Src hblocks Cm M₀ Sat TF hall₀ hser hserO hT hstmt hhead hhdr hhdrO₁
    hhdrO₂ hframe hTt (by norm_num) hw c (2 ^ 64) (2 ^ 64) hpre hpost hQ₁ hQ₃
    ((Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _).trans (by norm_num))).mono
    (key_numeric_error_bound_le hc (e := 107) (by norm_num) (by norm_num))

/-- **The Orchard key switch: the real game and the simulated game of the designed prover are within
`1 / 2 ^ 149`**, for at most `2 ^ 10` attempts and `2 ^ 64` queries to each oracle before and after
the proof. `keySwitchOrchard_rom_numeric_successOnly_finite_security_of_le` at the sizes of this
key: `125201` data words (`hdata`), which fill the `979` blocks of the opening, and `457` searches,
`395` of the compact proof (`hcb`), 18 of the opening and `44` of the circuit transcript (`hT`).

The three numbers are measurements of the production key and of one honest proof of it at common
`a71b2fe4` (`KeySizes.keySwitchOrchard`, `KeySwitchOrchard/Sites.lean`). **They fix a data length
and counts of searches, not a profile**: `p` is a parameter, `TF` (the facts on the steps of the
clear prover) and `hT` (the sizes of the sites of the step list) are hypotheses, and no theorem says
that the relation of this key has a profile and sites that satisfy them. The readings behind the
numbers of the opening, the scope and what is not shown are at
`keySwitchOrchard_rom_successOnly_finite_security`. -/
theorem keySwitchOrchard_rom_numeric_successOnly_finite_security
    (hdata : dataWords p P.witnessWords = 125201)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit
      (Hd × (Fin Geometry.keySwitchOrchard.pins → F128)) (Fin Geometry.keySwitchOrchard.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.keySwitchOrchard.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 64 19 18 64 64
        keySwitchOrchard_queries₀_le keySwitchOrchard_queries₁_le p).laws Sat)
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
      (keySwitchOrchardRealGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
          Src
        (congrArg (fun n => (n + 127) / 128) hdata) Cm M₀ Sat x w c pre post)
      (keySwitchOrchardSimGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
        (congrArg (fun n => (n + 127) / 128) hdata) x c pre post)
      (1 / 2 ^ 149) :=
  keySwitchOrchard_rom_numeric_successOnly_finite_security_of_le fq2 Why T stmt head hdr hdrO₁ hdrO₂
      frame
    R₀ paths₁ paths₂ ser serO Src
    (congrArg (fun n => (n + 127) / 128) hdata) Cm M₀ Sat TF hall₀ hser hserO hT hcb.le le_rfl hn
    hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hc hpre hpost hQ₁ hQ₃

end KeySwitchOrchard

end Sizes

end Recovery

end PQZcash.Hinoki.ZK
