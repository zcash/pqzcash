module

public import PQZcash.Hinoki.ZK.PlainColumnKeys
public import PQZcash.Hinoki.ZK.PlainWorkBound

@[expose] public section

/-!
# Zero knowledge in the random-oracle model, for the opening of any key

The statements of this file are on the games `keyPlainRealGame` and `keyPlainSimGame`
(`KeyPlainRom.lean`), whose first tree has no salts, as in the opening of BEEP of
`zakura-core/common` at `18b3a519`: the columns of level 0 are hashed without a salt and the first
opening publishes none, and each attempt draws one seed, for the salts of the tree of level 1.
They hold for every geometry, placement and data layout, at the openings of the four Recovery
keys and the key switch of `KeyOpening.lean`, with the fixed placement on the zero-suffix layout
of the Rust (a design; see the last item of "What is not shown"). Only the salts are those of
`18b3a519`; the other differences from the Rust are those that
`recovery_final_rom_successOnly_finite_security` lists.

Three statements are kept apart for the proof system. This file has the third only.

1. Hiding given the check: `KeyOpeningHiding.lean`. Exact, no probability.
2. Completeness of the retry policy: `KeyOpeningComplete.lean` for the pruned check alone,
   `KeyOpeningRomComplete.lean` for the hashed prover.
3. **Zero knowledge of the hashed prover in the random-oracle model** (here): the real game
   and a simulated game that takes no witness are close on every event.

## The profile is a parameter

The scope of this development is the proof system, not one circuit. The theorems here take
the profile `p`, the compiled relation `P`, the tables and the relation as parameters, and
what they need of them as hypotheses:

* `TF : TableFacts …`, the facts on the steps of the clear prover with tables. It is proved
  here for no circuit.
* `hT : T.Sized r cbits nc`, the sizes of the sites `T` of the step list: `r` blocks of
  streams, the samples of the step list of `p`; `cbits.length` searches of the compact proof;
  `nc` searches of the circuit transcript. **The schedule is sizes only and not a site-by-site
  reading of the Rust** (`KeyOpeningSites.lean`).

The profiles of the five production keys are in `KeyProfiles.lean`, as measured literals, and
`KeyProfilesRom.lean` has the statements at those profiles: `hT` is proved there for the sites
`StepSites.ofProfile` of each profile, and `TF` from facts on the compiled circuit, which stay
hypotheses. No theorem says that a production relation has such a profile, or that its circuit
has those facts. Every statement here holds for every head `head` ("Both orders of the
transcript", `KeyOpeningRom.lean`).

## The first tree without salts

The generic theorems take what the first tree without salts needs of the opening as hypotheses,
and the per-key theorems prove them:

* `L : LeafRoom G S` and `h₁ ≤ 128`: the leaf input of a plain column is a given value, or that of
  another column, with probability at most `|F128| ^ -16` (`key_plainLeafLaw`).
* `k₀`, `hk₀`, `hkw`: the hit coins of a closed column are inside the squeezes of the first opening
  (`key_plainColumnGuess_holds`).
* `hg`: `2 ^ h₁ * 2 ^ (pins + deep₀ 0) * |F128| ^ -(2 ^ (lanes₀ - 1)) ≤ 2 ^ -256`, so a closed
  plain column is guessed with probability at most `2 ^ -256` per leaf query (`columnGuess_small`).

The bound is `c * X * (A + 8 * Tt) / 2 ^ 256` with `X = Q₁ + Q₃ + c * (Tt + M)`, for
`9 * (2 ^ h₁ + 2 ^ h₂) + 21 ≤ A` (`plain_error_bound_le`; `PlainWorkBound.lean` prices its
terms). The values of `A` at the keys satisfy this condition.

## Results

For every geometry `G`, placement `S` and data layout `D`:

* `plain_key_error_bound_le`: the bound `keyPlainBound` at the inputs that the per-key theorems
  prove is at most `c * X * (A + 8 * Tt) / 2 ^ 256`.
* `key_rom_successOnly_finite_security`: the games `keyPlainRealGame` and `keyPlainSimGame` are
  within `c * X * (A + 8 * Tt) / 2 ^ 256`, for `c` attempts, budgets `Q₁`, `Q₃` and at most `Tt`
  blocks in an attempt.
* `key_rom_successOnlyAt_chk_finite_security`: the same statement and bound for the games
  `keyPlainRealGameAtChk` and `keyPlainSimGameAtChk`, which take the codes of the decoder, a
  valid layout and the rounds at which the prover sends as parameters.
* `opening_rom_successOnly_finite_security`: the same for a `KeyOpening` and its layout.

At each Recovery key: `…RealGame` and `…SimGame`, the two games at the opening of the key, for
committed words that fill its blocks (`hblocks`); `…_rom_successOnly_finite_security`, the closed
form; `…_rom_numeric_successOnly_finite_security_of_le`, the number for a step list with at most
the searches of the key; and `…_rom_numeric_successOnly_finite_security`, the number at the sizes
of the key (`KeySizes`: data words and counts of searches measured at `9e958c4c`, except the
data words of SaplingRecovery, at `18b3a519`; not a profile).

| Prefix | `hblocks` | trees | squeezes | blocks of an attempt | `KeySizes` |
| --- | --- | --- | --- | --- | --- |
| `joinSplit2_` | 242 of 266 | `2 ^ 18`, `2 ^ 17` | 222 | 130811017 | 30916, 357 + 18 + 40 |
| `orchardRecovery_` | 270 of 294 | `2 ^ 18`, `2 ^ 17` | 227 | 111543463 | 34525, 369 + 18 + 41 |
| `saplingRecovery_` | 406 of 430 | `2 ^ 18`, `2 ^ 17` | 230 | 111871159 | 51932, 370 + 18 + 43 |
| `joinSplit5_` | 542 of 566 | `2 ^ 19`, `2 ^ 18` | 227 | 113575113 | 69332, 394 + 18 + 44 |

`M` and `A` are `2 ^ 20` and `2 ^ 22`, and `2 ^ 21` and `2 ^ 23` at IronwoodJoinSplit with five
inputs. The caps of the loops of the positions are `64`, and every number is `1 / 2 ^ 149`.

At the key switch (53 occupied blocks, at most 3712 committed words, trees `2 ^ 13`, caps `128`,
`M = 2 ^ 15`, `A = 2 ^ 18`, at most 33097210 blocks): `keySwitch_rom_successOnly_finite_security`,
`keySwitch_rom_numeric_successOnly_finite_security` (`1 / 2 ^ 152`) and, at the sizes of the
key, `keySwitchKey_rom_numeric_successOnly_finite_security` (`3692` data words, `352` searches).
Completeness of the retry policy at the key switch is in `KeyOpeningSwitchDegree.lean`, with no
hypothesis on the positions and a weak constant.

The numbers are for at most `2 ^ 10` attempts, `2 ^ 64` queries to each oracle before and
after the proof, and at most `2 ^ 16` samples of the header reading and the step list. The
budget of the leaf oracle counts the queries of both kinds, with and without a salt.

The statement at `2 ^ 15` words is `recovery_final_rom_successOnly_finite_security`, on the
games of `KeyOpeningRom.lean`, whose two trees have salts.

The sections of the four keys and of the key switch are written out in full, one per opening,
and differ only in the numerals of each key.

## What is not shown

* Completeness: `KeyOpeningRomComplete.lean`, at the four Recovery keys.
* The hypotheses `TF` and `hT` for a relation of Hinoki, at any size.
* The corollaries for the model of the Pallas side, which replace `TF` by integers of the key
  and facts on the compiled circuit: `KeyOpeningRomPallas.lean`, at the five openings and at
  the sizes of each key. `KeyOpeningInstance.lean` shows, at each Recovery key, that their
  hypotheses hold together for an artificial key.
* Everything that `recovery_final_rom_successOnly_finite_security` lists as idealized or as a
  difference from the transcript of the Rust, except the salts of the first tree: the hash is
  modelled by random oracles of the BLAKE2s suite, the weights of the cell bindings ask no
  oracle, the caps of the searches and of the loops of the positions are of the model, the
  binding points are header samples, the pads are exactly uniform and the seeded witness masking
  of the Rust is not modelled. The seed of the salts of level 1 is drawn at the start of an
  attempt, where the Rust draws it at the commitment of level 1. That this changes nothing is a
  modelling reading, not a theorem: the seed is independent of everything before that
  commitment, so drawing it earlier does not change the joint law of what is published; no Lean
  statement proves the equivalence.
* An adaptive statement, many proofs, a quantum observer, and the prover of the Rust.
* These statements on the Rust's message of `2 ^ n` words: they are about the prefix model of
  `KeyOpening.lean`. `ZeroSuffixRows.lean` proves that the disclosures
  of the message, read on the model's words extended by zeros, are the model's, and
  `ZeroSuffixHiding.lean` proves hiding of one attempt on the message; that the Rust's prover
  commits to that extension is a reading. Common `a71b2fe4` implements fixed placement.

## For any entries of the first opening

A declaration of this file with `Enc` or `_enc_` in its name is the declaration of the name without
it for any entries `enc` that the first opening adds to the transcript, a function of the opening
without its salts (`WorkChainLayout.plainRulesEnc`). The declaration without it is the case
`plainOpeningEntries`, one string for each field element and each sibling; a theorem without it is
proved from the general one, and its statement is as it was. The Rust absorbs the opened rows as one
string and the siblings as one, which is `rustOpeningEntries`. The general forms claim what the
others claim and no more: nothing says which entries the prover of the Rust absorbs, no lemma
relates two choices of entries, and at `rustOpeningEntries` the other listed differences from the
transcript of the Rust stay. Only the statements of the key switch authorization in the order of the
Rust, and the generic statements under them, have this form.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder
  GoodProb LeafRank
open scoped ENNReal

/-! ## Small inputs of the first tree -/

/-- `2 ^ a * 2 ^ -b ≤ 2 ^ -c` for `a + c ≤ b`: the arithmetic step of `plainLeafLaw_small` and
`columnGuess_small`. -/
theorem two_pow_mul_inv_le {a b c : ℕ} (h : a + c ≤ b) :
    (2 : ℝ≥0∞) ^ a * ((2 : ℝ≥0∞) ^ b)⁻¹ ≤ ((2 : ℝ≥0∞) ^ c)⁻¹ := by
  rw [ENNReal.le_inv_iff_mul_le]
  calc (2 : ℝ≥0∞) ^ a * ((2 : ℝ≥0∞) ^ b)⁻¹ * 2 ^ c = 2 ^ (a + c) * ((2 : ℝ≥0∞) ^ b)⁻¹ := by
        rw [pow_add]; ring
    _ ≤ 2 ^ b * ((2 : ℝ≥0∞) ^ b)⁻¹ := by
        gcongr
        · exact one_le_two
    _ = 1 := ENNReal.mul_inv_cancel (by positivity) (by finiteness)

/-- `|F128| ^ -n = 2 ^ -(128 * n)`, so that the laws of the first tree compare as powers of `2`
with `2 ^ -256`. -/
theorem inv_card_F128_pow (n : ℕ) :
    ((Fintype.card F128 : ℝ≥0∞)⁻¹) ^ n = ((2 : ℝ≥0∞) ^ (128 * n))⁻¹ := by
  simp only [F128.card, Nat.cast_pow, Nat.cast_ofNat, pow_mul, ENNReal.inv_pow]

/-- **The laws of the plain leaf inputs at a key are small**: for at most `2 ^ 128` columns,
`2 ^ h₁ * |F128| ^ -16` and `2 ^ h₁ * 2 ^ h₁ * |F128| ^ -16` are at most `2 ^ -256`. These are the
conditions `hv` and `hp` of `plain_error_bound_le` at `δv = δp = |F128| ^ -16`
(`key_plainLeafLaw`). -/
theorem plainLeafLaw_small {h₁ : ℕ} (hh : h₁ ≤ 128) :
    ((2 ^ h₁ : ℕ) : ℝ≥0∞) * ((Fintype.card F128 : ℝ≥0∞)⁻¹) ^ 16 ≤ ((2 : ℝ≥0∞) ^ 256)⁻¹ ∧
      ((2 ^ h₁ * 2 ^ h₁ : ℕ) : ℝ≥0∞) * ((Fintype.card F128 : ℝ≥0∞)⁻¹) ^ 16 ≤
        ((2 : ℝ≥0∞) ^ 256)⁻¹ := by
  rw [inv_card_F128_pow]
  refine ⟨?_, ?_⟩
  · rw [Nat.cast_pow, Nat.cast_ofNat]
    exact two_pow_mul_inv_le (by omega)
  · rw [← pow_add, Nat.cast_pow, Nat.cast_ofNat]
    exact two_pow_mul_inv_le (by omega)

/-- **A closed plain column is guessed with probability at most `2 ^ -256` per leaf query** when
`h₁ + e + 256 ≤ 128 * l`: `2 ^ h₁ * 2 ^ e * |F128| ^ -l ≤ 2 ^ -256`. This is the condition `hg` of
`key_rom_successOnly_finite_security` at `e = pins + deep₀ 0` and `l = 2 ^ (lanes₀ - 1)`. -/
theorem columnGuess_small {h₁ e l : ℕ} (he : h₁ + e + 256 ≤ 128 * l) :
    ((2 ^ h₁ : ℕ) : ℝ≥0∞) * (2 ^ e * ((Fintype.card F128 : ℝ≥0∞)⁻¹) ^ l) ≤
      ((2 : ℝ≥0∞) ^ 256)⁻¹ := by
  rw [inv_card_F128_pow, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, ← pow_add]
  exact two_pow_mul_inv_le he

/-- **The bound of the game without salts at level 0 at a key, in closed form**: with
`δv = δp = |F128| ^ -16` (`key_plainLeafLaw`) and the guess
`εg = (q₁ ℓ + (2 ^ h₁ + 2 * 2 ^ h₂) + q₃ ℓ) * 2 ^ h₁ * 2 ^ e * |F128| ^ -l` of a closed plain column
(`key_plainColumnGuess_holds`), `blake2sPlainSeedBound + blake2sPlainBound` at stages of `N₁`, `N₂`,
`N₃` blocks is at most `c * X * (A + 8 * Tt) / 2 ^ 256`, `X = Q₁ + Q₃ + c * (Tt + M)`, for
`N₁ + N₂ + N₃ ≤ Tt`. It is `plain_error_bound_le` with its conditions on the first tree discharged
from `h128` and `hg`. -/
theorem plain_key_error_bound_le {h₁ h₂ e l N₁ N₂ N₃ Tt H M A : ℕ} (h128 : h₁ ≤ 128)
    (hg : ((2 ^ h₁ : ℕ) : ℝ≥0∞) * (2 ^ e * ((Fintype.card F128 : ℝ≥0∞)⁻¹) ^ l) ≤
      ((2 : ℝ≥0∞) ^ 256)⁻¹)
    (hN : N₁ + N₂ + N₃ ≤ Tt) (hh₁ : h₁ ≤ H) (hh₂ : h₂ ≤ H)
    (hM : 2 * (2 ^ h₁ + 2 ^ h₂) ≤ M) (hA : 9 * (2 ^ h₁ + 2 ^ h₂) + 21 ≤ A)
    (c Q₁ Q₃ : ℕ) (q₁ q₃ : Blake2sOracle → ℕ) (hQ₁ : ∀ j, q₁ j ≤ Q₁) (hQ₃ : ∀ j, q₃ j ≤ Q₃)
    (hX : 2 ^ H * (2 * (Q₁ + Q₃ + c * (Tt + M))) ≤ 2 ^ 256) :
    blake2sPlainSeedBound h₂ c q₁ q₃ + blake2sPlainBound h₁ h₂ N₁ N₂ N₃ c q₁ q₃ 0
        (((Fintype.card F128 : ℝ≥0∞)⁻¹) ^ 16) (((Fintype.card F128 : ℝ≥0∞)⁻¹) ^ 16)
        ((q₁ .merkleLeaf + (2 ^ h₁ + 2 * 2 ^ h₂) + q₃ .merkleLeaf : ℕ) *
          ((2 ^ h₁ : ℕ) * (2 ^ e * ((Fintype.card F128 : ℝ≥0∞)⁻¹) ^ l))) ≤
      ((c * (Q₁ + Q₃ + c * (Tt + M)) * (A + 8 * Tt) : ℕ) : ℝ≥0∞) / 2 ^ 256 := by
  have hmono : c * (Q₁ + Q₃ + c * (N₁ + N₂ + N₃ + M)) * (A + 8 * (N₁ + N₂ + N₃)) ≤
      c * (Q₁ + Q₃ + c * (Tt + M)) * (A + 8 * Tt) :=
    Nat.mul_le_mul
      (Nat.mul_le_mul_left _
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right hN _)) _))
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ hN) _)
  have hX' : 2 ^ H * (2 * (Q₁ + Q₃ + c * (N₁ + N₂ + N₃ + M))) ≤ 2 ^ 256 :=
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right hN _)) _))).trans hX
  have hsmall := plainLeafLaw_small h128
  refine (plain_error_bound_le h₁ h₂ H M A hh₁ hh₂ hM hA N₁ N₂ N₃ c Q₁ Q₃ q₁ q₃ hQ₁ hQ₃ hX'
    hsmall.1 hsmall.2 fun hc => ?_).trans (ENNReal.div_le_div_right (Nat.cast_le.mpr hmono) _)
  have hkl : q₁ .merkleLeaf + (2 ^ h₁ + 2 * 2 ^ h₂) + q₃ .merkleLeaf ≤
      Q₁ + Q₃ + c * (N₁ + N₂ + N₃ + M) := by
    have h1 := hQ₁ .merkleLeaf
    have h3 := hQ₃ .merkleLeaf
    have hp₁ : 0 < 2 ^ h₁ := Nat.two_pow_pos _
    have hcM : M ≤ c * (N₁ + N₂ + N₃ + M) :=
      (Nat.le_add_left M _).trans (Nat.le_mul_of_pos_left _ hc)
    omega
  calc ((q₁ .merkleLeaf + (2 ^ h₁ + 2 * 2 ^ h₂) + q₃ .merkleLeaf : ℕ) : ℝ≥0∞) *
        (((2 ^ h₁ : ℕ) : ℝ≥0∞) * (2 ^ e * ((Fintype.card F128 : ℝ≥0∞)⁻¹) ^ l)) ≤
        ((Q₁ + Q₃ + c * (N₁ + N₂ + N₃ + M) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹ := by
        gcongr

section GenericAt

variable (enc : PlainOpening → List Transcript.Entry)
  (henc : ∀ o, Short (enc o))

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
  (cnt : CoinCode → ℕ)
  (dec : (c : CoinCode) → (Fin (cnt c) → Block) → (sorts Fp Fq2).Coin c)
  (L : WorkChainLayout) (due₁ due₂ due₃ : List Block → Bool)

/-- The decoder, for any codes. -/
local notation "ℰ" =>
  codedDecoder (Fp := Fp) R₀.withPoints Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ cnt dec p

/-- The layout of the chains. -/
local notation "𝔏" => L

set_option quotPrecheck false in
/-- The widths of the squeezes of the first stage. -/
local notation "𝔚₁" => stage₁ G K₀ K₁ (R₀.withPoints.nh + (ℰ).np)

/-- The widths of the squeezes of the second stage. -/
local notation "𝔚₂" => stage₂ G K₀

/-- The widths of the squeezes of the third stage. -/
local notation "𝔚₃" => stage₃ G K₀ K₁

set_option quotPrecheck false in
/-- The blocks of the searches of the first stage. -/
local notation "𝔍₁" => searchBlocks (𝔏).st₁.steps

set_option quotPrecheck false in
/-- The blocks of the searches of the second stage. -/
local notation "𝔍₂" => searchBlocks (𝔏).st₂.steps

set_option quotPrecheck false in
/-- The blocks of the searches of the third stage. -/
local notation "𝔍₃" => searchBlocks (𝔏).st₃.steps

variable [chk : PublicCheck S] in
include henc in
/-- **Zero knowledge of the designed prover in the random-oracle model at a key opening, in
closed form, for any codes of the decoder, any valid layout and any due rounds.** The games
`keyPlainEncRealGameAtChk` and `keyPlainEncSimGameAtChk` give every event probabilities that differ
by at most `c * X * (A + 8 * Tt) / 2 ^ 256`, with `X = Q₁ + Q₃ + c * (Tt + M)`: the statement
and the bound of `key_rom_successOnly_chk_finite_security`, with `Tt` any bound on the blocks
of the three stages of the layout (`hN`).

It is `key_plainEnc_rom_close_of_columnGuessAt_chk` with its two inputs proved
(`key_plainEncLeafLawAt_chk`, `key_plainEncColumnGuessAt_holds_chk`) and the distance in closed form
(`plain_key_error_bound_le`). Neither the two inputs nor the closed form depend on the codes,
the layout or the rounds at which the prover sends; these enter the bound through `Tt` only.

Conditional on `hL`, the layout is valid; on `hD₁`, `hD₂`, `hD₃`, the laws of the due rounds;
on `TF : TableFacts` at the laws of `codedDecoder cnt dec`; and on the other hypotheses of
`key_rom_successOnly_finite_security`, with `hN` in place of the sizes of a site table. Not
claimed: that the prover of the Rust is this prover at any codes, layout and rounds;
completeness; soundness.

This is the statement of `key_rom_successOnlyAt_chk_finite_security` for any entries `enc` that the
first opening adds to the transcript: a function of the opening without its salts whose strings are
short (`henc`). `key_rom_successOnlyAt_chk_finite_security` is the case `plainOpeningEntries`, one
string for each field element and each sibling; `rustOpeningEntries` is the framing of the Rust
before #1511, the opened rows as one string and then the siblings as one; `rustRowsOpeningEntries`,
the rows alone, is that of the Rust at `2e9acf38a`. The statement says nothing of which entries the
prover of the Rust absorbs. -/
theorem key_enc_rom_successOnlyAt_chk_finite_security (hL : L.Valid)
    (hD₁ : DueLaws L.st₁.steps due₁) (hD₂ : DueLaws L.st₂.steps due₂)
    (hD₃ : DueLaws L.st₃.steps due₃)
    (Lr : LeafRoom G S) (h128 : h₁ ≤ 128) (k₀ : Fin G.lanes₀) (hk₀ : (k₀ : ℕ) = 0)
    (hkw : ∀ g, groupWidth G K₀ K₁ g ≤ k)
    (hg : ((2 ^ h₁ : ℕ) : ℝ≥0∞) * (2 ^ (G.pins + G.deep₀ k₀) *
      ((Fintype.card F128 : ℝ≥0∞)⁻¹) ^ 2 ^ (G.lanes₀ - 1)) ≤ ((2 : ℝ≥0∞) ^ 256)⁻¹)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin G.pins → F128))
      (Fin G.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header G.pins)) (ℰ).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hq : 0 < G.queries₁) (hser : ∀ msg, (ser msg).length < 2 ^ 64)
    (hserO : ∀ msg, (serO msg).length < 2 ^ 64) {Tt : ℕ}
    (hN : (𝔚₁).sum + 𝔍₁ + ((𝔚₂).sum + 𝔍₂) + ((𝔚₃).sum + 𝔍₃) ≤ Tt)
    (hsize : Tt ≤ 2 ^ 64) {H M A : ℕ} (hh₁ : h₁ ≤ H) (hh₂ : h₂ ≤ H)
    (hM : 2 * (2 ^ h₁ + 2 ^ h₂) ≤ M) (hA : 9 * (2 ^ h₁ + 2 ^ h₂) + 21 ≤ A)
    {x : Stmt} {w : Wit} (hw : Sat x w) (c Q₁ Q₃ : ℕ) {q₁ q₃ : Blake2sOracle → ℕ}
    {pre : Blake2sComp Aux} {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ Q₁) (hQ₃ : ∀ j, q₃ j ≤ Q₃)
    (hX : 2 ^ H * (2 * (Q₁ + Q₃ + c * (Tt + M))) ≤ 2 ^ 256) :
    EventClose
      (keyPlainEncRealGameAtChk enc R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO Src
          cnt dec
        L due₁ due₂ due₃ Cm M₀ Sat x w c pre post)
      (keyPlainEncSimGameAtChk enc R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO cnt dec
          L
        due₁ due₂ due₃ x c pre post)
      (((c * (Q₁ + Q₃ + c * (Tt + M)) * (A + 8 * Tt) : ℕ) : ℝ≥0∞) / 2 ^ 256) := by
  have key := key_plainEnc_rom_close_of_columnGuessAt_chk enc henc R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D
      piv paths₁
    paths₂ ser serO Src cnt dec L due₁ due₂ due₃ hL hD₁ hD₂ hD₃ Cm M₀ Sat TF hall₀ hq hser hserO
    hkw (by omega) (by omega) (by omega) hw c
    (key_plainEncLeafLawAt_chk enc R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO
        Src cnt dec L
      due₁ due₂ due₃ Lr h128 Cm M₀ Sat x w)
    (key_plainEncColumnGuessAt_holds_chk enc R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂
        ser serO
      Src cnt dec L due₁ due₂ due₃ hD₁ hD₂ hD₃ Lr h128 k₀ hk₀ hkw hq Cm M₀ Sat x w q₁ q₃) hpre
    hpost
  refine key.mono ?_
  unfold keyPlainBoundAt
  exact plain_key_error_bound_le h128 hg hN hh₁ hh₂ hM hA c Q₁ Q₃ q₁ q₃ hQ₁ hQ₃ hX

variable [chk : PublicCheck S] in
/-- **Zero knowledge of the designed prover in the random-oracle model at a key opening, in
closed form, for any codes of the decoder, any valid layout and any due rounds.** The games
`keyPlainRealGameAtChk` and `keyPlainSimGameAtChk` give every event probabilities that differ
by at most `c * X * (A + 8 * Tt) / 2 ^ 256`, with `X = Q₁ + Q₃ + c * (Tt + M)`: the statement
and the bound of `key_rom_successOnly_chk_finite_security`, with `Tt` any bound on the blocks
of the three stages of the layout (`hN`).

It is `key_plain_rom_close_of_columnGuessAt_chk` with its two inputs proved
(`key_plainLeafLawAt_chk`, `key_plainColumnGuessAt_holds_chk`) and the distance in closed form
(`plain_key_error_bound_le`). Neither the two inputs nor the closed form depend on the codes,
the layout or the rounds at which the prover sends; these enter the bound through `Tt` only.

Conditional on `hL`, the layout is valid; on `hD₁`, `hD₂`, `hD₃`, the laws of the due rounds;
on `TF : TableFacts` at the laws of `codedDecoder cnt dec`; and on the other hypotheses of
`key_rom_successOnly_finite_security`, with `hN` in place of the sizes of a site table. Not
claimed: that the prover of the Rust is this prover at any codes, layout and rounds;
completeness; soundness. -/
theorem key_rom_successOnlyAt_chk_finite_security (hL : L.Valid)
    (hD₁ : DueLaws L.st₁.steps due₁) (hD₂ : DueLaws L.st₂.steps due₂)
    (hD₃ : DueLaws L.st₃.steps due₃)
    (Lr : LeafRoom G S) (h128 : h₁ ≤ 128) (k₀ : Fin G.lanes₀) (hk₀ : (k₀ : ℕ) = 0)
    (hkw : ∀ g, groupWidth G K₀ K₁ g ≤ k)
    (hg : ((2 ^ h₁ : ℕ) : ℝ≥0∞) * (2 ^ (G.pins + G.deep₀ k₀) *
      ((Fintype.card F128 : ℝ≥0∞)⁻¹) ^ 2 ^ (G.lanes₀ - 1)) ≤ ((2 : ℝ≥0∞) ^ 256)⁻¹)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin G.pins → F128))
      (Fin G.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header G.pins)) (ℰ).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hq : 0 < G.queries₁) (hser : ∀ msg, (ser msg).length < 2 ^ 64)
    (hserO : ∀ msg, (serO msg).length < 2 ^ 64) {Tt : ℕ}
    (hN : (𝔚₁).sum + 𝔍₁ + ((𝔚₂).sum + 𝔍₂) + ((𝔚₃).sum + 𝔍₃) ≤ Tt)
    (hsize : Tt ≤ 2 ^ 64) {H M A : ℕ} (hh₁ : h₁ ≤ H) (hh₂ : h₂ ≤ H)
    (hM : 2 * (2 ^ h₁ + 2 ^ h₂) ≤ M) (hA : 9 * (2 ^ h₁ + 2 ^ h₂) + 21 ≤ A)
    {x : Stmt} {w : Wit} (hw : Sat x w) (c Q₁ Q₃ : ℕ) {q₁ q₃ : Blake2sOracle → ℕ}
    {pre : Blake2sComp Aux} {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ Q₁) (hQ₃ : ∀ j, q₃ j ≤ Q₃)
    (hX : 2 ^ H * (2 * (Q₁ + Q₃ + c * (Tt + M))) ≤ 2 ^ 256) :
    EventClose
      (keyPlainRealGameAtChk R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO Src cnt dec
        L due₁ due₂ due₃ Cm M₀ Sat x w c pre post)
      (keyPlainSimGameAtChk R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO cnt dec L
        due₁ due₂ due₃ x c pre post)
      (((c * (Q₁ + Q₃ + c * (Tt + M)) * (A + 8 * Tt) : ℕ) : ℝ≥0∞) / 2 ^ 256) := by
  apply key_enc_rom_successOnlyAt_chk_finite_security
    plainOpeningEntries WorkChainLayout.short_plainOpeningEntries
  case hL => exact hL
  case hD₁ => exact hD₁
  case hD₂ => exact hD₂
  case hD₃ => exact hD₃
  case Lr => exact Lr
  case h128 => exact h128
  case hk₀ => exact hk₀
  case hkw => exact hkw
  case hg => exact hg
  case TF => exact TF
  case hall₀ => exact hall₀
  case hq => exact hq
  case hser => exact hser
  case hserO => exact hserO
  case hN => exact hN
  case hsize => exact hsize
  case hh₁ => exact hh₁
  case hh₂ => exact hh₂
  case hM => exact hM
  case hA => exact hA
  case hw => exact hw
  case hpre => exact hpre
  case hpost => exact hpost
  case hQ₁ => exact hQ₁
  case hQ₃ => exact hQ₃
  case hX => exact hX

end GenericAt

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

/-- The decoder of the endpoints. -/
local notation "ℰ" =>
  rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ p

/-- The layout of the chains of the endpoints. -/
local notation "𝔏" => keyWorkChains G K₀ K₁ T cap bb R₀.nh stmt head hdr hdrO₁ hdrO₂ frame

set_option quotPrecheck false in
/-- The widths of the squeezes of the first stage. -/
local notation "𝔚₁" => stage₁ G K₀ K₁ (R₀.withPoints.nh + (ℰ).np)

/-- The widths of the squeezes of the second stage. -/
local notation "𝔚₂" => stage₂ G K₀

/-- The widths of the squeezes of the third stage. -/
local notation "𝔚₃" => stage₃ G K₀ K₁

set_option quotPrecheck false in
/-- The blocks of the searches of the first stage. -/
local notation "𝔍₁" => searchBlocks (𝔏).st₁.steps

set_option quotPrecheck false in
/-- The blocks of the searches of the second stage. -/
local notation "𝔍₂" => searchBlocks (𝔏).st₂.steps

set_option quotPrecheck false in
/-- The blocks of the searches of the third stage. -/
local notation "𝔍₃" => searchBlocks (𝔏).st₃.steps

variable [chk : PublicCheck S] in
/-- `key_rom_successOnly_finite_security` for the check of a `PublicCheck`: the same statement with
`Decoder.goodChk` in place of `Decoder.good`. `key_rom_successOnly_finite_security` is the case
`PublicCheck.pruned`. -/
theorem key_rom_successOnly_chk_finite_security
    (L : LeafRoom G S) (h128 : h₁ ≤ 128) (k₀ : Fin G.lanes₀) (hk₀ : (k₀ : ℕ) = 0)
    (hkw : ∀ g, groupWidth G K₀ K₁ g ≤ k)
    (hg : ((2 ^ h₁ : ℕ) : ℝ≥0∞) * (2 ^ (G.pins + G.deep₀ k₀) *
      ((Fintype.card F128 : ℝ≥0∞)⁻¹) ^ 2 ^ (G.lanes₀ - 1)) ≤ ((2 : ℝ≥0∞) ^ 256)⁻¹)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin G.pins → F128))
      (Fin G.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header G.pins)) (ℰ).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hq : 0 < G.queries₁) (hser : ∀ msg, (ser msg).length < 2 ^ 64)
    (hserO : ∀ msg, (serO msg).length < 2 ^ 64) {a₁ a₂ a₃ nc : ℕ} {cbits : List ℕ}
    (hO : OpenSized G K₀ K₁ k a₁ a₂ a₃)
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hbb : ∀ i, bb i < 2 ^ 32) (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64)
    (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64) {Tt : ℕ}
    (hTt : keyBlocks cbits.length nc (2 * G.lanes₀ + 2 * G.lanes₁ + 4) cap bb
      (R₀.nh + G.pins + nRounds (kind p) rustCnt (schedule p) + a₁ + a₂ + a₃) ≤ Tt)
    (hsize : Tt ≤ 2 ^ 64) {H M A : ℕ} (hh₁ : h₁ ≤ H) (hh₂ : h₂ ≤ H)
    (hM : 2 * (2 ^ h₁ + 2 ^ h₂) ≤ M) (hA : 9 * (2 ^ h₁ + 2 ^ h₂) + 21 ≤ A)
    {x : Stmt} {w : Wit} (hw : Sat x w) (c Q₁ Q₃ : ℕ) {q₁ q₃ : Blake2sOracle → ℕ}
    {pre : Blake2sComp Aux} {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ Q₁) (hQ₃ : ∀ j, q₃ j ≤ Q₃)
    (hX : 2 ^ H * (2 * (Q₁ + Q₃ + c * (Tt + M))) ≤ 2 ^ 256) :
    EventClose
      (keyPlainRealGameChk R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO Src T cap
        bb stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w c pre post)
      (keyPlainSimGameChk R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO T cap bb
        stmt head hdr hdrO₁ hdrO₂ frame x c pre post)
      (((c * (Q₁ + Q₃ + c * (Tt + M)) * (A + 8 * Tt) : ℕ) : ℝ≥0∞) / 2 ^ 256) := by
  have hN := (key_blocks_le (Fp := Fp) R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ T cap bb stmt head hdr hdrO₁
    hdrO₂ frame (p := p) hO hT).trans hTt
  have key := key_plain_rom_close_of_columnGuess_chk R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁
    paths₂ ser serO Src T cap bb stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat TF hall₀ hq hser hserO
    hO hT hbb hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hTt hsize hw c
    (key_plainLeafLaw_chk R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO Src T cap bb
      stmt head hdr hdrO₁ hdrO₂ frame L h128 Cm M₀ Sat x w)
    (key_plainColumnGuess_holds_chk R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO
        Src T
      cap bb stmt head hdr hdrO₁ hdrO₂ frame L h128 k₀ hk₀ hkw hq Cm M₀ Sat x w q₁ q₃) hpre hpost
  refine key.mono ?_
  unfold keyPlainBound
  exact plain_key_error_bound_le h128 hg hN hh₁ hh₂ hM hA c Q₁ Q₃ q₁ q₃ hQ₁ hQ₃ hX

/-- **Zero knowledge of the designed prover in the random-oracle model, for every geometry,
placement and data layout, and every step list with given sizes.** Let `x`, `w` satisfy `Sat`.
The real game `keyPlainRealGame`, in which the first tree has no salts, and the simulated game
`keyPlainSimGame` give every event probabilities that differ by at most
`c * X * (A + 8 * Tt) / 2 ^ 256`, with `X = Q₁ + Q₃ + c * (Tt + M)`. Here `c` is the cap on the
attempts, `Q₁` and `Q₃` bound the queries of the observer to each oracle before and after the
proof, `Tt` bounds the blocks that one attempt reads from the transcript oracle (`hTt`, through
`keyBlocks`), and `M`, `A` are numbers of the heights of the two trees (`hM`, `hA`).

This is statement 3 of three that are kept apart. It is not hiding given the check
(`KeyOpeningHiding.lean`) and not completeness: it holds also for parameters on which no
attempt passes.

**The profile and the relation are parameters, and what the theorem needs of them are hypotheses.**
`KeyProfilesRom.lean` has the numeric forms of this statement at the measured profiles of the five
production keys (`KeyProfiles.lean`).

* `TF : TableFacts`: the facts on the steps of the clear prover with tables, for the profile
  `p`, the compiled relation `P`, the source `Src`, the committed rows `Cm`, the prover model
  `M₀` and the relation `Sat`. It is not proved here for any circuit.
* `hT : T.Sized …`: the sites `T` of the step list are good, have as many blocks of streams as
  the step list of `p` has samples for the decoder of the Rust, and their searches are, up to
  order, `cbits.length` searches of the compact proof with the bits `cbits` and `nc` searches
  of the circuit transcript. `T` is not shown to be the schedule of any prover of the Rust.
* `hO : OpenSized …`: the sizes of the opening at `G` with the caps `K₀`, `K₁`.

**What the first tree without salts needs of the opening**, proved at the five keys:

* `L : LeafRoom G S` and `h128 : h₁ ≤ 128`: a plain column is spread over the uniform pads, so its
  leaf input is a given value, or that of another column, with probability at most `|F128| ^ -16`
  (`key_plainLeafLaw`).
* `k₀`, `hk₀`, `hkw`: the hit coins of a closed column are inside the squeezes of the first
  opening (`key_plainColumnGuess_holds`).
* `hg`: a closed plain column is guessed from the view with probability at most `2 ^ -256` per leaf
  query: `2 ^ h₁ * 2 ^ (pins + deep₀ k₀) * |F128| ^ -(2 ^ (lanes₀ - 1)) ≤ 2 ^ -256`.

The other hypotheses: `hall₀`, every header of `R₀` is the header of some blocks; `hq`, level
1 opens a position; `hser`, `hserO`, `hstmt`, `hhead`, `hhdr`, `hhdrO₁`, `hhdrO₂`, `hframe`, the
encodings are shorter than `2 ^ 64` bytes; `hbb`, a search of the opening has fewer than
`2 ^ 32` bits; `hsize`, an attempt has at most `2 ^ 64` blocks; `hh₁`, `hh₂`, the heights are
at most `H`; `hX`, the entries of an oracle are few enough for the bound to be below `1`; the
budgets `hpre`, `hpost`, `hQ₁`, `hQ₃`.

It is `key_plain_rom_close_of_columnGuess` with its two inputs proved (`key_plainLeafLaw`,
`key_plainColumnGuess_holds`) and the distance in closed form (`plain_error_bound_le`). The scope
and what still differs from the transcript of the Rust are those of
`recovery_model_rom_full_work_plain_rust_run_successOnly_finite_security`, except the salts of
the first tree, which this game does not have: the designed prover with the placement `S`, the
pruned public check with the reject of a zero coin, and retry; a success-only view of one
published proof; a statement fixed before the oracles are drawn; classical random oracles. The
bound is not tight. -/
theorem key_rom_successOnly_finite_security
    (L : LeafRoom G S) (h128 : h₁ ≤ 128) (k₀ : Fin G.lanes₀) (hk₀ : (k₀ : ℕ) = 0)
    (hkw : ∀ g, groupWidth G K₀ K₁ g ≤ k)
    (hg : ((2 ^ h₁ : ℕ) : ℝ≥0∞) * (2 ^ (G.pins + G.deep₀ k₀) *
      ((Fintype.card F128 : ℝ≥0∞)⁻¹) ^ 2 ^ (G.lanes₀ - 1)) ≤ ((2 : ℝ≥0∞) ^ 256)⁻¹)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin G.pins → F128))
      (Fin G.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header G.pins)) (ℰ).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hq : 0 < G.queries₁) (hser : ∀ msg, (ser msg).length < 2 ^ 64)
    (hserO : ∀ msg, (serO msg).length < 2 ^ 64) {a₁ a₂ a₃ nc : ℕ} {cbits : List ℕ}
    (hO : OpenSized G K₀ K₁ k a₁ a₂ a₃)
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hbb : ∀ i, bb i < 2 ^ 32) (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64)
    (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64) {Tt : ℕ}
    (hTt : keyBlocks cbits.length nc (2 * G.lanes₀ + 2 * G.lanes₁ + 4) cap bb
      (R₀.nh + G.pins + nRounds (kind p) rustCnt (schedule p) + a₁ + a₂ + a₃) ≤ Tt)
    (hsize : Tt ≤ 2 ^ 64) {H M A : ℕ} (hh₁ : h₁ ≤ H) (hh₂ : h₂ ≤ H)
    (hM : 2 * (2 ^ h₁ + 2 ^ h₂) ≤ M) (hA : 9 * (2 ^ h₁ + 2 ^ h₂) + 21 ≤ A)
    {x : Stmt} {w : Wit} (hw : Sat x w) (c Q₁ Q₃ : ℕ) {q₁ q₃ : Blake2sOracle → ℕ}
    {pre : Blake2sComp Aux} {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ Q₁) (hQ₃ : ∀ j, q₃ j ≤ Q₃)
    (hX : 2 ^ H * (2 * (Q₁ + Q₃ + c * (Tt + M))) ≤ 2 ^ 256) :
    EventClose
      (keyPlainRealGame R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO Src T cap
        bb stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w c pre post)
      (keyPlainSimGame R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO T cap bb
        stmt head hdr hdrO₁ hdrO₂ frame x c pre post)
      (((c * (Q₁ + Q₃ + c * (Tt + M)) * (A + 8 * Tt) : ℕ) : ℝ≥0∞) / 2 ^ 256) :=
  key_rom_successOnly_chk_finite_security (chk := PublicCheck.pruned S) R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁
    Why D piv paths₁ paths₂ ser serO Src T cap bb stmt head hdr hdrO₁ hdrO₂ frame L h128 k₀ hk₀ hkw
    hg Cm M₀ Sat TF hall₀ hq hser hserO hO hT hbb hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hTt hsize
    hh₁ hh₂ hM hA hw c Q₁ Q₃ hpre hpost hQ₁ hQ₃ hX

end Generic

/-! ## The statement for an opening -/

section Opening

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd : Type} {p : Profile} (O : KeyOpening)
  {header : Stmt → HC → Hd} (R₀ : HeaderReading Stmt HC Hd header O.G) (fq2 : Block → Fq2)
  (k : ℕ) [NeZero k] (h₁ h₂ K₀ K₁ : ℕ) (hq₀ : O.G.queries₀ ≤ 2 ^ h₁)
  (hq₁ : O.G.queries₁ ≤ 2 ^ h₂) (Why : Type)
  {P : Compiled p Fp Fq2 Stmt (Hd × (Fin O.G.pins → F128)) (Fin O.G.pins → F128)}
  (piv : Fin O.G.pins → O.S.PadIdx)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
  (ser serO : RoundMsg (Fin O.G.pins → F128) (Chunk (sorts Fp Fq2)) F128 → List UInt8)
  {Aux γ : Type}
  (Src : Source p Fp Fq2 Stmt (Hd × (Fin O.G.pins → F128)) (Fin O.G.pins → F128))
  (T : StepSites) (cap : ℕ) (bb : ℕ → ℕ) (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))

/-- **Zero knowledge of the designed prover in the random-oracle model, for a key opening `O`
and a step list with given sizes.** `key_rom_successOnly_finite_security` at the geometry and
the placement of `O` and the data layout `O.layout`, for every profile and compiled relation
whose committed words fit beside the region of `O` (`hfit`). The hypotheses, the scope and
what is not shown are those of that theorem: the profile is a parameter, and `TF`, `hT` and
`hO` are hypotheses, and the first tree without salts needs `L`, `h128`, `k₀`, `hk₀`, `hkw` and
`hg` of the opening. -/
theorem opening_rom_successOnly_finite_security
    (hfit : dataWords p P.witnessWords + O.region ≤ O.words)
    (L : LeafRoom O.G O.S) (h128 : h₁ ≤ 128) (k₀ : Fin O.G.lanes₀) (hk₀ : (k₀ : ℕ) = 0)
    (hkw : ∀ g, groupWidth O.G K₀ K₁ g ≤ k)
    (hg : ((2 ^ h₁ : ℕ) : ℝ≥0∞) * (2 ^ (O.G.pins + O.G.deep₀ k₀) *
      ((Fintype.card F128 : ℝ≥0∞)⁻¹) ^ 2 ^ (O.G.lanes₀ - 1)) ≤ ((2 : ℝ≥0∞) ^ 256)⁻¹)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin O.G.pins → F128))
      (Fin O.G.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header O.G.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ p).laws
      Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hq : 0 < O.G.queries₁) (hser : ∀ msg, (ser msg).length < 2 ^ 64)
    (hserO : ∀ msg, (serO msg).length < 2 ^ 64) {a₁ a₂ a₃ nc : ℕ} {cbits : List ℕ}
    (hO : OpenSized O.G K₀ K₁ k a₁ a₂ a₃)
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hbb : ∀ i, bb i < 2 ^ 32) (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64)
    (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64) {Tt : ℕ}
    (hTt : keyBlocks cbits.length nc (2 * O.G.lanes₀ + 2 * O.G.lanes₁ + 4) cap bb
      (R₀.nh + O.G.pins + nRounds (kind p) rustCnt (schedule p) + a₁ + a₂ + a₃) ≤ Tt)
    (hsize : Tt ≤ 2 ^ 64) {H M A : ℕ} (hh₁ : h₁ ≤ H) (hh₂ : h₂ ≤ H)
    (hM : 2 * (2 ^ h₁ + 2 ^ h₂) ≤ M) (hA : 9 * (2 ^ h₁ + 2 ^ h₂) + 21 ≤ A)
    {x : Stmt} {w : Wit} (hw : Sat x w) (c Q₁ Q₃ : ℕ) {q₁ q₃ : Blake2sOracle → ℕ}
    {pre : Blake2sComp Aux} {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ Q₁) (hQ₃ : ∀ j, q₃ j ≤ Q₃)
    (hX : 2 ^ H * (2 * (Q₁ + Q₃ + c * (Tt + M))) ≤ 2 ^ 256) :
    EventClose
      (keyPlainRealGame R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why (O.layout p P.witnessWords hfit) piv paths₁
        paths₂ ser serO Src T cap bb stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w c pre post)
      (keyPlainSimGame R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why (O.layout p P.witnessWords hfit) piv paths₁
        paths₂ ser serO T cap bb stmt head hdr hdrO₁ hdrO₂ frame x c pre post)
      (((c * (Q₁ + Q₃ + c * (Tt + M)) * (A + 8 * Tt) : ℕ) : ℝ≥0∞) / 2 ^ 256) :=
  key_rom_successOnly_finite_security R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why _ piv paths₁ paths₂ ser
    serO Src T cap bb stmt head hdr hdrO₁ hdrO₂ frame L h128 k₀ hk₀ hkw hg Cm M₀ Sat TF hall₀ hq
    hser hserO hO hT hbb hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hTt hsize hh₁ hh₂ hM hA hw c Q₁ Q₃
    hpre hpost hQ₁ hQ₃ hX

end Opening

section Sizes

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd : Type} {p : Profile} {header : Stmt → HC → Hd}
  (fq2 : Block → Fq2) (Why : Type) {Aux γ : Type} (T : StepSites) (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))

/-! ### IronwoodJoinSplit with two inputs -/

section JoinSplit2

variable (R₀ : HeaderReading Stmt HC Hd header Geometry.joinSplit2)
  {P : Compiled p Fp Fq2 Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
    (Fin Geometry.joinSplit2.pins → F128)}
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 18 + 2 ^ 17)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.joinSplit2.pins → F128) (Chunk (sorts Fp Fq2)) F128 →
    List UInt8)
  (Src : Source p Fp Fq2 Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
    (Fin Geometry.joinSplit2.pins → F128))

variable [chk : PublicCheck joinSplit2S] in
/-- `joinSplit2RealGame` with `Decoder.goodChk`, the check of a `PublicCheck`, in place of
`Decoder.good`. `joinSplit2RealGame` is the case `PublicCheck.pruned`
(`joinSplit2RealGameChk_pruned`). -/
noncomputable def joinSplit2RealGameChk
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 242)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit
      (Hd × (Fin Geometry.joinSplit2.pins → F128)) (Fin Geometry.joinSplit2.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (x : Stmt) (w : Wit) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  keyPlainRealGameChk R₀ fq2 64 18 17 64 64 joinSplit2_queries₀_le joinSplit2_queries₁_le Why
    (joinSplit2Layout p P.witnessWords hblocks) joinSplit2Piv paths₁ paths₂ ser serO Src T
    128 joinSplit2Bits stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w c pre post

/-- **The real game at IronwoodJoinSplit with two inputs.** `keyPlainRealGame` at
`Geometry.joinSplit2`, the placement `joinSplit2S`, the layout `joinSplit2Layout` and the pivots
`joinSplit2Piv`, with trees of `2 ^ 18` and `2 ^ 17` columns, the caps `64` of the two loops of the
positions and wide challenges of `64` blocks, the cap `128` of the searches that have none in the
Rust, and the bits `joinSplit2Bits` of the 18 searches of the opening. The sites `T` of the step
list are a parameter. -/
noncomputable def joinSplit2RealGame
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 242)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit
      (Hd × (Fin Geometry.joinSplit2.pins → F128)) (Fin Geometry.joinSplit2.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (x : Stmt) (w : Wit) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  keyPlainRealGame R₀ fq2 64 18 17 64 64 joinSplit2_queries₀_le joinSplit2_queries₁_le Why
    (joinSplit2Layout p P.witnessWords hblocks) joinSplit2Piv paths₁ paths₂ ser serO Src T
    128 joinSplit2Bits stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w c pre post

/-- At the pruned check, `joinSplit2RealGameChk` is `joinSplit2RealGame`. -/
theorem joinSplit2RealGameChk_pruned
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 242)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit
      (Hd × (Fin Geometry.joinSplit2.pins → F128)) (Fin Geometry.joinSplit2.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (x : Stmt) (w : Wit) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    joinSplit2RealGameChk (chk := PublicCheck.pruned joinSplit2S) fq2 Why T stmt head hdr hdrO₁
        hdrO₂ frame R₀ paths₁ paths₂ ser serO Src hblocks Cm M₀ Sat x w c pre post =
      joinSplit2RealGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO Src
        hblocks Cm M₀ Sat x w c pre post :=
  rfl

variable [chk : PublicCheck joinSplit2S] in
/-- `joinSplit2SimGame` with `Decoder.goodChk`, the check of a `PublicCheck`, in place of
`Decoder.good`. `joinSplit2SimGame` is the case `PublicCheck.pruned`. -/
noncomputable def joinSplit2SimGameChk
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 242) (x : Stmt)
    (c : ℕ) (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    PMF (Option γ) :=
  keyPlainSimGameChk R₀ fq2 64 18 17 64 64 joinSplit2_queries₀_le joinSplit2_queries₁_le Why
    (joinSplit2Layout p P.witnessWords hblocks) joinSplit2Piv paths₁ paths₂ ser serO T 128
    joinSplit2Bits stmt head hdr hdrO₁ hdrO₂ frame x c pre post

/-- **The simulated game at IronwoodJoinSplit with two inputs.** `keyPlainSimGame` at the parameters
of `joinSplit2RealGame`. Neither a witness nor a relation is an argument. -/
noncomputable def joinSplit2SimGame
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 242) (x : Stmt)
    (c : ℕ) (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    PMF (Option γ) :=
  joinSplit2SimGameChk (chk := PublicCheck.pruned joinSplit2S) fq2 Why T stmt head hdr hdrO₁ hdrO₂
    frame R₀ paths₁ paths₂ ser serO hblocks x c pre post

variable [chk : PublicCheck joinSplit2S] in
/-- `joinSplit2_rom_successOnly_finite_security` for the check of a `PublicCheck`: the same
statement with `Decoder.goodChk` in place of `Decoder.good`.
`joinSplit2_rom_successOnly_finite_security` is the case `PublicCheck.pruned`. -/
theorem joinSplit2_rom_successOnly_chk_finite_security
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 242)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit
      (Hd × (Fin Geometry.joinSplit2.pins → F128)) (Fin Geometry.joinSplit2.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.joinSplit2.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 64 18 17 64 64
        joinSplit2_queries₀_le joinSplit2_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64) {Tt : ℕ}
    (hTt : keyBlocks cbits.length nc 18 128 joinSplit2Bits
      (R₀.nh + nRounds (kind p) rustCnt (schedule p) + 222) ≤ Tt)
    (hsize : Tt ≤ 2 ^ 64) {x : Stmt} {w : Wit} (hw : Sat x w) (c Q₁ Q₃ : ℕ)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ Q₁) (hQ₃ : ∀ j, q₃ j ≤ Q₃)
    (hX : Q₁ + Q₃ + c * (Tt + 2 ^ 20) ≤ 2 ^ 237) :
    EventClose
      (joinSplit2RealGameChk fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO Src
        hblocks Cm M₀ Sat x w c pre post)
      (joinSplit2SimGameChk fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
        hblocks x c pre post)
      (((c * (Q₁ + Q₃ + c * (Tt + 2 ^ 20)) * (2 ^ 22 + 8 * Tt) : ℕ) : ℝ≥0∞) / 2 ^ 256) := by
  have e : R₀.nh + Geometry.joinSplit2.pins + nRounds (kind p) rustCnt (schedule p) + 35 + 66 +
      119 = R₀.nh + nRounds (kind p) rustCnt (schedule p) + 222 := by
    have h2 : Geometry.joinSplit2.pins = 2 := rfl
    omega
  exact key_rom_successOnly_chk_finite_security R₀ fq2 64 18 17 64 64 joinSplit2_queries₀_le
    joinSplit2_queries₁_le Why _ _ paths₁ paths₂ ser serO Src T 128 joinSplit2Bits stmt head hdr
    hdrO₁ hdrO₂ frame joinSplit2_leafRoom (by norm_num) ⟨0, by decide⟩ rfl
    (joinSplit2_squeezes 0).2.2.2 (columnGuess_small (by decide)) Cm M₀ Sat TF hall₀ (by decide)
    hser hserO joinSplit2_openSized hT
    (fun i => (joinSplit2Bits_le i).trans_lt (by norm_num)) hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe
    (by rw [e]; exact hTt) hsize (H := 18) (M := 2 ^ 20) (A := 2 ^ 22) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hw c Q₁ Q₃ hpre hpost hQ₁ hQ₃
    ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hX)).trans (by norm_num))

/-- **Zero knowledge of the designed prover in the random-oracle model at IronwoodJoinSplit with two
inputs, for a step list with given sizes.** For every profile `p` and compiled relation whose
committed words fill `242` blocks of 128 words (`hblocks`), every pair `x`, `w` that satisfies
`Sat`, and sites `T` of the step list with `cbits.length` searches of the compact proof and `nc`
searches of the circuit transcript: `joinSplit2RealGame` and `joinSplit2SimGame` give every event
probabilities that differ by at most `c * X * (2 ^ 22 + 8 * Tt) / 2 ^ 256`, with
`X = Q₁ + Q₃ + c * (Tt + 2 ^ 20)`. `Tt` is any bound on the blocks of one attempt (`hTt`): `R₀.nh`
header samples and the samples of the step list of `p`, `222` squeezes of the binding points and the
opening, the digests and the roots of the streams, and the blocks of the searches.

This is statement 3 of three, `key_rom_successOnly_finite_security` at this opening, with the sizes
of the opening proved (`joinSplit2_openSized`) and the conditions of the first tree without salts
proved (`joinSplit2_leafRoom`, `joinSplit2_squeezes`, `columnGuess_small`). **The profile is a
parameter, and what the theorem needs of it are hypotheses**: `TF`, the facts on the steps of the
clear prover with tables, proved here for no circuit; `hT`, the sizes of the sites of the step list,
which are not a site-by-site reading of the Rust. The others: `hall₀`; the lengths `hser`, `hserO`,
`hstmt`, `hhead`, `hhdr`, `hhdrO₁`, `hhdrO₂`, `hframe`; `hsize`; `hX`; the budgets.

Where each number is read from.

* The geometry `Geometry.joinSplit2` (`32` and `25` positions, the DEEP counts, `266` final words)
  and the trees of `2 ^ 18` and `2 ^ 17` columns follow the DKT26 policy on the occupied
  prefix of `34048` words (`Spec.policy_js2`, `KeyOpening.lean`).
* The bits `joinSplit2Bits`: the formulas of the policy at the occupied words of the key
  (`policyBits_joinSplit2`), with 15 bits per fold at both levels.
* The placement `joinSplit2S`, the fixed placement with its region of 3072 words, the reject of a
  zero coin and the public check: the design (`notes/fixed-placement.md`), not the Rust at
  `9e958c4c`.
* The sites of the opening, the step list of a profile and the decoder: readings at `aebabca8`, with
  the geometry and the profile as parameters.
* The hash suite: `8fd5d966`. The leaves of the first tree, without salts: `18b3a519`.
* The caps `64` and `128`, the wide challenges of `64` blocks and the pivots: the model.

The scope and what is not shown are those of `key_rom_successOnly_finite_security`: a success-only
view of one published proof, a statement fixed before the oracles are drawn, classical random
oracles, and no completeness. -/
theorem joinSplit2_rom_successOnly_finite_security
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 242)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit
      (Hd × (Fin Geometry.joinSplit2.pins → F128)) (Fin Geometry.joinSplit2.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.joinSplit2.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 64 18 17 64 64
        joinSplit2_queries₀_le joinSplit2_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64) {Tt : ℕ}
    (hTt : keyBlocks cbits.length nc 18 128 joinSplit2Bits
      (R₀.nh + nRounds (kind p) rustCnt (schedule p) + 222) ≤ Tt)
    (hsize : Tt ≤ 2 ^ 64) {x : Stmt} {w : Wit} (hw : Sat x w) (c Q₁ Q₃ : ℕ)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ Q₁) (hQ₃ : ∀ j, q₃ j ≤ Q₃)
    (hX : Q₁ + Q₃ + c * (Tt + 2 ^ 20) ≤ 2 ^ 237) :
    EventClose
      (joinSplit2RealGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO Src
        hblocks Cm M₀ Sat x w c pre post)
      (joinSplit2SimGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
        hblocks x c pre post)
      (((c * (Q₁ + Q₃ + c * (Tt + 2 ^ 20)) * (2 ^ 22 + 8 * Tt) : ℕ) : ℝ≥0∞) / 2 ^ 256) :=
  joinSplit2_rom_successOnly_chk_finite_security (chk := PublicCheck.pruned joinSplit2S) fq2 Why T
    stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO Src hblocks Cm M₀ Sat TF hall₀ hser
    hserO hT hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hTt hsize hw c Q₁ Q₃ hpre hpost hQ₁ hQ₃ hX

variable [chk : PublicCheck joinSplit2S] in
/-- `joinSplit2_rom_numeric_successOnly_finite_security_of_le` for the check of a `PublicCheck`: the
same statement with `Decoder.goodChk` in place of `Decoder.good`.
`joinSplit2_rom_numeric_successOnly_finite_security_of_le` is the case `PublicCheck.pruned`. -/
theorem joinSplit2_rom_numeric_successOnly_finite_security_of_le_chk
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 242)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit
      (Hd × (Fin Geometry.joinSplit2.pins → F128)) (Fin Geometry.joinSplit2.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.joinSplit2.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 64 18 17 64 64
        joinSplit2_queries₀_le joinSplit2_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 357) (hnc : nc ≤ 40)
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
      (joinSplit2RealGameChk fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO Src
        hblocks Cm M₀ Sat x w c pre post)
      (joinSplit2SimGameChk fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
        hblocks x c pre post)
      (1 / 2 ^ 149) := by
  have h16 : (2 : ℕ) ^ 16 = 65536 := by norm_num
  have hTt : keyBlocks cbits.length nc 18 128 joinSplit2Bits
      (R₀.nh + nRounds (kind p) rustCnt (schedule p) + 222) ≤ 130811017 := by
    refine ((keyBlocks_mono 18 128 joinSplit2Bits hcb hnc le_rfl).trans_eq
      (joinSplit2_keyBlocks _)).trans ?_
    omega
  exact (joinSplit2_rom_successOnly_chk_finite_security fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀
    paths₁ paths₂ ser serO Src hblocks Cm M₀ Sat TF hall₀ hser hserO hT hstmt hhead hhdr hhdrO₁
    hhdrO₂ hframe hTt (by norm_num) hw c (2 ^ 64) (2 ^ 64) hpre hpost hQ₁ hQ₃
    ((Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _).trans (by norm_num))).mono
    (key_numeric_error_bound_le hc (e := 107) (by norm_num) (by norm_num))

/-- **IronwoodJoinSplit with two inputs, for a step list of at most the sizes of the key: the real
game and the simulated game of the designed prover are within `1 / 2 ^ 149`, for at most `2 ^ 10`
attempts and an observer that asks each oracle at most `2 ^ 64` times before the proof and `2 ^ 64`
times after it.** `joinSplit2_rom_successOnly_finite_security` with its distance evaluated, for a
step list with at most `357` searches of the compact proof and at most `40` of the circuit
transcript (`hcb`, `hnc`) and at most `2 ^ 16` samples of the header reading and the step list
together (`hn`). Then an attempt reads at most `130811017` blocks (`joinSplit2_keyBlocks`), and
`c * X * (2 ^ 22 + 8 * Tt)` is at most `2 ^ 107`. The number is a bound that is proved, not the
distance of the two games.

**The bounds `hcb`, `hnc` fix counts of searches, not a profile**: `p` is a parameter, `TF` and `hT`
are hypotheses, and no theorem says that the relation of this key has a profile and sites that
satisfy them. The readings, the scope and what is not shown are those of
`joinSplit2_rom_successOnly_finite_security`. -/
theorem joinSplit2_rom_numeric_successOnly_finite_security_of_le
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 242)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit
      (Hd × (Fin Geometry.joinSplit2.pins → F128)) (Fin Geometry.joinSplit2.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.joinSplit2.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 64 18 17 64 64
        joinSplit2_queries₀_le joinSplit2_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 357) (hnc : nc ≤ 40)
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
      (joinSplit2RealGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO Src
        hblocks Cm M₀ Sat x w c pre post)
      (joinSplit2SimGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
        hblocks x c pre post)
      (1 / 2 ^ 149) :=
  joinSplit2_rom_numeric_successOnly_finite_security_of_le_chk
    (chk := PublicCheck.pruned joinSplit2S) fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁
    paths₂ ser serO Src hblocks Cm M₀ Sat TF hall₀ hser hserO hT hcb hnc hn hstmt hhead hhdr hhdrO₁
    hhdrO₂ hframe hw hc hpre hpost hQ₁ hQ₃

/-- **IronwoodJoinSplit with two inputs: the real game and the simulated game of the designed prover
are within `1 / 2 ^ 149`**, for at most `2 ^ 10` attempts and `2 ^ 64` queries to each oracle before
and after the proof. `joinSplit2_rom_numeric_successOnly_finite_security_of_le` at the sizes of this
key: `30916` data words (`hdata`), which fill the `242` blocks of the opening, and `415` searches,
`357` of the compact proof (`hcb`), 18 of the opening and `40` of the circuit transcript (`hT`).

The three numbers are measurements of one honest proof of the Rust at `9e958c4c`
(`KeySizes.joinSplit2`, `notes/key-profiles-tz.md`, section 2). **They fix a data length and counts
of searches, not a profile**: `p` is a parameter, `TF` (the facts on the steps of the clear prover)
and `hT` (the sizes of the sites of the step list) are hypotheses, and no theorem says that the
relation of this key has a profile and sites that satisfy them. The readings behind the numbers of
the opening, the scope and what is not shown are at `joinSplit2_rom_successOnly_finite_security`. -/
theorem joinSplit2_rom_numeric_successOnly_finite_security
    (hdata : dataWords p P.witnessWords = 30916)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit
      (Hd × (Fin Geometry.joinSplit2.pins → F128)) (Fin Geometry.joinSplit2.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.joinSplit2.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 64 18 17 64 64
        joinSplit2_queries₀_le joinSplit2_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {cbits : List ℕ} (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits 40)
    (hcb : cbits.length = 357)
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
      (joinSplit2RealGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO Src
        (congrArg (fun n => (n + 127) / 128) hdata) Cm M₀ Sat x w c pre post)
      (joinSplit2SimGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
        (congrArg (fun n => (n + 127) / 128) hdata) x c pre post)
      (1 / 2 ^ 149) :=
  joinSplit2_rom_numeric_successOnly_finite_security_of_le fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame
    R₀ paths₁ paths₂ ser serO Src
    (congrArg (fun n => (n + 127) / 128) hdata) Cm M₀ Sat TF hall₀ hser hserO hT hcb.le le_rfl hn
    hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hc hpre hpost hQ₁ hQ₃

end JoinSplit2

/-! ### OrchardRecovery -/

section OrchardRecovery

variable (R₀ : HeaderReading Stmt HC Hd header Geometry.orchardRecovery)
  {P : Compiled p Fp Fq2 Stmt (Hd × (Fin Geometry.orchardRecovery.pins → F128))
    (Fin Geometry.orchardRecovery.pins → F128)}
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 18 + 2 ^ 17)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.orchardRecovery.pins → F128) (Chunk (sorts Fp Fq2)) F128 →
    List UInt8)
  (Src : Source p Fp Fq2 Stmt (Hd × (Fin Geometry.orchardRecovery.pins → F128))
    (Fin Geometry.orchardRecovery.pins → F128))

/-- **The real game at OrchardRecovery.** `keyPlainRealGame` at `Geometry.orchardRecovery`, the
placement `orchardRecoveryS`, the layout `orchardRecoveryLayout` and the pivots
`orchardRecoveryPiv`, with trees of `2 ^ 18` and `2 ^ 17` columns, the caps `64` of the two loops of
the positions and wide challenges of `64` blocks, the cap `128` of the searches that have none in
the Rust, and the bits `recovery16Bits` of the 18 searches of the opening. The sites `T` of the step
list are a parameter. -/
noncomputable def orchardRecoveryRealGame
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 270)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit
      (Hd × (Fin Geometry.orchardRecovery.pins → F128)) (Fin Geometry.orchardRecovery.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (x : Stmt) (w : Wit) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  keyPlainRealGame R₀ fq2 64 18 17 64 64 orchardRecovery_queries₀_le orchardRecovery_queries₁_le Why
    (orchardRecoveryLayout p P.witnessWords hblocks) orchardRecoveryPiv paths₁ paths₂ ser serO Src T
    128 recovery16Bits stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w c pre post

/-- **The simulated game at OrchardRecovery.** `keyPlainSimGame` at the parameters of
`orchardRecoveryRealGame`. Neither a witness nor a relation is an argument. -/
noncomputable def orchardRecoverySimGame
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 270) (x : Stmt)
    (c : ℕ) (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    PMF (Option γ) :=
  keyPlainSimGame R₀ fq2 64 18 17 64 64 orchardRecovery_queries₀_le orchardRecovery_queries₁_le Why
    (orchardRecoveryLayout p P.witnessWords hblocks) orchardRecoveryPiv paths₁ paths₂ ser serO T 128
    recovery16Bits stmt head hdr hdrO₁ hdrO₂ frame x c pre post

/-- **Zero knowledge of the designed prover in the random-oracle model at OrchardRecovery, for a
step list with given sizes.** For every profile `p` and compiled relation whose committed words fill
`270` blocks of 128 words (`hblocks`), every pair `x`, `w` that satisfies `Sat`, and sites `T` of
the step list with `cbits.length` searches of the compact proof and `nc` searches of the circuit
transcript: `orchardRecoveryRealGame` and `orchardRecoverySimGame` give every event probabilities
that differ by at most `c * X * (2 ^ 22 + 8 * Tt) / 2 ^ 256`, with
`X = Q₁ + Q₃ + c * (Tt + 2 ^ 20)`. `Tt` is any bound on the blocks of one attempt (`hTt`): `R₀.nh`
header samples and the samples of the step list of `p`, `227` squeezes of the binding points and the
opening, the digests and the roots of the streams, and the blocks of the searches.

This is statement 3 of three, `key_rom_successOnly_finite_security` at this opening, with the sizes
of the opening proved (`orchardRecovery_openSized`) and the conditions of the first tree without
salts proved (`orchardRecovery_leafRoom`, `orchardRecovery_squeezes`, `columnGuess_small`). **The
profile is a parameter, and what the theorem needs of it are hypotheses**: `TF`, the facts on the
steps of the clear prover with tables, proved here for no circuit; `hT`, the sizes of the sites of
the step list, which are not a site-by-site reading of the Rust. The others: `hall₀`; the lengths
`hser`, `hserO`, `hstmt`, `hhead`, `hhdr`, `hhdrO₁`, `hhdrO₂`, `hframe`; `hsize`; `hX`; the budgets.

Where each number is read from.

* The geometry `Geometry.orchardRecovery` (`33` and `26` positions, the DEEP counts, `294` final
  words) and the trees of `2 ^ 18` and `2 ^ 17` columns follow the DKT26 policy on the occupied
  prefix of `37632` words with 3072 pad words (`Spec.policy_orchard_recovery`, `KeyOpening.lean`),
  as the key probe of common `a71b2fe4` measured.
* The bits `recovery16Bits`: the DKT26 levels at the occupied words of the key
  (`policyBits_orchardRecovery`), with 14 bits per fold at level 0 and 11 at level 1, as the key
  probe of common `a71b2fe4` measured (`notes/fixed-placement.md`, section 3).
* The placement `orchardRecoveryS`, the fixed placement with its region of 3072 words, the reject of
  a zero coin and the public check: the design (`notes/fixed-placement.md`), not the Rust at
  `9e958c4c`.
* The sites of the opening, the step list of a profile and the decoder: readings at `aebabca8`, with
  the geometry and the profile as parameters.
* The hash suite: `8fd5d966`. The leaves of the first tree, without salts: `18b3a519`.
* The caps `64` and `128`, the wide challenges of `64` blocks and the pivots: the model.

The scope and what is not shown are those of `key_rom_successOnly_finite_security`: a success-only
view of one published proof, a statement fixed before the oracles are drawn, classical random
oracles, and no completeness. -/
theorem orchardRecovery_rom_successOnly_finite_security
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 270)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit
      (Hd × (Fin Geometry.orchardRecovery.pins → F128)) (Fin Geometry.orchardRecovery.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.orchardRecovery.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 64 18 17 64 64
        orchardRecovery_queries₀_le orchardRecovery_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64) {Tt : ℕ}
    (hTt : keyBlocks cbits.length nc 18 128 recovery16Bits
      (R₀.nh + nRounds (kind p) rustCnt (schedule p) + 227) ≤ Tt)
    (hsize : Tt ≤ 2 ^ 64) {x : Stmt} {w : Wit} (hw : Sat x w) (c Q₁ Q₃ : ℕ)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ Q₁) (hQ₃ : ∀ j, q₃ j ≤ Q₃)
    (hX : Q₁ + Q₃ + c * (Tt + 2 ^ 20) ≤ 2 ^ 237) :
    EventClose
      (orchardRecoveryRealGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
        Src hblocks Cm M₀ Sat x w c pre post)
      (orchardRecoverySimGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
        hblocks x c pre post)
      (((c * (Q₁ + Q₃ + c * (Tt + 2 ^ 20)) * (2 ^ 22 + 8 * Tt) : ℕ) : ℝ≥0∞) / 2 ^ 256) := by
  have e : R₀.nh + Geometry.orchardRecovery.pins + nRounds (kind p) rustCnt (schedule p) + 35 + 66 +
      124 = R₀.nh + nRounds (kind p) rustCnt (schedule p) + 227 := by
    have h2 : Geometry.orchardRecovery.pins = 2 := rfl
    omega
  exact key_rom_successOnly_finite_security R₀ fq2 64 18 17 64 64 orchardRecovery_queries₀_le
    orchardRecovery_queries₁_le Why _ _ paths₁ paths₂ ser serO Src T 128 recovery16Bits stmt head
    hdr hdrO₁ hdrO₂ frame orchardRecovery_leafRoom (by norm_num) ⟨0, by decide⟩ rfl
    (orchardRecovery_squeezes 0).2.2.2 (columnGuess_small (by decide)) Cm M₀ Sat TF hall₀
    (by decide) hser hserO orchardRecovery_openSized hT
    (fun i => (recovery16Bits_le i).trans_lt (by norm_num)) hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe
    (by rw [e]; exact hTt) hsize (H := 18) (M := 2 ^ 20) (A := 2 ^ 22) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hw c Q₁ Q₃ hpre hpost hQ₁ hQ₃
    ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hX)).trans (by norm_num))

/-- **OrchardRecovery, for a step list of at most the sizes of the key: the real game and the
simulated game of the designed prover are within `1 / 2 ^ 149`, for at most `2 ^ 10` attempts and an
observer that asks each oracle at most `2 ^ 64` times before the proof and `2 ^ 64` times after
it.** `orchardRecovery_rom_successOnly_finite_security` with its distance evaluated, for a step list
with at most `369` searches of the compact proof and at most `41` of the circuit transcript (`hcb`,
`hnc`) and at most `2 ^ 16` samples of the header reading and the step list together (`hn`). Then an
attempt reads at most `111543463` blocks (`orchardRecovery_keyBlocks`), and
`c * X * (2 ^ 22 + 8 * Tt)` is at most `2 ^ 107`. The number is a bound that is proved, not the
distance of the two games.

**The bounds `hcb`, `hnc` fix counts of searches, not a profile**: `p` is a parameter, `TF` and `hT`
are hypotheses, and no theorem says that the relation of this key has a profile and sites that
satisfy them. The readings, the scope and what is not shown are those of
`orchardRecovery_rom_successOnly_finite_security`. -/
theorem orchardRecovery_rom_numeric_successOnly_finite_security_of_le
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 270)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit
      (Hd × (Fin Geometry.orchardRecovery.pins → F128)) (Fin Geometry.orchardRecovery.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.orchardRecovery.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 64 18 17 64 64
        orchardRecovery_queries₀_le orchardRecovery_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 369) (hnc : nc ≤ 41)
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
      (orchardRecoveryRealGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
        Src hblocks Cm M₀ Sat x w c pre post)
      (orchardRecoverySimGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
        hblocks x c pre post)
      (1 / 2 ^ 149) := by
  have h16 : (2 : ℕ) ^ 16 = 65536 := by norm_num
  have hTt : keyBlocks cbits.length nc 18 128 recovery16Bits
      (R₀.nh + nRounds (kind p) rustCnt (schedule p) + 227) ≤ 111543463 := by
    refine ((keyBlocks_mono 18 128 recovery16Bits hcb hnc le_rfl).trans_eq
      (orchardRecovery_keyBlocks _)).trans ?_
    omega
  exact (orchardRecovery_rom_successOnly_finite_security fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame
    R₀ paths₁ paths₂ ser serO Src hblocks Cm M₀ Sat TF hall₀ hser hserO hT hstmt hhead hhdr hhdrO₁
    hhdrO₂ hframe hTt (by norm_num) hw c (2 ^ 64) (2 ^ 64) hpre hpost hQ₁ hQ₃
    ((Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _).trans (by norm_num))).mono
    (key_numeric_error_bound_le hc (e := 107) (by norm_num) (by norm_num))

/-- **OrchardRecovery: the real game and the simulated game of the designed prover are within
`1 / 2 ^ 149`**, for at most `2 ^ 10` attempts and `2 ^ 64` queries to each oracle before and after
the proof. `orchardRecovery_rom_numeric_successOnly_finite_security_of_le` at the sizes of this key:
`34525` data words (`hdata`), which fill the `270` blocks of the opening, and `428` searches, `369`
of the compact proof (`hcb`), 18 of the opening and `41` of the circuit transcript (`hT`).

The three numbers are measurements of one honest proof of the Rust at `9e958c4c`
(`KeySizes.orchardRecovery`, `notes/key-profiles-tz.md`, section 2). **They fix a data length and
counts of searches, not a profile**: `p` is a parameter, `TF` (the facts on the steps of the clear
prover) and `hT` (the sizes of the sites of the step list) are hypotheses, and no theorem says that
the relation of this key has a profile and sites that satisfy them. The readings behind the numbers
of the opening, the scope and what is not shown are at
`orchardRecovery_rom_successOnly_finite_security`. -/
theorem orchardRecovery_rom_numeric_successOnly_finite_security
    (hdata : dataWords p P.witnessWords = 34525)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit
      (Hd × (Fin Geometry.orchardRecovery.pins → F128)) (Fin Geometry.orchardRecovery.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.orchardRecovery.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 64 18 17 64 64
        orchardRecovery_queries₀_le orchardRecovery_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {cbits : List ℕ} (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits 41)
    (hcb : cbits.length = 369)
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
      (orchardRecoveryRealGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
        Src (congrArg (fun n => (n + 127) / 128) hdata) Cm M₀ Sat x w c pre post)
      (orchardRecoverySimGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
        (congrArg (fun n => (n + 127) / 128) hdata) x c pre post)
      (1 / 2 ^ 149) :=
  orchardRecovery_rom_numeric_successOnly_finite_security_of_le fq2 Why T stmt head hdr hdrO₁ hdrO₂
    frame R₀
    paths₁ paths₂ ser serO Src
    (congrArg (fun n => (n + 127) / 128) hdata) Cm M₀ Sat TF hall₀ hser hserO hT hcb.le le_rfl hn
    hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hc hpre hpost hQ₁ hQ₃

end OrchardRecovery

/-! ### SaplingRecovery -/

section SaplingRecovery

variable (R₀ : HeaderReading Stmt HC Hd header Geometry.saplingRecovery)
  {P : Compiled p Fp Fq2 Stmt (Hd × (Fin Geometry.saplingRecovery.pins → F128))
    (Fin Geometry.saplingRecovery.pins → F128)}
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 18 + 2 ^ 17)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.saplingRecovery.pins → F128) (Chunk (sorts Fp Fq2)) F128 →
    List UInt8)
  (Src : Source p Fp Fq2 Stmt (Hd × (Fin Geometry.saplingRecovery.pins → F128))
    (Fin Geometry.saplingRecovery.pins → F128))

/-- **The real game at SaplingRecovery.** `keyPlainRealGame` at `Geometry.saplingRecovery`, the
placement `saplingRecoveryS`, the layout `saplingRecoveryLayout` and the pivots
`saplingRecoveryPiv`, with trees of `2 ^ 18` and `2 ^ 17` columns, the caps `64` of the two loops of
the positions and wide challenges of `64` blocks, the cap `128` of the searches that have none in
the Rust, and the bits `recovery16Bits` of the 18 searches of the opening. The sites `T` of the step
list are a parameter. -/
noncomputable def saplingRecoveryRealGame
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 406)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit
      (Hd × (Fin Geometry.saplingRecovery.pins → F128)) (Fin Geometry.saplingRecovery.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (x : Stmt) (w : Wit) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  keyPlainRealGame R₀ fq2 64 18 17 64 64 saplingRecovery_queries₀_le saplingRecovery_queries₁_le Why
    (saplingRecoveryLayout p P.witnessWords hblocks) saplingRecoveryPiv paths₁ paths₂ ser serO Src T
    128 recovery16Bits stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w c pre post

/-- **The simulated game at SaplingRecovery.** `keyPlainSimGame` at the parameters of
`saplingRecoveryRealGame`. Neither a witness nor a relation is an argument. -/
noncomputable def saplingRecoverySimGame
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 406) (x : Stmt)
    (c : ℕ) (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    PMF (Option γ) :=
  keyPlainSimGame R₀ fq2 64 18 17 64 64 saplingRecovery_queries₀_le saplingRecovery_queries₁_le Why
    (saplingRecoveryLayout p P.witnessWords hblocks) saplingRecoveryPiv paths₁ paths₂ ser serO T 128
    recovery16Bits stmt head hdr hdrO₁ hdrO₂ frame x c pre post

/-- **Zero knowledge of the designed prover in the random-oracle model at SaplingRecovery, for a
step list with given sizes.** For every profile `p` and compiled relation whose committed words fill
`406` blocks of 128 words (`hblocks`), every pair `x`, `w` that satisfies `Sat`, and sites `T` of
the step list with `cbits.length` searches of the compact proof and `nc` searches of the circuit
transcript: `saplingRecoveryRealGame` and `saplingRecoverySimGame` give every event probabilities
that differ by at most `c * X * (2 ^ 22 + 8 * Tt) / 2 ^ 256`, with
`X = Q₁ + Q₃ + c * (Tt + 2 ^ 20)`. `Tt` is any bound on the blocks of one attempt (`hTt`): `R₀.nh`
header samples and the samples of the step list of `p`, `230` squeezes of the binding points and the
opening, the digests and the roots of the streams, and the blocks of the searches.

This is statement 3 of three, `key_rom_successOnly_finite_security` at this opening, with the sizes
of the opening proved (`saplingRecovery_openSized`) and the conditions of the first tree without
salts proved (`saplingRecovery_leafRoom`, `saplingRecovery_squeezes`, `columnGuess_small`). **The
profile is a parameter, and what the theorem needs of it are hypotheses**: `TF`, the facts on the
steps of the clear prover with tables, proved here for no circuit; `hT`, the sizes of the sites of
the step list, which are not a site-by-site reading of the Rust. The others: `hall₀`; the lengths
`hser`, `hserO`, `hstmt`, `hhead`, `hhdr`, `hhdrO₁`, `hhdrO₂`, `hframe`; `hsize`; `hX`; the budgets.

Where each number is read from.

* The geometry `Geometry.saplingRecovery` (`36` and `28` positions, the DEEP counts, `430` final
  words) and the trees of `2 ^ 18` and `2 ^ 17` columns follow the DKT26 policy on the occupied
  prefix of `55040` words with 3072 pad words (`Spec.policy_sapling_recovery`, `KeyOpening.lean`),
  as the key probe of common `a71b2fe4` measured.
* The bits `recovery16Bits`: the DKT26 levels at the occupied words of the key
  (`policyBits_saplingRecovery`), with 14 bits per fold at level 0 and 11 at level 1, as the key
  probe of common `a71b2fe4` measured (`notes/fixed-placement.md`, section 3).
* The placement `saplingRecoveryS`, the fixed placement with its region of 3072 words, the reject of
  a zero coin and the public check: the design (`notes/fixed-placement.md`), not the Rust at
  `9e958c4c`.
* The sites of the opening, the step list of a profile and the decoder: readings at `aebabca8`, with
  the geometry and the profile as parameters.
* The hash suite: `8fd5d966`. The leaves of the first tree, without salts: `18b3a519`.
* The caps `64` and `128`, the wide challenges of `64` blocks and the pivots: the model.

The scope and what is not shown are those of `key_rom_successOnly_finite_security`: a success-only
view of one published proof, a statement fixed before the oracles are drawn, classical random
oracles, and no completeness. -/
theorem saplingRecovery_rom_successOnly_finite_security
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 406)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit
      (Hd × (Fin Geometry.saplingRecovery.pins → F128)) (Fin Geometry.saplingRecovery.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.saplingRecovery.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 64 18 17 64 64
        saplingRecovery_queries₀_le saplingRecovery_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64) {Tt : ℕ}
    (hTt : keyBlocks cbits.length nc 18 128 recovery16Bits
      (R₀.nh + nRounds (kind p) rustCnt (schedule p) + 230) ≤ Tt)
    (hsize : Tt ≤ 2 ^ 64) {x : Stmt} {w : Wit} (hw : Sat x w) (c Q₁ Q₃ : ℕ)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ Q₁) (hQ₃ : ∀ j, q₃ j ≤ Q₃)
    (hX : Q₁ + Q₃ + c * (Tt + 2 ^ 20) ≤ 2 ^ 237) :
    EventClose
      (saplingRecoveryRealGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
        Src hblocks Cm M₀ Sat x w c pre post)
      (saplingRecoverySimGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
        hblocks x c pre post)
      (((c * (Q₁ + Q₃ + c * (Tt + 2 ^ 20)) * (2 ^ 22 + 8 * Tt) : ℕ) : ℝ≥0∞) / 2 ^ 256) := by
  have e : R₀.nh + Geometry.saplingRecovery.pins + nRounds (kind p) rustCnt (schedule p) + 35 + 66 +
      127 = R₀.nh + nRounds (kind p) rustCnt (schedule p) + 230 := by
    have h2 : Geometry.saplingRecovery.pins = 2 := rfl
    omega
  exact key_rom_successOnly_finite_security R₀ fq2 64 18 17 64 64 saplingRecovery_queries₀_le
    saplingRecovery_queries₁_le Why _ _ paths₁ paths₂ ser serO Src T 128 recovery16Bits stmt head
    hdr hdrO₁ hdrO₂ frame saplingRecovery_leafRoom (by norm_num) ⟨0, by decide⟩ rfl
    (saplingRecovery_squeezes 0).2.2.2 (columnGuess_small (by decide)) Cm M₀ Sat TF hall₀
    (by decide) hser hserO saplingRecovery_openSized hT
    (fun i => (recovery16Bits_le i).trans_lt (by norm_num)) hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe
    (by rw [e]; exact hTt) hsize (H := 18) (M := 2 ^ 20) (A := 2 ^ 22) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hw c Q₁ Q₃ hpre hpost hQ₁ hQ₃
    ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hX)).trans (by norm_num))

/-- **SaplingRecovery, for a step list of at most the sizes of the key: the real game and the
simulated game of the designed prover are within `1 / 2 ^ 149`, for at most `2 ^ 10` attempts and an
observer that asks each oracle at most `2 ^ 64` times before the proof and `2 ^ 64` times after
it.** `saplingRecovery_rom_successOnly_finite_security` with its distance evaluated, for a step list
with at most `370` searches of the compact proof and at most `43` of the circuit transcript (`hcb`,
`hnc`) and at most `2 ^ 16` samples of the header reading and the step list together (`hn`). Then an
attempt reads at most `111871159` blocks (`saplingRecovery_keyBlocks`), and
`c * X * (2 ^ 22 + 8 * Tt)` is at most `2 ^ 107`. The number is a bound that is proved, not the
distance of the two games.

**The bounds `hcb`, `hnc` fix counts of searches, not a profile**: `p` is a parameter, `TF` and `hT`
are hypotheses, and no theorem says that the relation of this key has a profile and sites that
satisfy them. The readings, the scope and what is not shown are those of
`saplingRecovery_rom_successOnly_finite_security`. -/
theorem saplingRecovery_rom_numeric_successOnly_finite_security_of_le
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 406)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit
      (Hd × (Fin Geometry.saplingRecovery.pins → F128)) (Fin Geometry.saplingRecovery.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.saplingRecovery.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 64 18 17 64 64
        saplingRecovery_queries₀_le saplingRecovery_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 370) (hnc : nc ≤ 43)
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
      (saplingRecoveryRealGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
        Src hblocks Cm M₀ Sat x w c pre post)
      (saplingRecoverySimGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
        hblocks x c pre post)
      (1 / 2 ^ 149) := by
  have h16 : (2 : ℕ) ^ 16 = 65536 := by norm_num
  have hTt : keyBlocks cbits.length nc 18 128 recovery16Bits
      (R₀.nh + nRounds (kind p) rustCnt (schedule p) + 230) ≤ 111871159 := by
    refine ((keyBlocks_mono 18 128 recovery16Bits hcb hnc le_rfl).trans_eq
      (saplingRecovery_keyBlocks _)).trans ?_
    omega
  exact (saplingRecovery_rom_successOnly_finite_security fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame
    R₀ paths₁ paths₂ ser serO Src hblocks Cm M₀ Sat TF hall₀ hser hserO hT hstmt hhead hhdr hhdrO₁
    hhdrO₂ hframe hTt (by norm_num) hw c (2 ^ 64) (2 ^ 64) hpre hpost hQ₁ hQ₃
    ((Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _).trans (by norm_num))).mono
    (key_numeric_error_bound_le hc (e := 107) (by norm_num) (by norm_num))

/-- **SaplingRecovery: the real game and the simulated game of the designed prover are within
`1 / 2 ^ 149`**, for at most `2 ^ 10` attempts and `2 ^ 64` queries to each oracle before and after
the proof. `saplingRecovery_rom_numeric_successOnly_finite_security_of_le` at the sizes of this key:
`51932` data words (`hdata`), which fill the `406` blocks of the opening, and `431` searches, `370`
of the compact proof (`hcb`), 18 of the opening and `43` of the circuit transcript (`hT`).

The three numbers are measurements of one honest proof of the Rust (`KeySizes.saplingRecovery`,
`notes/key-profiles-tz.md`, section 2): the searches at `9e958c4c`, the data words at upstream
`18b3a519`, where the public withdrawal limit (upstream `dfe5dda7`) adds one witness word to the
`51931` of `9e958c4c`. **They fix a data length and counts of searches, not a profile**: `p` is a
parameter, `TF` (the facts on the steps of the clear prover) and `hT` (the sizes of the sites of
the step list) are hypotheses, and no theorem says that the relation of this key has a profile and
sites that satisfy them. The readings behind the numbers of the opening, the scope and what is not
shown are at `saplingRecovery_rom_successOnly_finite_security`. -/
theorem saplingRecovery_rom_numeric_successOnly_finite_security
    (hdata : dataWords p P.witnessWords = 51932)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit
      (Hd × (Fin Geometry.saplingRecovery.pins → F128)) (Fin Geometry.saplingRecovery.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.saplingRecovery.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 64 18 17 64 64
        saplingRecovery_queries₀_le saplingRecovery_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {cbits : List ℕ} (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits 43)
    (hcb : cbits.length = 370)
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
      (saplingRecoveryRealGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
        Src (congrArg (fun n => (n + 127) / 128) hdata) Cm M₀ Sat x w c pre post)
      (saplingRecoverySimGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
        (congrArg (fun n => (n + 127) / 128) hdata) x c pre post)
      (1 / 2 ^ 149) :=
  saplingRecovery_rom_numeric_successOnly_finite_security_of_le fq2 Why T stmt head hdr hdrO₁ hdrO₂
    frame R₀
    paths₁ paths₂ ser serO Src
    (congrArg (fun n => (n + 127) / 128) hdata) Cm M₀ Sat TF hall₀ hser hserO hT hcb.le le_rfl hn
    hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hc hpre hpost hQ₁ hQ₃

end SaplingRecovery

/-! ### IronwoodJoinSplit with five inputs -/

section JoinSplit5

variable (R₀ : HeaderReading Stmt HC Hd header Geometry.joinSplit5)
  {P : Compiled p Fp Fq2 Stmt (Hd × (Fin Geometry.joinSplit5.pins → F128))
    (Fin Geometry.joinSplit5.pins → F128)}
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 19 + 2 ^ 18)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.joinSplit5.pins → F128) (Chunk (sorts Fp Fq2)) F128 →
    List UInt8)
  (Src : Source p Fp Fq2 Stmt (Hd × (Fin Geometry.joinSplit5.pins → F128))
    (Fin Geometry.joinSplit5.pins → F128))

/-- **The real game at IronwoodJoinSplit with five inputs.** `keyPlainRealGame` at
`Geometry.joinSplit5`, the placement `joinSplit5S`, the layout `joinSplit5Layout` and the pivots
`joinSplit5Piv`, with trees of `2 ^ 19` and `2 ^ 18` columns, the caps `64` of the two loops of the
positions and wide challenges of `64` blocks, the cap `128` of the searches that have none in the
Rust, and the bits `recovery17Bits` of the 18 searches of the opening. The sites `T` of the step
list are a parameter. -/
noncomputable def joinSplit5RealGame
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 542)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit
      (Hd × (Fin Geometry.joinSplit5.pins → F128)) (Fin Geometry.joinSplit5.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (x : Stmt) (w : Wit) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  keyPlainRealGame R₀ fq2 64 19 18 64 64 joinSplit5_queries₀_le joinSplit5_queries₁_le Why
    (joinSplit5Layout p P.witnessWords hblocks) joinSplit5Piv paths₁ paths₂ ser serO Src T
    128 recovery17Bits stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w c pre post

/-- **The simulated game at IronwoodJoinSplit with five inputs.** `keyPlainSimGame` at the
parameters of `joinSplit5RealGame`. Neither a witness nor a relation is an argument. -/
noncomputable def joinSplit5SimGame
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 542) (x : Stmt)
    (c : ℕ) (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    PMF (Option γ) :=
  keyPlainSimGame R₀ fq2 64 19 18 64 64 joinSplit5_queries₀_le joinSplit5_queries₁_le Why
    (joinSplit5Layout p P.witnessWords hblocks) joinSplit5Piv paths₁ paths₂ ser serO T 128
    recovery17Bits stmt head hdr hdrO₁ hdrO₂ frame x c pre post

/-- **Zero knowledge of the designed prover in the random-oracle model at IronwoodJoinSplit with
five inputs, for a step list with given sizes.** For every profile `p` and compiled relation whose
committed words fill `542` blocks of 128 words (`hblocks`), every pair `x`, `w` that satisfies
`Sat`, and sites `T` of the step list with `cbits.length` searches of the compact proof and `nc`
searches of the circuit transcript: `joinSplit5RealGame` and `joinSplit5SimGame` give every event
probabilities that differ by at most `c * X * (2 ^ 23 + 8 * Tt) / 2 ^ 256`, with
`X = Q₁ + Q₃ + c * (Tt + 2 ^ 21)`. `Tt` is any bound on the blocks of one attempt (`hTt`): `R₀.nh`
header samples and the samples of the step list of `p`, `227` squeezes of the binding points and the
opening, the digests and the roots of the streams, and the blocks of the searches.

This is statement 3 of three, `key_rom_successOnly_finite_security` at this opening, with the sizes
of the opening proved (`joinSplit5_openSized`) and the conditions of the first tree without salts
proved (`joinSplit5_leafRoom`, `joinSplit5_squeezes`, `columnGuess_small`). **The profile is a
parameter, and what the theorem needs of it are hypotheses**: `TF`, the facts on the steps of the
clear prover with tables, proved here for no circuit; `hT`, the sizes of the sites of the step list,
which are not a site-by-site reading of the Rust. The others: `hall₀`; the lengths `hser`, `hserO`,
`hstmt`, `hhead`, `hhdr`, `hhdrO₁`, `hhdrO₂`, `hframe`; `hsize`; `hX`; the budgets.

Where each number is read from.

* The geometry `Geometry.joinSplit5` (`33` and `26` positions, the DEEP counts, `566` final words)
  and the trees of `2 ^ 19` and `2 ^ 18` columns follow the DKT26 policy on the occupied prefix
  of `72448` words with 3072 pad words (`Spec.policy_js5`, `KeyOpening.lean`), as the key probe of
  common `a71b2fe4` measured.
* The bits `recovery17Bits`: the DKT26 levels at the occupied words of the key
  (`policyBits_joinSplit5`), with 14 bits per fold at level 0 and 11 at level 1, as the key
  probe of common `a71b2fe4` measured (`notes/fixed-placement.md`, section 3).
* The placement `joinSplit5S`, the fixed placement with its region of 3072 words, the reject of a
  zero coin and the public check: the design (`notes/fixed-placement.md`), not the Rust at
  `9e958c4c`.
* The sites of the opening, the step list of a profile and the decoder: readings at `aebabca8`, with
  the geometry and the profile as parameters.
* The hash suite: `8fd5d966`. The leaves of the first tree, without salts: `18b3a519`.
* The caps `64` and `128`, the wide challenges of `64` blocks and the pivots: the model.

The scope and what is not shown are those of `key_rom_successOnly_finite_security`: a success-only
view of one published proof, a statement fixed before the oracles are drawn, classical random
oracles, and no completeness. -/
theorem joinSplit5_rom_successOnly_finite_security
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 542)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit
      (Hd × (Fin Geometry.joinSplit5.pins → F128)) (Fin Geometry.joinSplit5.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.joinSplit5.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 64 19 18 64 64
        joinSplit5_queries₀_le joinSplit5_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64) {Tt : ℕ}
    (hTt : keyBlocks cbits.length nc 18 128 recovery17Bits
      (R₀.nh + nRounds (kind p) rustCnt (schedule p) + 227) ≤ Tt)
    (hsize : Tt ≤ 2 ^ 64) {x : Stmt} {w : Wit} (hw : Sat x w) (c Q₁ Q₃ : ℕ)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ Q₁) (hQ₃ : ∀ j, q₃ j ≤ Q₃)
    (hX : Q₁ + Q₃ + c * (Tt + 2 ^ 21) ≤ 2 ^ 236) :
    EventClose
      (joinSplit5RealGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO Src
        hblocks Cm M₀ Sat x w c pre post)
      (joinSplit5SimGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
        hblocks x c pre post)
      (((c * (Q₁ + Q₃ + c * (Tt + 2 ^ 21)) * (2 ^ 23 + 8 * Tt) : ℕ) : ℝ≥0∞) / 2 ^ 256) := by
  have e : R₀.nh + Geometry.joinSplit5.pins + nRounds (kind p) rustCnt (schedule p) + 35 + 66 +
      124 = R₀.nh + nRounds (kind p) rustCnt (schedule p) + 227 := by
    have h2 : Geometry.joinSplit5.pins = 2 := rfl
    omega
  exact key_rom_successOnly_finite_security R₀ fq2 64 19 18 64 64 joinSplit5_queries₀_le
    joinSplit5_queries₁_le Why _ _ paths₁ paths₂ ser serO Src T 128 recovery17Bits stmt head hdr
    hdrO₁ hdrO₂ frame joinSplit5_leafRoom (by norm_num) ⟨0, by decide⟩ rfl
    (joinSplit5_squeezes 0).2.2.2 (columnGuess_small (by decide)) Cm M₀ Sat TF hall₀ (by decide)
    hser hserO joinSplit5_openSized hT
    (fun i => (recovery17Bits_le i).trans_lt (by norm_num)) hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe
    (by rw [e]; exact hTt) hsize (H := 19) (M := 2 ^ 21) (A := 2 ^ 23) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hw c Q₁ Q₃ hpre hpost hQ₁ hQ₃
    ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hX)).trans (by norm_num))

/-- **IronwoodJoinSplit with five inputs, for a step list of at most the sizes of the key: the real
game and the simulated game of the designed prover are within `1 / 2 ^ 149`, for at most `2 ^ 10`
attempts and an observer that asks each oracle at most `2 ^ 64` times before the proof and `2 ^ 64`
times after it.** `joinSplit5_rom_successOnly_finite_security` with its distance evaluated, for a
step list with at most `394` searches of the compact proof and at most `44` of the circuit
transcript (`hcb`, `hnc`) and at most `2 ^ 16` samples of the header reading and the step list
together (`hn`). Then an attempt reads at most `113575113` blocks (`joinSplit5_keyBlocks`), and
`c * X * (2 ^ 23 + 8 * Tt)` is at most `2 ^ 107`. The number is a bound that is proved, not the
distance of the two games.

**The bounds `hcb`, `hnc` fix counts of searches, not a profile**: `p` is a parameter, `TF` and `hT`
are hypotheses, and no theorem says that the relation of this key has a profile and sites that
satisfy them. The readings, the scope and what is not shown are those of
`joinSplit5_rom_successOnly_finite_security`. -/
theorem joinSplit5_rom_numeric_successOnly_finite_security_of_le
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 542)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit
      (Hd × (Fin Geometry.joinSplit5.pins → F128)) (Fin Geometry.joinSplit5.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.joinSplit5.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 64 19 18 64 64
        joinSplit5_queries₀_le joinSplit5_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 394) (hnc : nc ≤ 44)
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
      (joinSplit5RealGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO Src
        hblocks Cm M₀ Sat x w c pre post)
      (joinSplit5SimGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
        hblocks x c pre post)
      (1 / 2 ^ 149) := by
  have h16 : (2 : ℕ) ^ 16 = 65536 := by norm_num
  have hTt : keyBlocks cbits.length nc 18 128 recovery17Bits
      (R₀.nh + nRounds (kind p) rustCnt (schedule p) + 227) ≤ 113575113 := by
    refine ((keyBlocks_mono 18 128 recovery17Bits hcb hnc le_rfl).trans_eq
      (joinSplit5_keyBlocks _)).trans ?_
    omega
  exact (joinSplit5_rom_successOnly_finite_security fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀
    paths₁ paths₂ ser serO Src hblocks Cm M₀ Sat TF hall₀ hser hserO hT hstmt hhead hhdr hhdrO₁
    hhdrO₂ hframe hTt (by norm_num) hw c (2 ^ 64) (2 ^ 64) hpre hpost hQ₁ hQ₃
    ((Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _).trans (by norm_num))).mono
    (key_numeric_error_bound_le hc (e := 107) (by norm_num) (by norm_num))

/-- **IronwoodJoinSplit with five inputs: the real game and the simulated game of the designed
prover are within `1 / 2 ^ 149`**, for at most `2 ^ 10` attempts and `2 ^ 64` queries to each oracle
before and after the proof. `joinSplit5_rom_numeric_successOnly_finite_security_of_le` at the sizes
of this key: `69332` data words (`hdata`), which fill the `542` blocks of the opening, and `456`
searches, `394` of the compact proof (`hcb`), 18 of the opening and `44` of the circuit transcript
(`hT`).

The three numbers are measurements of one honest proof of the Rust at `9e958c4c`
(`KeySizes.joinSplit5`, `notes/key-profiles-tz.md`, section 2). **They fix a data length and counts
of searches, not a profile**: `p` is a parameter, `TF` (the facts on the steps of the clear prover)
and `hT` (the sizes of the sites of the step list) are hypotheses, and no theorem says that the
relation of this key has a profile and sites that satisfy them. The readings behind the numbers of
the opening, the scope and what is not shown are at `joinSplit5_rom_successOnly_finite_security`. -/
theorem joinSplit5_rom_numeric_successOnly_finite_security
    (hdata : dataWords p P.witnessWords = 69332)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit
      (Hd × (Fin Geometry.joinSplit5.pins → F128)) (Fin Geometry.joinSplit5.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.joinSplit5.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 64 19 18 64 64
        joinSplit5_queries₀_le joinSplit5_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {cbits : List ℕ} (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits 44)
    (hcb : cbits.length = 394)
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
      (joinSplit5RealGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO Src
        (congrArg (fun n => (n + 127) / 128) hdata) Cm M₀ Sat x w c pre post)
      (joinSplit5SimGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
        (congrArg (fun n => (n + 127) / 128) hdata) x c pre post)
      (1 / 2 ^ 149) :=
  joinSplit5_rom_numeric_successOnly_finite_security_of_le fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame
    R₀ paths₁ paths₂ ser serO Src
    (congrArg (fun n => (n + 127) / 128) hdata) Cm M₀ Sat TF hall₀ hser hserO hT hcb.le le_rfl hn
    hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hc hpre hpost hQ₁ hQ₃

end JoinSplit5

/-! ### The key switch -/

section KeySwitch

variable (R₀ : HeaderReading Stmt HC Hd header Geometry.keySwitch)
  {P : Compiled p Fp Fq2 Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
    (Fin Geometry.keySwitch.pins → F128)}
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 13 + 2 ^ 13)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.keySwitch.pins → F128) (Chunk (sorts Fp Fq2)) F128 →
    List UInt8)
  (Src : Source p Fp Fq2 Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
    (Fin Geometry.keySwitch.pins → F128))

variable [chk : PublicCheck keySwitchS] in
/-- `keySwitchRealGame` with `Decoder.goodChk`, the check of a `PublicCheck`, in place of
`Decoder.good`. `keySwitchRealGame` is the case `PublicCheck.pruned`
(`keySwitchRealGameChk_pruned`). -/
noncomputable def keySwitchRealGameChk (hwords : dataWords p P.witnessWords ≤ 3712)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin Geometry.keySwitch.pins → F128))
      (Fin Geometry.keySwitch.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (x : Stmt) (w : Wit) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  keyPlainRealGameChk R₀ fq2 128 13 13 128 128 keySwitch_queries₀_le keySwitch_queries₁_le Why
    (keySwitchLayout p P.witnessWords hwords) keySwitchPiv paths₁ paths₂ ser serO Src T 128
    keySwitchBits stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w c pre post

/-- **The real game at the key switch.** `keyPlainRealGame` at `Geometry.keySwitch`, the placement
`keySwitchS`, the layout `keySwitchLayout` and the pivots `keySwitchPiv`, with trees of
`2 ^ 13` and `2 ^ 13` columns,
the caps `128` of the two loops of the positions and wide challenges of `128` blocks,
the cap `128` of the searches that have none in the Rust, and the bits `keySwitchBits` of the 18
searches of the opening. The sites `T` of the step list are a parameter. -/
noncomputable def keySwitchRealGame (hwords : dataWords p P.witnessWords ≤ 3712)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin Geometry.keySwitch.pins → F128))
      (Fin Geometry.keySwitch.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (x : Stmt) (w : Wit) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  keyPlainRealGame R₀ fq2 128 13 13 128 128 keySwitch_queries₀_le keySwitch_queries₁_le Why
    (keySwitchLayout p P.witnessWords hwords) keySwitchPiv paths₁ paths₂ ser serO Src T 128
    keySwitchBits stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w c pre post

/-- At the pruned check, `keySwitchRealGameChk` is `keySwitchRealGame`. -/
theorem keySwitchRealGameChk_pruned (hwords : dataWords p P.witnessWords ≤ 3712)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin Geometry.keySwitch.pins → F128))
      (Fin Geometry.keySwitch.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (x : Stmt) (w : Wit) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    keySwitchRealGameChk (chk := PublicCheck.pruned keySwitchS) fq2 Why T stmt head hdr hdrO₁ hdrO₂
        frame R₀ paths₁ paths₂ ser serO Src hwords Cm M₀ Sat x w c pre post =
      keySwitchRealGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO Src
        hwords Cm M₀ Sat x w c pre post :=
  rfl

variable [chk : PublicCheck keySwitchS] in
/-- `keySwitchSimGame` with `Decoder.goodChk`, the check of a `PublicCheck`, in place of
`Decoder.good`. `keySwitchSimGame` is the case `PublicCheck.pruned`. -/
noncomputable def keySwitchSimGameChk (hwords : dataWords p P.witnessWords ≤ 3712) (x : Stmt)
    (c : ℕ) (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    PMF (Option γ) :=
  keyPlainSimGameChk R₀ fq2 128 13 13 128 128 keySwitch_queries₀_le keySwitch_queries₁_le Why
    (keySwitchLayout p P.witnessWords hwords) keySwitchPiv paths₁ paths₂ ser serO T 128
    keySwitchBits stmt head hdr hdrO₁ hdrO₂ frame x c pre post

/-- **The simulated game at the key switch.** `keyPlainSimGame` at the parameters of
`keySwitchRealGame`. Neither a witness nor a relation is an argument. -/
noncomputable def keySwitchSimGame (hwords : dataWords p P.witnessWords ≤ 3712) (x : Stmt)
    (c : ℕ) (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    PMF (Option γ) :=
  keySwitchSimGameChk (chk := PublicCheck.pruned keySwitchS) fq2 Why T stmt head hdr hdrO₁ hdrO₂
    frame R₀ paths₁ paths₂ ser serO hwords x c pre post

variable [chk : PublicCheck keySwitchS] in
/-- `keySwitch_rom_successOnly_finite_security` for the check of a `PublicCheck`: the same statement
with `Decoder.goodChk` in place of `Decoder.good`. `keySwitch_rom_successOnly_finite_security` is
the case `PublicCheck.pruned`. -/
theorem keySwitch_rom_successOnly_chk_finite_security
    (hwords : dataWords p P.witnessWords ≤ 3712)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin Geometry.keySwitch.pins → F128))
      (Fin Geometry.keySwitch.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.keySwitch.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 128 13 13 128 128
        keySwitch_queries₀_le keySwitch_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64) {Tt : ℕ}
    (hTt : keyBlocks cbits.length nc 18 128 keySwitchBits
      (R₀.nh + nRounds (kind p) rustCnt (schedule p) + 370) ≤ Tt)
    (hsize : Tt ≤ 2 ^ 64) {x : Stmt} {w : Wit} (hw : Sat x w) (c Q₁ Q₃ : ℕ)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ Q₁) (hQ₃ : ∀ j, q₃ j ≤ Q₃)
    (hX : Q₁ + Q₃ + c * (Tt + 2 ^ 15) ≤ 2 ^ 242) :
    EventClose
      (keySwitchRealGameChk fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO Src
        hwords Cm M₀ Sat x w c pre post)
      (keySwitchSimGameChk fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
          hwords x
        c pre post)
      (((c * (Q₁ + Q₃ + c * (Tt + 2 ^ 15)) * (2 ^ 18 + 8 * Tt) : ℕ) : ℝ≥0∞) / 2 ^ 256) := by
  have e : R₀.nh + Geometry.keySwitch.pins + nRounds (kind p) rustCnt (schedule p) + 35 + 130 +
      203 = R₀.nh + nRounds (kind p) rustCnt (schedule p) + 370 := by
    have h2 : Geometry.keySwitch.pins = 2 := rfl
    omega
  exact key_rom_successOnly_chk_finite_security R₀ fq2 128 13 13 128 128 keySwitch_queries₀_le
    keySwitch_queries₁_le Why _ _ paths₁ paths₂ ser serO Src T 128 keySwitchBits stmt head hdr hdrO₁
    hdrO₂ frame keySwitch_leafRoom (by norm_num) ⟨0, by decide⟩ rfl
    (keySwitch_squeezes 0).2.2.2 (columnGuess_small (by decide)) Cm M₀ Sat TF hall₀ (by decide) hser
    hserO keySwitch_openSized hT
    (fun i => (keySwitchBits_le i).trans_lt (by norm_num)) hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe
    (by rw [e]; exact hTt) hsize (H := 13) (M := 2 ^ 15) (A := 2 ^ 18) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hw c Q₁ Q₃ hpre hpost hQ₁ hQ₃
    ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hX)).trans (by norm_num))

/-- **Zero knowledge of the designed prover in the random-oracle model at the key switch, for a
step list with given sizes.** For every profile `p` and compiled relation with at most
`3712` committed words (`hwords`), every pair `x`, `w` that satisfies `Sat`, and sites `T` of
the step list with `cbits.length` searches of the compact proof and `nc` searches of the
circuit transcript: `keySwitchRealGame` and `keySwitchSimGame` give every event probabilities that
differ by at most `c * X * (2 ^ 18 + 8 * Tt) / 2 ^ 256`, with
`X = Q₁ + Q₃ + c * (Tt + 2 ^ 15)`. `Tt` is any bound on the blocks of one attempt (`hTt`):
`R₀.nh` header samples and the samples of the step list of `p`, `370` squeezes of the
binding points and the opening, the digests and the roots of the streams, and the blocks of
the searches.

This is statement 3 of three, `key_rom_successOnly_finite_security` at this opening, with the sizes
of the opening proved (`keySwitch_openSized`) and the conditions of the first tree without salts
proved (`keySwitch_leafRoom`, `keySwitch_squeezes`, `columnGuess_small`). **The profile is a
parameter, and what the theorem needs of it are hypotheses**: `TF`, the facts on the steps of the
clear prover with tables, proved here for no circuit; `hT`, the sizes of the sites of the step list,
which are not a site-by-site reading of the Rust. The others: `hall₀`; the lengths `hser`, `hserO`,
`hstmt`, `hhead`, `hhdr`, `hhdrO₁`, `hhdrO₂`, `hframe`; `hsize`; `hX`; the budgets.

**This theorem says nothing on completeness.** The condition
`GoodProb.CheckRoom` under which the check is shown to pass at the other sizes fails at this
opening (`keySwitch_not_checkRoom`), and what `KeyOpeningSwitchRom.lean` proves has the
positions as a hypothesis. Completeness of the retry policy at the key switch is in
`KeyOpeningSwitchDegree.lean`, with no hypothesis on the positions and a weak constant: one
attempt fails with probability at most `2601 / 10 ^ 4`. Hiding given the check is in
`KeyOpeningHiding.lean`.

Where each number is read from.

* The geometry `Geometry.keySwitch` uses the measured 53 blocks and 54 and 32 positions.
  The DKT26 search widths come from `policyBits_keySwitch`. The trace comparison checks
  both trees of 8192 positions against common `a71b2fe4`.
* The placement `keySwitchS` has the same 3072-word reserve as Rust. Only the model runs
  the full zero-coin rule and the public check (`notes/fixed-placement.md`).
* The sites of the opening, the step list of a profile and the decoder: readings at
  `aebabca8`, with the geometry and the profile as parameters.
* The hash suite: `8fd5d966`. The leaves of the first tree, without salts: `18b3a519`.
* The caps `128` of the loops of the positions and of the searches, the wide challenges of
  `128` blocks and the pivots: the model. One group of this opening squeezes more than `64`
  blocks, so the width `64` of the other sizes does not fit.

The scope and what is not shown are those of `key_rom_successOnly_finite_security`: a
success-only view of one published proof, a statement fixed before the oracles are drawn,
classical random oracles, and no completeness. -/
theorem keySwitch_rom_successOnly_finite_security
    (hwords : dataWords p P.witnessWords ≤ 3712)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin Geometry.keySwitch.pins → F128))
      (Fin Geometry.keySwitch.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.keySwitch.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 128 13 13 128 128
        keySwitch_queries₀_le keySwitch_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64) {Tt : ℕ}
    (hTt : keyBlocks cbits.length nc 18 128 keySwitchBits
      (R₀.nh + nRounds (kind p) rustCnt (schedule p) + 370) ≤ Tt)
    (hsize : Tt ≤ 2 ^ 64) {x : Stmt} {w : Wit} (hw : Sat x w) (c Q₁ Q₃ : ℕ)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ Q₁) (hQ₃ : ∀ j, q₃ j ≤ Q₃)
    (hX : Q₁ + Q₃ + c * (Tt + 2 ^ 15) ≤ 2 ^ 242) :
    EventClose
      (keySwitchRealGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO Src
        hwords Cm M₀ Sat x w c pre post)
      (keySwitchSimGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO hwords x
        c pre post)
      (((c * (Q₁ + Q₃ + c * (Tt + 2 ^ 15)) * (2 ^ 18 + 8 * Tt) : ℕ) : ℝ≥0∞) / 2 ^ 256) :=
  keySwitch_rom_successOnly_chk_finite_security (chk := PublicCheck.pruned keySwitchS) fq2 Why T
    stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO Src hwords Cm M₀ Sat TF hall₀ hser
    hserO hT hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hTt hsize hw c Q₁ Q₃ hpre hpost hQ₁ hQ₃ hX

variable [chk : PublicCheck keySwitchS] in
/-- `keySwitch_rom_numeric_successOnly_finite_security` for the check of a `PublicCheck`: the same
statement with `Decoder.goodChk` in place of `Decoder.good`.
`keySwitch_rom_numeric_successOnly_finite_security` is the case `PublicCheck.pruned`. -/
theorem keySwitch_rom_numeric_successOnly_chk_finite_security
    (hwords : dataWords p P.witnessWords ≤ 3712)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin Geometry.keySwitch.pins → F128))
      (Fin Geometry.keySwitch.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.keySwitch.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 128 13 13 128 128
        keySwitch_queries₀_le keySwitch_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 300) (hnc : nc ≤ 34)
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
      (keySwitchRealGameChk fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO Src
        hwords Cm M₀ Sat x w c pre post)
      (keySwitchSimGameChk fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
          hwords x
        c pre post)
      (1 / 2 ^ 152) := by
  have h16 : (2 : ℕ) ^ 16 = 65536 := by norm_num
  have hTt : keyBlocks cbits.length nc 18 128 keySwitchBits
      (R₀.nh + nRounds (kind p) rustCnt (schedule p) + 370) ≤ 33097210 := by
    refine ((keyBlocks_mono 18 128 keySwitchBits hcb hnc le_rfl).trans_eq
      (keySwitch_keyBlocks _)).trans ?_
    omega
  exact (keySwitch_rom_successOnly_chk_finite_security fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀
    paths₁ paths₂ ser serO Src hwords Cm M₀ Sat TF hall₀ hser hserO hT hstmt hhead hhdr hhdrO₁
    hhdrO₂ hframe hTt (by norm_num) hw c (2 ^ 64) (2 ^ 64) hpre hpost hQ₁ hQ₃
    ((Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _).trans (by norm_num))).mono
    (key_numeric_error_bound_le hc (e := 104) (by norm_num) (by norm_num))

/-- **The real game and the simulated game of the designed prover at the key switch are within
`1 / 2 ^ 152`, for at most `2 ^ 10` attempts and an observer that asks each oracle at most
`2 ^ 64` times before the proof and `2 ^ 64` times after it.**
`keySwitch_rom_successOnly_finite_security` with its distance evaluated, for a step list with
at most `300` searches of the compact proof and at most `34` of the circuit transcript (`hcb`,
`hnc`: the counts of the key of the key switch authorization) and
at most `2 ^ 16` samples of the header reading and the step list together (`hn`). Then an
attempt reads at most `33097210` blocks, and
`c * X * (2 ^ 18 + 8 * Tt) ≤ 2 ^ 104`. The number is a bound that is proved, not the distance
of the two games. Completeness of the retry policy at the key switch is in
`KeyOpeningSwitchDegree.lean`, with a weak constant.

The profile is a parameter; `TF` and `hT` are hypotheses. The readings, the scope and what is
not shown are those of `keySwitch_rom_successOnly_finite_security`. -/
theorem keySwitch_rom_numeric_successOnly_finite_security
    (hwords : dataWords p P.witnessWords ≤ 3712)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin Geometry.keySwitch.pins → F128))
      (Fin Geometry.keySwitch.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.keySwitch.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 128 13 13 128 128
        keySwitch_queries₀_le keySwitch_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 300) (hnc : nc ≤ 34)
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
      (keySwitchRealGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO Src
        hwords Cm M₀ Sat x w c pre post)
      (keySwitchSimGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO hwords x
        c pre post)
      (1 / 2 ^ 152) :=
  keySwitch_rom_numeric_successOnly_chk_finite_security (chk := PublicCheck.pruned keySwitchS) fq2
    Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO Src hwords Cm M₀ Sat TF hall₀
    hser hserO hT hcb hnc hn hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hc hpre hpost hQ₁ hQ₃

/-- **The key switch authorization: the real game and the simulated game of the designed
prover are within `1 / 2 ^ 152`**, for at most `2 ^ 10` attempts and `2 ^ 64` queries to each
oracle before and after the proof.
`keySwitch_rom_numeric_successOnly_finite_security` at the sizes of this
key: `3692` data words (`hdata`) and `352` searches, `300` of the compact proof (`hcb`), 18
of the opening and `34` of the circuit transcript (`hT`).

The three numbers are measurements of one honest proof of the Rust at `8fd5d966`
(`notes/rust-drift.md`, section 2). **They fix a data length and counts of searches, not a
profile**: `p` is a parameter, `TF` (the facts on the steps of the clear prover) and `hT` (the
sizes of the sites of the step list) are hypotheses, and no theorem says that the relation of
this key has a profile and sites that satisfy them. The opening is that of the key switch;
the readings behind its numbers, the scope and what is not shown are at
`keySwitch_rom_successOnly_finite_security`.

**This theorem says nothing on completeness**
(`keySwitch_rom_successOnly_finite_security`); completeness of the retry policy at the key
switch is in `KeyOpeningSwitchDegree.lean`, with a weak constant. -/
theorem keySwitchKey_rom_numeric_successOnly_finite_security
    (hdata : dataWords p P.witnessWords = 3692)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin Geometry.keySwitch.pins → F128))
      (Fin Geometry.keySwitch.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.keySwitch.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 128 13 13 128 128
        keySwitch_queries₀_le keySwitch_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {cbits : List ℕ} (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits 34)
    (hcb : cbits.length = 300)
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
      (keySwitchRealGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO Src
        (hdata.trans_le (by norm_num)) Cm M₀ Sat x w c pre post)
      (keySwitchSimGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
        (hdata.trans_le (by norm_num)) x c pre post)
      (1 / 2 ^ 152) :=
  keySwitch_rom_numeric_successOnly_finite_security fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀
    paths₁ paths₂ ser serO Src (hdata.trans_le (by norm_num)) Cm M₀ Sat TF hall₀ hser hserO hT
    (hcb.trans_le (by norm_num)) (by norm_num) hn hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hc hpre
    hpost hQ₁ hQ₃

end KeySwitch

end Sizes

end Recovery

end PQZcash.Hinoki.ZK
