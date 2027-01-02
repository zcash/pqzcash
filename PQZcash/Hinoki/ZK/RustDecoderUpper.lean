module

public import PQZcash.Hinoki.ZK.RecoveryStops
public import PQZcash.Hinoki.ZK.RecoverySites

@[expose] public section

/-!
# The round challenge of the Pallas gate, as the Rust reads it

The decoder `RustDecoder.rustDecoder` of the pinned statements reads every Pallas challenge
from a sample of 64 bytes. The Rust reads the round challenge of the Pallas gate from 16 bytes
when the degree of the round is at most `256`
(`proof/reductions/pallas_gate_sumcheck/mod.rs:27-36`, `:442-446`, at `2b8f971e4`):
`grind_upper_limb` (`proof/reductions/masked_pallas.rs:243-258`) takes the nonce, samples 16
bytes, and calls `Fp::from_upper_limbs` on their two little-endian words. That function keeps
the low 126 bits and writes them to the two upper limbs of the Montgomery form, so the
challenge is the integer of these 126 bits times `2⁻¹²⁸`. The executable specification has the
same value (`Spec.Prover.PallasSumcheck.upperLimbChallenge`).

The Rust cites Dao, Biswas, Eagen, Milson, Papini and Thaler, ePrint 2026/762, Section 5, for
this set of challenges, at `grind_upper_limb` (`proof/reductions/masked_pallas.rs:236-237`) and
at `Fp::from_upper_limbs` (`crates/pasta_curves/src/fields/fp.rs:488-493` of the same
repository, which says that the set is an injective uniform subset of size `2 ^ 126`). Nothing
of that paper is used here beyond what the two comments state, and no statement of it is
formalized.

This file has that reading as a second decoder. The round challenge of the gate has its own
coin code, `CoinCode.pallasGate`, which `rustDecoder` reads as every other Pallas challenge
(`rustCnt_pallasGate`, `rustDec_pallasGate`, `rustDecoder_laws_pallasGate`).
`notes/gate-round-challenge.md` says which statements have the reading of the Rust.

The declarations of the namespace `BlockField` and the table `Recovery.labelSitesUpper` are
in this file, not in `BlockField.lean` and `RecoverySites.lean`, so that those two files and
what they pin stay as they are.

* `BlockField.pallasUpperOfBlock`: the challenge of a block, from its first 16 bytes.
* `BlockField.upperLimbLaw`: the law of the challenge of a uniform block
  (`map_pallasUpperOfBlock`). It is uniform on `2 ^ 126` elements of the field and not on the
  field: `upperLimb_injective`, `upperLimbLaw_apply_le`.
* `BlockField.upperLimbLaw_root_le`: a nonzero polynomial of degree `d` vanishes at the
  challenge with probability at most `d / 2 ^ 126`.
* `RustDecoder.upperCnt`, `upperDec`, `upperDecoder`: the decoder. It is `rustDecoder` except
  at the code `pallasGate`, which has one sample for each challenge.
* `upperDecoder_laws_coin`, `upperDecoder_laws_header`, `upperDecoder_frame`: the laws of the
  other coins, of the header coins and the frame of the opening are those of `rustDecoder`.
  `upperDecoder_laws_pallasGate_one`: the law of the round challenge is `upperLimbLaw`.
* `upperCode_reads`, `upperCode_squeezePos`: the hypotheses `hK` and `hsq` of the endpoints of
  Recovery, for this decoder.
* `nRounds_upperCnt_schedule`, `upperDecoder_np_add`: for every profile the step list has one
  sample fewer for each round of the gate.
* `upperDecoder_stepStop_prob_le`: the probability that the step list stops is at most the
  union bound of `stepStopProb_le` at the laws of `rustDecoder`. A round of the gate has no
  stop rule. `RecoveryRomUpper.lean` has the closed form `stepStopBound p`, as
  `rustDecoder_stepStop_prob_le` has it (`upperDecoder_stepStop_card_prob_le`).
* `Recovery.labelSitesUpper`, `labelSitesUpper_samples`: the sites of a round of the gate in
  this reading, the search and one sample of 16 bytes.

## What is not claimed

* `upperDecoder` reads the short challenge at every profile. The Rust reads it for a degree of
  at most `256` and a sample of 64 bytes above; `upperLimbMaxDegree` is that bound, and
  `RecoveryRomUpper.lean` checks it for the profiles of the keys.
* No statement here is about soundness of the Rust. `upperLimbLaw_root_le` is the bound for one
  polynomial that does not depend on the challenge.
* That `pallasUpperOfBlock` is `Fp::from_upper_limbs` on the sampled bytes is by reading
  `pasta_curves` (`fields/fp.rs`, `Self([0, 0, lo, hi & ((1 << 62) - 1)])`), not a theorem.
* `labelSitesUpper` and `StepSites.ofProfileUpper` are the table and the sites of a profile by
  it. No layout of chains is built from them here.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle
open scoped ENNReal

/-! ## The challenge of 16 bytes -/

namespace BlockField

open PQZcash.Fields Sampling

section Upper

variable {Fp : Type} [Field Fp]

/-- The largest degree of a round of the Pallas gate whose challenge the Rust reads from 16
bytes: `1 << (UPPER_LIMB_BITS + WORK_BITS - 128)` with `UPPER_LIMB_BITS = 126` and
`WORK_BITS = 10` (`proof/reductions/pallas_gate_sumcheck/mod.rs:27-36`,
`proof/reductions/sumcheck.rs:18`). The comment of the Rust gives the reason: a round of degree
`d` errs on at most `d / 2 ^ 126` of the challenges and an attempt costs `2 ^ WORK_BITS`
hashes, so the round stays within `2 ^ -128` only while `d ≤ 2 ^ (WORK_BITS - 2)`. That
argument is the Rust's and is not a statement here; `upperLimbLaw_root_le` is its first
step. -/
def upperLimbMaxDegree : ℕ := 2 ^ (126 + 10 - 128)

/-- The bound is `256`. -/
theorem upperLimbMaxDegree_eq : upperLimbMaxDegree = 256 := by
  norm_num [upperLimbMaxDegree]

/-- **The round challenge of the Pallas gate of a sample of 16 bytes**, which the model holds
as the first 16 bytes of the block `b`: the low 126 bits of their little-endian integer, times
`2⁻¹²⁸`. For the Pallas base field it is `Fp::from_upper_limbs(lo, hi)` on the two words of
the sample (`proof/reductions/masked_pallas.rs:254-257`), which sets the two upper limbs of the
Montgomery form to `lo` and the low 62 bits of `hi`. Bytes `16` to `31` of the block are not
read. -/
def pallasUpperOfBlock (b : Block) : Fp :=
  ((leNat (firstBytes 16 (by decide) b) % 2 ^ 126 : ℕ) : Fp) * ((2 : Fp)⁻¹) ^ 128

variable (Fp) in
/-- The law of the round challenge of a sample of 16 bytes: a uniform integer below `2 ^ 126`,
times `2⁻¹²⁸`. -/
noncomputable def upperLimbLaw : PMF Fp :=
  (uniform (Fin (2 ^ 126))).map fun s : Fin (2 ^ 126) => ((s : ℕ) : Fp) * ((2 : Fp)⁻¹) ^ 128

/-- **The round challenge of a uniform block has the law `upperLimbLaw`.** -/
theorem map_pallasUpperOfBlock :
    (uniform Block).map (pallasUpperOfBlock (Fp := Fp)) = upperLimbLaw Fp := by
  have hfun : pallasUpperOfBlock (Fp := Fp) =
      (fun s : Fin (2 ^ 126) => ((s : ℕ) : Fp) * ((2 : Fp)⁻¹) ^ 128) ∘
        reduce (2 ^ 128) (2 ^ 126) ∘
        finCongr (by norm_num : 256 ^ 16 = 2 ^ 128) ∘ leFin 16 (by decide) :=
    funext fun _ => rfl
  have hred := reduceLaw_two_pow_eq_uniform (w := 126) (n := 128) (by omega)
  rw [reduceLaw] at hred
  rw [upperLimbLaw, hfun, ← PMF.map_comp, ← PMF.map_comp, ← PMF.map_comp, map_leFin,
    map_uniform_equiv, hred]

/-- **Two integers below `2 ^ 126` give two challenges**, in a field of characteristic at
least `2 ^ 126`. So the challenge takes `2 ^ 126` values. -/
theorem upperLimb_injective (q : ℕ) [CharP Fp q] (hq : 2 ^ 126 ≤ q) :
    Function.Injective fun s : Fin (2 ^ 126) => ((s : ℕ) : Fp) * ((2 : Fp)⁻¹) ^ 128 := by
  have h2 : (2 : Fp) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : Fp) = 0 := by rw [Nat.cast_ofNat]; exact h
    have hd := Nat.le_of_dvd (by norm_num) ((CharP.cast_eq_zero_iff Fp q 2).mp h')
    exact absurd (hq.trans hd) (by norm_num)
  have hc : ((2 : Fp)⁻¹) ^ 128 ≠ 0 := pow_ne_zero _ (inv_ne_zero h2)
  intro s t h
  have h' : ((s : ℕ) : Fp) = ((t : ℕ) : Fp) := mul_right_cancel₀ hc h
  have hm := (CharP.natCast_eq_natCast Fp q).mp h'
  rw [Nat.ModEq, Nat.mod_eq_of_lt (lt_of_lt_of_le s.isLt hq),
    Nat.mod_eq_of_lt (lt_of_lt_of_le t.isLt hq)] at hm
  exact Fin.ext hm

/-- **The round challenge is a given element with probability at most `1 / 2 ^ 126`**, in a
field of characteristic at least `2 ^ 126`. -/
theorem upperLimbLaw_apply_le (q : ℕ) [CharP Fp q] (hq : 2 ^ 126 ≤ q) (a : Fp) :
    upperLimbLaw Fp a ≤ 1 / 2 ^ 126 := by
  have hle : ((fun s : Fin (2 ^ 126) => ((s : ℕ) : Fp) * ((2 : Fp)⁻¹) ^ 128) ⁻¹' {a}).ncard ≤
      1 := by
    refine (Set.ncard_le_one (Set.toFinite _)).mpr fun s hs t ht => ?_
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hs ht
    exact upperLimb_injective q hq (hs.trans ht.symm)
  rw [upperLimbLaw, map_uniform_apply, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  refine ENNReal.div_le_div_right ?_ _
  exact_mod_cast hle

/-- **The round challenge is in a set of `n` elements with probability at most
`n / 2 ^ 126`**, in a field of characteristic at least `2 ^ 126`. -/
theorem upperLimbLaw_finset_le (q : ℕ) [CharP Fp q] (hq : 2 ^ 126 ≤ q) (A : Finset Fp) :
    (upperLimbLaw Fp).toOuterMeasure (A : Set Fp) ≤ (A.card : ℝ≥0∞) / 2 ^ 126 := by
  rw [PMF.toOuterMeasure_apply_finset]
  refine (Finset.sum_le_card_nsmul A _ _ fun a _ => upperLimbLaw_apply_le q hq a).trans_eq ?_
  rw [nsmul_eq_mul, mul_one_div]

/-- **A nonzero polynomial vanishes at the round challenge with probability at most its degree
over `2 ^ 126`**, in a field of characteristic at least `2 ^ 126`. For a sample of 64 bytes
the denominator is the number of elements of the field, up to the error of the reduction. The
polynomial is fixed before the challenge is drawn: this is the count of the bad challenges of
one round, not a bound on the soundness of the hashed protocol. -/
theorem upperLimbLaw_root_le (q : ℕ) [CharP Fp q] (hq : 2 ^ 126 ≤ q) {f : Polynomial Fp}
    (hf : f ≠ 0) :
    (upperLimbLaw Fp).toOuterMeasure {a | f.eval a = 0} ≤ (f.natDegree : ℝ≥0∞) / 2 ^ 126 := by
  classical
  have hset : {a | f.eval a = 0} = (f.roots.toFinset : Set Fp) := by
    ext a
    change f.eval a = 0 ↔ a ∈ f.roots.toFinset
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hf, Polynomial.IsRoot.def]
  rw [hset]
  refine (upperLimbLaw_finset_le q hq _).trans (ENNReal.div_le_div_right ?_ _)
  exact_mod_cast (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' f)

end Upper

end BlockField

/-! ## The labels and the codes of the gate rounds -/

namespace Recovery

/-- The code is that of the round challenges of the Pallas gate. -/
def CoinCode.isGate : CoinCode → Bool
  | .pallasGate _ => true
  | _ => false

/-- The step is a round of the Pallas gate sumcheck. -/
def Label.isGateRound : Label → Bool
  | .pallasRound _ => true
  | _ => false

/-- The steps of the gate groups have no round of the gate sumcheck. -/
theorem countP_isGateRound_terminalSteps (g : ℕ) (ds : List ℕ) :
    (terminalSteps g ds).countP Label.isGateRound = 0 := by
  induction ds generalizing g with
  | nil => rfl
  | cons d ds ih =>
    rw [terminalSteps, List.countP_append, ih, Nat.add_zero, List.countP_eq_zero]
    intro l hl
    simp only [groupSteps, List.mem_cons, List.mem_flatMap, List.mem_range,
      List.not_mem_nil, or_false] at hl
    rcases hl with rfl | ⟨j, -, rfl | rfl⟩ <;> simp [Label.isGateRound]

/-- **The step list of a profile has `gateRounds` rounds of the Pallas gate sumcheck.** -/
theorem countP_isGateRound_schedule (p : Profile) :
    (schedule p).countP Label.isGateRound = p.gateRounds := by
  have hmap : ∀ (f : ℕ → Label) (n : ℕ), (∀ i, (f i).isGateRound = false) →
      ((List.range n).map f).countP Label.isGateRound = 0 := by
    intro f n hf
    rw [List.countP_eq_zero]
    intro l hl
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hl
    rw [hf i]
    exact Bool.false_ne_true
  have hgate : ((List.range p.gateRounds).map Label.pallasRound).countP Label.isGateRound =
      p.gateRounds := by
    rw [List.countP_eq_length.mpr, List.length_map, List.length_range]
    intro l hl
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hl
    rfl
  have hlayers : ((List.range (p.rowsLog + 1)).flatMap (layerSteps p)).countP
      Label.isGateRound = 0 := by
    rw [List.countP_eq_zero]
    intro l hl
    obtain ⟨e, -, he⟩ := List.mem_flatMap.mp hl
    simp only [layerSteps, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at he
    rcases he with ⟨t, -, rfl⟩ | rfl | rfl
    · simp [Label.isGateRound]
    · cases p.pointTrees <;> simp [Label.isGateRound]
    · simp [Label.isGateRound]
  have hclose : (treeClose p).countP Label.isGateRound = 0 := by
    unfold treeClose
    split_ifs <;> rfl
  have hbatch : (if p.batched then
      [Label.batchMix] ++ (List.range p.batchRounds).map Label.batchRound ++
        [Label.batchTerminal] else []).countP Label.isGateRound = 0 := by
    split_ifs
    · rw [List.countP_append, List.countP_append, hmap Label.batchRound _ fun _ => rfl]
      rfl
    · rfl
  have hbatchLog : (if 0 < p.gateLog then [Label.gateBatch] else []).countP
      Label.isGateRound = 0 := by
    split_ifs <;> rfl
  simp only [schedule, pallasSteps, bridgeSteps, reductionSteps, ringSwitchSteps,
    List.countP_cons, List.countP_append, List.countP_nil, hgate, hlayers, hclose, hbatch,
    hbatchLog,
    countP_isGateRound_terminalSteps, hmap Label.fp64Round _ fun _ => rfl,
    hmap Label.gateRound _ fun _ => rfl, hmap Label.openingRound _ fun _ => rfl,
    Label.isGateRound, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.zero_add]

end Recovery

/-! ## The decoder -/

namespace RustDecoder

open PQZcash.Fields LinearMap Module Fold Peel Level Schedule LayoutS Disclosures Interactive
  CompactS Checks Recovery BlockField Sampling NovelCoins GoodProb PositionsLoop

section Codes

variable {Fp Fq2 : Type} [Field Fp] [DecidableEq Fp] [Field Fq2] [DecidableEq Fq2]

/-- The number of samples of a coin of each code, with the round challenge of the Pallas gate
read from one sample of 16 bytes: `rustCnt` except at the code `pallasGate`. -/
def upperCnt : CoinCode → ℕ
  | .none => 0
  | .pallas n => 2 * n
  | .pallasGate n => n
  | .fq2 n => n
  | .f128 n => n
  | .bytes _ => 1
  | .primes => 3

/-- A coin of each code, from one block for each sample, with the round challenge of the
Pallas gate read from one sample of 16 bytes: `rustDec` except at the code `pallasGate`, where
challenge `i` is `pallasUpperOfBlock` of block `i`. -/
def upperDec (fq2 : Block → Fq2) :
    (c : CoinCode) → (Fin (upperCnt c) → Block) → (sorts Fp Fq2).Coin c
  | .none, cs => rustDec fq2 .none cs
  | .pallas n, cs => rustDec fq2 (.pallas n) cs
  | .pallasGate _, cs => fun i => pallasUpperOfBlock (cs i)
  | .fq2 n, cs => rustDec fq2 (.fq2 n) cs
  | .f128 n, cs => rustDec fq2 (.f128 n) cs
  | .bytes n, cs => rustDec fq2 (.bytes n) cs
  | .primes, cs => rustDec fq2 .primes cs

/-- `rustCnt` gives a round challenge of the gate the samples of every other Pallas
challenge: the numbers of samples of the pinned model at the two codes are the same. -/
theorem rustCnt_pallasGate (n : ℕ) : rustCnt (.pallasGate n) = rustCnt (.pallas n) := rfl

/-- `rustDec` reads a round challenge of the gate as every other Pallas challenge: the coins
of the pinned model at the two codes are the same function of the blocks. -/
theorem rustDec_pallasGate (fq2 : Block → Fq2) (n : ℕ)
    (cs : Fin (rustCnt (.pallasGate n)) → Block) :
    rustDec (Fp := Fp) fq2 (.pallasGate n) cs = rustDec (Fp := Fp) fq2 (.pallas n) cs := rfl

/-- A step that is not a round of the gate has the samples of `rustCnt`, and a round of the
gate has one fewer. -/
theorem rounds_upperCnt (p : Profile) (l : Label) :
    (kind p l).rounds upperCnt + l.isGateRound.toNat = (kind p l).rounds rustCnt := by
  cases l
  case productOperands g j =>
    simp only [kind]
    split_ifs <;> rfl
  all_goals rfl

/-- A list of steps has one sample fewer for each round of the gate. -/
theorem nRounds_upperCnt_add (p : Profile) (ls : List Label) :
    nRounds (kind p) upperCnt ls + ls.countP Label.isGateRound =
      nRounds (kind p) rustCnt ls := by
  induction ls with
  | nil => rfl
  | cons l r ih =>
    have h := rounds_upperCnt p l
    have e₁ : nRounds (kind p) upperCnt (l :: r) =
        (kind p l).rounds upperCnt + nRounds (kind p) upperCnt r := by
      rw [nRounds, nRounds, List.map_cons, List.sum_cons]
    have e₂ : nRounds (kind p) rustCnt (l :: r) =
        (kind p l).rounds rustCnt + nRounds (kind p) rustCnt r := by
      rw [nRounds, nRounds, List.map_cons, List.sum_cons]
    rw [e₁, e₂]
    cases hl : l.isGateRound
    · rw [List.countP_cons_of_neg (by rw [hl]; decide)]
      rw [hl] at h
      have h' : (kind p l).rounds upperCnt = (kind p l).rounds rustCnt := h
      omega
    · rw [List.countP_cons_of_pos hl]
      rw [hl] at h
      have h' : (kind p l).rounds upperCnt + 1 = (kind p l).rounds rustCnt := h
      omega

/-- **The step list of a profile has one sample fewer for each round of the Pallas gate**, with
the round challenge read from 16 bytes. -/
theorem nRounds_upperCnt_schedule (p : Profile) :
    nRounds (kind p) upperCnt (schedule p) + p.gateRounds =
      nRounds (kind p) rustCnt (schedule p) := by
  rw [← countP_isGateRound_schedule p]
  exact nRounds_upperCnt_add p (schedule p)

end Codes

section Decoder

variable {Fp Fq2 : Type} [Field Fp] [DecidableEq Fp] [Field Fq2] [DecidableEq Fq2]
  {Stmt HC Hd : Type} {header : Stmt → HC → Hd} {G : Geometry}
  (R : HeaderReading Stmt HC Hd header G) (fq2 : Block → Fq2) (β : ℕ → F128) (k : ℕ)
  [NeZero k] (h₁ h₂ K₀ K₁ : ℕ) (hq₀ : G.queries₀ ≤ 2 ^ h₁) (hq₁ : G.queries₁ ≤ 2 ^ h₂)

/-- **The decoder of the coins with the round challenge of the Pallas gate read from 16
bytes.** It is `rustDecoder` with the numbers of samples `upperCnt` and the coins `upperDec`:
the round challenge of the gate is `pallasUpperOfBlock` of block `0` of one wide challenge.
Every other field is that of `rustDecoder`. -/
def upperDecoder (p : Profile) : Decoder p Fp Fq2 Stmt HC Hd header G (Fin k → Block) where
  nh := R.nh
  decH f := R.decH fun i => blk (f i) 0
  recH := R.recH
  recH_header := R.recH_header
  cnt := upperCnt
  dec c cs := upperDec fq2 c fun i => blk (cs i) 0
  dflt l := zeroVCoin (kind p l)
  pinDir hd i b := R.z hd i ^ 2 ^ (b : ℕ)
  pinMid hd i := shiftPoint β 0 G.lanes₁ G.finalWords (R.z hd i ^ 2 ^ G.lanes₀)
  rd hd c := novelCoins β (rustRaw β h₁ h₂ K₀ K₁ hq₀ hq₁ (R.z hd) c)

variable (p : Profile)

local notation "ℰ" => rustDecoder (Fp := Fp) R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ p

local notation "𝒰" => upperDecoder (Fp := Fp) R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ p

/-- The frame of the opening is that of `rustDecoder`. -/
theorem upperDecoder_frame : (𝒰).frame = (ℰ).frame := rfl

/-- The law of the header coins is that of `rustDecoder`. -/
theorem upperDecoder_laws_header : (𝒰).laws.header = (ℰ).laws.header := rfl

/-- **The law of a coin that is not a round challenge of the gate is that of `rustDecoder`.** -/
theorem upperDecoder_laws_coin {c : CoinCode} (hc : c.isGate = false) :
    (𝒰).laws.coin c = (ℰ).laws.coin c := by
  cases c with
  | pallasGate n => cases hc
  | _ => rfl

/-- `rustDecoder` reads a round challenge of the gate as every other Pallas challenge. -/
theorem rustDecoder_laws_pallasGate (n : ℕ) :
    (ℰ).laws.coin (.pallasGate n) = (ℰ).laws.coin (.pallas n) := rfl

/-- **The round challenge of the gate of `upperDecoder` has the law `upperLimbLaw`**: a uniform
integer below `2 ^ 126`, times `2⁻¹²⁸`. -/
theorem upperDecoder_laws_pallasGate_one :
    ((𝒰).laws.coin (.pallasGate 1)).map (fun s => s 0) = upperLimbLaw Fp := by
  change ((uniform (Fin 1 → Fin k → Block)).map (fun cs (i : Fin 1) =>
    pallasUpperOfBlock (Fp := Fp) (blk (cs i) 0))).map (fun s => s 0) = _
  rw [PMF.map_comp,
    show ((fun s : Fin 1 → Fp => s 0) ∘ fun (cs : Fin 1 → Fin k → Block) (i : Fin 1) =>
        pallasUpperOfBlock (Fp := Fp) (blk (cs i) 0)) =
      pallasUpperOfBlock (Fp := Fp) ∘ (fun c : Fin k → Block => blk c 0) ∘ fun cs => cs 0
      from rfl,
    ← PMF.map_comp, ← PMF.map_comp, map_uniform_fin_one, map_uniform_blk,
    map_pallasUpperOfBlock]

/-- **`upperDecoder` is `codedDecoder` at `upperCnt` and `upperDec`**, by definition. A
statement proved for `codedDecoder` at any codes is therefore a statement about
`upperDecoder`. -/
theorem upperDecoder_eq_coded :
    𝒰 = codedDecoder R β k h₁ h₂ K₀ K₁ hq₀ hq₁ upperCnt (upperDec fq2) p :=
  rfl

/-- The step list has one sample fewer for each round of the gate than with `rustDecoder`. -/
theorem upperDecoder_np_add : (𝒰).np + p.gateRounds = (ℰ).np :=
  nRounds_upperCnt_schedule p

/-- **The opened positions of the frame are positions of the code `rustCode`**: the hypothesis
`hK` of the endpoint, for `upperDecoder`. -/
theorem upperCode_reads :
    (rustCode (Hd := Hd) β k h₁ h₂ K₀ K₁ hq₀ hq₁).Reads (𝒰).frame :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- **The positions of the first opening do not change when the blocks that the rounds of the
first two stages do not squeeze are changed**: the hypothesis `hsq` of the endpoint, for
`upperDecoder` and the widths `stage₁` and `stage₂`. The proof is that of
`rustCode_squeezePos`: the number of samples of the step list does not enter. -/
theorem upperCode_squeezePos (hK₀ : K₀ ≤ k) :
    SqueezePos 𝒰 (rustCode (Hd := Hd) β k h₁ h₂ K₀ K₁ hq₀ hq₁)
      (stage₁ G K₀ K₁ (R.nh + (𝒰).np)) (stage₂ G K₀) := by
  intro x sh sh' bs hsh hsh' hbs
  set n := R.nh + (𝒰).np with hn
  have hlt : G.lanes₀ + 2 < G.groups := by
    change G.lanes₀ + 2 < G.lanes₀ + G.lanes₁ + 5
    omega
  have hw : (stage₁ G K₀ K₁ n ++ stage₂ G K₀).getD (n + (G.lanes₀ + 2)) 0 = K₀ := by
    rw [List.getD_append_right _ _ _ _ (by rw [length_stage₁]; omega), length_stage₁]
    have : n + (G.lanes₀ + 2) - (n + (G.lanes₀ + 1)) = 1 := by omega
    rw [this]
    rfl
  have hS : loopPos h₁ G.queries₀ K₀ hq₀
      (grpAt (groupsOf G n (Rounds.regroup (stage₁ G K₀ K₁ n ++ stage₂ G K₀) sh bs))
        (G.lanes₀ + 2)) =
      loopPos h₁ G.queries₀ K₀ hq₀
        (grpAt (groupsOf G n (Rounds.regroup (stage₁ G K₀ K₁ n ++ stage₂ G K₀) sh' bs))
          (G.lanes₀ + 2)) := by
    refine loopPos_congr h₁ G.queries₀ K₀ hq₀ fun i hi => ?_
    rw [grpAt_of_lt _ hlt, grpAt_of_lt _ hlt]
    unfold blk groupsOf
    exact Rounds.regroup_getD_apply _ sh sh' bs (hsh.trans hsh'.symm) _ default _
      (by rw [hw, val_ofNat_of_lt k (lt_of_lt_of_le hi hK₀)]; exact hi)
  change Finset.univ.image (fun a => Fin.castAdd (2 ^ h₂) (posIdx _ a)) =
    Finset.univ.image (fun a => Fin.castAdd (2 ^ h₂) (posIdx _ a))
  exact congrArg (fun s => Finset.univ.image fun a => Fin.castAdd (2 ^ h₂) (posIdx s a)) hS

end Decoder

/-! ## The stops of the step list -/

section Stops

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt HC Hd Why : Type} {header : Stmt → HC → Hd} {G : Geometry}
  {S : Placement G} (R : HeaderReading Stmt HC Hd header G) (fq2 : Block → Fq2) (β : ℕ → F128)
  (k : ℕ) [NeZero k] (h₁ h₂ K₀ K₁ : ℕ) (hq₀ : G.queries₀ ≤ 2 ^ h₁)
  (hq₁ : G.queries₁ ≤ 2 ^ h₂) {p : Profile}
  {P : Compiled p Fp Fq2 Stmt Hd (Fin G.pins → F128)}
  (D : LayoutS.DataLayout S (DataIdx p P.witnessWords)) (piv : Fin G.pins → S.PadIdx)

local notation "ℰ" => rustDecoder (Fp := Fp) R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ p

local notation "𝒰" => upperDecoder (Fp := Fp) R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ p

omit [Fintype Fp] [Fintype Fq2] in
/-- A Pallas challenge of a sacrifice is zero with the probability of `rustDecoder`. -/
theorem upperDecoder_pallasZero : pallasZero (𝒰).laws.coin = pallasZero (ℰ).laws.coin := rfl

omit [Fintype Fp] [Fintype Fq2] in
/-- The largest probability of one value of a challenge of `F128` is that of `rustDecoder`. -/
theorem upperDecoder_f128Zero : f128Zero (𝒰).laws.coin = f128Zero (ℰ).laws.coin := rfl

/-- **With the round challenge of the gate read from 16 bytes, the step list of one simulated
attempt stops with probability at most the union bound of `stepStopProb_le` at the laws of
`rustDecoder`**: the number of Pallas sacrifices times the probability that a Pallas challenge
of 64 bytes is zero, plus the number of values of a challenge of `F128` on which a step stops
(`f128StopCount`: one for each sacrifice, and with the layers checked at one point one for
each node of the point) times the largest probability of one value of that challenge
(`f128Zero`). For every profile. A round of the gate has no stop rule, so the law of its
challenge does not enter. `upperDecoder_stepStop_card_prob_le` (`RecoveryRomUpper.lean`) has
the closed form `stepStopBound p`. This is completeness of the retry policy of the designed
prover. -/
theorem upperDecoder_stepStop_prob_le (x : Stmt) :
    stepStopProb (replay (Why := Why) P header) (𝒰).laws D (𝒰).frame piv
        (uniform (Fin G.groups → Fin k → Block)) ((𝒰).good (Why := Why) D) x ≤
      pallasStopCount p * pallasZero (ℰ).laws.coin + f128StopCount p * f128Zero (ℰ).laws.coin := by
  refine (stepStopProb_le (Why := Why) P (𝒰).laws D (𝒰).frame piv _ _ x).trans_eq ?_
  rw [upperDecoder_pallasZero, upperDecoder_f128Zero]

end Stops

end RustDecoder

/-! ## The sites of a round of the gate -/

namespace Recovery

open Schedule RustDecoder

/-- The searches and the samples of a step with the round challenge of the Pallas gate read
from 16 bytes: `labelSites`, except that a round of the gate is the search of the circuit
transcript and one sample of 16 bytes (`proof/reductions/masked_pallas.rs:243-258`, at
`2b8f971e4`). -/
def labelSitesUpper (p : Profile) : Label → List Site
  | .pallasRound _ => [.circuit, .sample 16]
  | l => labelSites p l

/-- **The table has as many blocks of streams for a step as the step has rounds**, for every
profile and the numbers of samples `upperCnt`. A round of the gate has one. -/
theorem labelSitesUpper_samples (p : Profile) (l : Label) :
    (labelSitesUpper p l).countP Site.isSample = (kind p l).rounds upperCnt := by
  have h := rounds_upperCnt p l
  cases hl : l.isGateRound
  · rw [hl] at h
    have e : labelSitesUpper p l = labelSites p l := by
      cases l with
      | pallasRound t => cases hl
      | _ => rfl
    rw [e, labelSites_samples]
    exact h.symm
  · cases l with
    | pallasRound t => rfl
    | _ => cases hl

/-- The sites of the step list of a profile by the table `labelSitesUpper`:
`StepSites.ofProfile` with the round challenge of the Pallas gate read from 16 bytes. -/
def StepSites.ofProfileUpper (p : Profile) : StepSites where
  circuit := (pallasSteps p ++ bridgeSteps p).flatMap (labelSitesUpper p)
  reduction := (reductionSteps p).flatMap (labelSitesUpper p)
  ringSwitch := (ringSwitchSteps p).flatMap (labelSitesUpper p)

/-- The sites of a list of steps by the table `labelSitesUpper` have as many samples as the
steps have rounds, for the numbers of samples `upperCnt`. -/
theorem flatMap_labelSitesUpper_samples (p : Profile) (ls : List Label) :
    (ls.flatMap (labelSitesUpper p)).countP Site.isSample = nRounds (kind p) upperCnt ls := by
  induction ls with
  | nil => rfl
  | cons l r ih =>
    rw [List.flatMap_cons, List.countP_append, labelSitesUpper_samples, ih, nRounds, nRounds,
      List.map_cons, List.sum_cons]

/-- **The sites `StepSites.ofProfileUpper` of a profile have as many blocks of streams as the
step list has rounds**, for the numbers of samples `upperCnt` of `upperDecoder`. -/
theorem StepSites.ofProfileUpper_samples (p : Profile) :
    (StepSites.ofProfileUpper p).all.countP Site.isSample =
      nRounds (kind p) upperCnt (schedule p) := by
  have e : (StepSites.ofProfileUpper p).all = (schedule p).flatMap (labelSitesUpper p) := by
    simp only [StepSites.all, StepSites.ofProfileUpper, schedule, List.flatMap_cons,
      List.flatMap_append]
    rfl
  rw [e, flatMap_labelSitesUpper_samples]

end Recovery

end PQZcash.Hinoki.ZK
