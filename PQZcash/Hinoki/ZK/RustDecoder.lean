module

public import PQZcash.Hinoki.ZK.RecoveryRomSqueeze
public import PQZcash.Hinoki.ZK.LoopCap
public import PQZcash.Hinoki.ZK.BlockField

@[expose] public section

/-!
# A decoder that reads the coins of the opening as the Rust does

`RecoveryRomSqueeze.lean` states the random-oracle endpoint for any decoder of wide challenges
and any widths. This file builds the decoder whose coins of the opening are those of
`prove_or_verify` (`pcs/beep/mod.rs:741-976`): one sample of 16 bytes for each field element,
in the order of the Rust, and the loop of `Transcript::positions` for the opened positions.
A block is the 32 bytes of one answer of the transcript oracle of `Blake2s.lean`.

## The decoder

A wide challenge is `k` blocks. Round `i` of the layout squeezes the first blocks of its wide
challenge, and `slotF c n` is the field element `BlockField.f128OfBlock` of block `n`.

* `rustRaw` reads the field elements of every group from a wide challenge. In the order of the
  Rust: group `0` is `gamma` of the first batch (`:773`) and the points of fold `0` (`:790`);
  group `k + 1` is the fold challenge `x` (`:833`), `gamma` (`:852`) and the points of fold
  `k + 1`; group `lanes₀ + 1` is the points of the binding at the switch (`:883-886`); group
  `lanes₀ + 2` is the positions of level 0 (`:909`); group `lanes₀ + 3` is `gamma` at the switch
  (`:954`) and the points of fold `0` of level 1; group `lanes₀ + 4 + k` is as group `k + 1`
  for level 1; the last group is the positions of level 1. `groupWidth` is the number of
  squeezes of a group.
* `loopPos` is the set of positions of a group of positions: `PositionsLoop.loopSetOr` of the
  positions `BlockField.posOfBlock` of its first `K` blocks, where `K` is the cap of the loop.
  At the cap the set is `firstSet`, the first `q` positions.
* `rustDecoder`: the `Recovery.Decoder` with `rd hd c = novelCoins β (rustRaw … c)`. A header
  coin and a coin of the step list read block `0` of a challenge: `rustDec`. A Pallas coin is
  the reduction of the 64 bytes of two challenges (`BlockField.pallasOfBlocks`), a coin of
  `F128` is `f128OfBlock`.
* `rustCode`: the column code whose symbol `j` is the evaluation at the field element of index
  `j`, as `NovelCoins.novelCoins` has it, and whose positions are those of `loopPos`, in
  increasing order.
* `stage₁`, `stage₂`, `stage₃`: the numbers of squeezes of the rounds of the three stages.
  `stop₂`, `stop₃`: the stop rules of the two loops.

## Results

* `rustFrame_coins`: the coins that the frame of the decoder reads are
  `novelCoins β (rawOf (withPins z (fieldsOf oc)) (posOf β S₀) (posOf β S₁))`: the coins of the
  model law `GoodProb.coinLawPins` with the field elements and the positions of the blocks.
* `rustCode_reads`, `rustCode_earlyPos`, `rustCode_squeezePos`: the hypotheses `hK`, `hpos` and
  `hsq` of the random-oracle endpoints hold for this decoder and code.

## What is a parameter, and what is not the Rust

* `HeaderReading`: how the header coins are read from the blocks of their samples, and the
  binding points `z` as a function of the header. In the Rust the binding points are two
  samples of another transcript (`Policy::binding_points`, `pcs/beep/mod.rs:250-254`).
* `fq2 : Block → Fq2`, the reading of a coin of the quadratic extension from one block. The
  Rust draws it by a rejection loop (`fp64_field.rs:124-132`). Here it is one round: the loop
  is not modelled.
* The fingerprint primes are three rounds, one candidate each, with the top and the low bit
  set and no test of primality. The Rust loops until a candidate is a new prime and absorbs it
  (`pcs/bitz/prime_fingerprints.rs:14-30`).
* The loops of the positions have the caps `K₀` and `K₁`. The Rust has none.
* A sample of the model is 32 bytes; `BlockField.lean` says what the bytes are that a coin of
  `F128` does not read, and how a Pallas coin of 64 bytes is read from two blocks.
* The round challenge of the Pallas gate is read as every other Pallas coin, from 64 bytes. The
  Rust at `2b8f971e4` reads it from 16 bytes for a round of degree at most `256`.
  `RustDecoderUpper.lean` has the decoder with that reading, `upperDecoder`.
-/

namespace PQZcash.Hinoki.ZK

/-! ## Wide challenges with other shadows -/

namespace Rounds

variable {B : Type*} {k : ℕ}

/-- **The squeezed blocks of a wide challenge do not depend on the shadows.** Block `j` of the
wide challenge of round `i`, for `j` below the width of the round, is the same for any two
lists of shadows of the same length. -/
theorem regroup_getD_apply (ws : List ℕ) (sh sh' : List (Fin k → B)) (bs : List B)
    (hl : sh.length = sh'.length) (i : ℕ) (d : Fin k → B) (j : Fin k)
    (hj : (j : ℕ) < ws.getD i 0) :
    (regroup ws sh bs).getD i d j = (regroup ws sh' bs).getD i d j := by
  induction ws generalizing sh sh' bs i with
  | nil =>
    cases sh <;> cases sh' <;> rfl
  | cons w ws ih =>
    cases sh with
    | nil =>
      obtain rfl : sh' = [] := List.length_eq_zero_iff.mp hl.symm
      rfl
    | cons s sh =>
      obtain ⟨s', sh', rfl⟩ := List.exists_cons_of_length_eq_add_one hl.symm
      rw [regroup, regroup]
      by_cases hw : w ≤ bs.length
      · rw [ite_eq_left hw, ite_eq_left hw]
        cases i with
        | zero =>
          have hjw : (j : ℕ) < (bs.take w).length := by
            rw [List.length_take]
            have : (j : ℕ) < w := hj
            omega
          change (bs.take w).getD j (s j) = (bs.take w).getD j (s' j)
          rw [List.getD_eq_getElem _ _ hjw, List.getD_eq_getElem _ _ hjw]
        | succ i =>
          exact ih sh sh' (bs.drop w) (by simpa using hl) i hj
      · rw [ite_eq_right hw, ite_eq_right hw]

end Rounds

namespace RustDecoder

open PQZcash.Oracle PQZcash.Fields LinearMap Module Fold Peel Level Disclosures LayoutS
  Schedule Checks Recovery CompactS NovelCoins GoodProb PositionsLoop BlockField

/-! ## The coins of the step list -/

section Prefix

variable {Fp Fq2 : Type} [Field Fp] [DecidableEq Fp] [Field Fq2] [DecidableEq Fq2]

/-- The number of samples of a coin of each code: two of 32 bytes for each Pallas element,
which the Rust reduces from one sample of 64 bytes, one for each other field element, one for a
string of bytes, three for the fingerprint primes. For the quadratic extension and the primes
the Rust loops; this is the number of samples when no candidate is rejected. A round challenge
of the Pallas gate (`pallasGate`) has the two samples of every other Pallas element here. -/
def rustCnt : CoinCode → ℕ
  | .none => 0
  | .pallas n => 2 * n
  | .pallasGate n => 2 * n
  | .fq2 n => n
  | .f128 n => n
  | .bytes _ => 1
  | .primes => 3

/-- The sample of the low 32 bytes of Pallas coin `i`. -/
def pallasLo {n : ℕ} (i : Fin n) : Fin (rustCnt (.pallas n)) :=
  ⟨2 * i, by have := i.isLt; change _ < 2 * n; omega⟩

/-- The sample of the high 32 bytes of Pallas coin `i`. -/
def pallasHi {n : ℕ} (i : Fin n) : Fin (rustCnt (.pallas n)) :=
  ⟨2 * i + 1, by have := i.isLt; change _ < 2 * n; omega⟩

/-- A coin of each code, from one block for each sample. Pallas coin `i` is the reduction of
the 64 bytes of the blocks `2 * i` and `2 * i + 1`, and so is round challenge `i` of the Pallas
gate (`pallasGate`). A coin of `F128` is `f128OfBlock`. A string of `n` bytes is the first `n`
bytes of one block, for `n ≤ 32`. A prime is the candidate of its block: the first 8 bytes with
the top and the low bit set, not tested. A coin of the quadratic extension is `fq2` of its
block. -/
def rustDec (fq2 : Block → Fq2) :
    (c : CoinCode) → (Fin (rustCnt c) → Block) → (sorts Fp Fq2).Coin c
  | .none, _ => ()
  | .pallas _, cs => fun i => pallasOfBlocks (cs (pallasLo i)) (cs (pallasHi i))
  | .pallasGate _, cs => fun i => pallasOfBlocks (cs (pallasLo i)) (cs (pallasHi i))
  | .fq2 _, cs => fun i => fq2 (cs i)
  | .f128 _, cs => fun i => f128OfBlock (cs i)
  | .bytes _, cs => fun i => ((cs ⟨0, Nat.zero_lt_one⟩).toList.getD i 0).toBitVec
  | .primes, cs => fun i =>
    BitVec.ofNat 64 (leNat (firstBytes 8 (by decide) (cs i))) ||| (BitVec.twoPow 64 63 ||| 1)

/-- The zero coins of a code. -/
def zeroCoin : (c : CoinCode) → (sorts Fp Fq2).Coin c
  | .none => ()
  | .pallas _ => fun _ => 0
  | .pallasGate _ => fun _ => 0
  | .fq2 _ => fun _ => 0
  | .f128 _ => fun _ => 0
  | .bytes _ => fun _ => 0
  | .primes => fun _ => 0

/-- The zero coins of a step: the default that a decoder gives for a step that did not run. -/
def zeroVCoin : (k : Kind FieldCode CoinCode) → k.VCoin (sorts Fp Fq2)
  | .coins c => zeroCoin c
  | .free _ _ => ()
  | .mask _ _ c => zeroCoin c
  | .xor _ _ c => zeroCoin c
  | .triple _ c => zeroCoin c
  | .trace _ c₁ c₂ => (zeroCoin c₁, zeroCoin c₂)

end Prefix

/-! ## The slots of the opening -/

/-- The number of DEEP points of round `j` of a level, and `0` after its last round. -/
def deepAt {L : ℕ} (d : Fin L → ℕ) (j : ℕ) : ℕ := if h : j < L then d ⟨j, h⟩ else 0

/-- The slot of DEEP point `m` of round `j` in its group: after `gamma` of the batch before
the level in round `0`, where `first` is the length of that `gamma`, and after the fold
challenge and `gamma` of round `j - 1` in a later round. -/
def deepSlot {L : ℕ} (d : Fin L → ℕ) (first j m : ℕ) : ℕ :=
  if j = 0 then first + m else 2 + deepAt d (j - 1) + m

/-- The number of squeezes of group `g` of the opening, for the caps `K₀` and `K₁` of the two
loops. -/
def groupWidth (G : Geometry) (K₀ K₁ : ℕ) (g : ℕ) : ℕ :=
  if g = 0 then 1 + G.pins + deepAt G.deep₀ 0
  else if g ≤ G.lanes₀ then 2 + deepAt G.deep₀ (g - 1) + deepAt G.deep₀ g
  else if g = G.lanes₀ + 1 then G.switchPins
  else if g = G.lanes₀ + 2 then K₀
  else if g = G.lanes₀ + 3 then 1 + G.switchPins + G.queries₀ + deepAt G.deep₁ 0
  else if g ≤ G.lanes₀ + 3 + G.lanes₁ then
    2 + deepAt G.deep₁ (g - (G.lanes₀ + 4)) + deepAt G.deep₁ (g - (G.lanes₀ + 3))
  else K₁

/-- The cell of a field element of the opening: its group and its slot in the group. The
binding points have no cell: they are read from the header. -/
def cellOf (G : Geometry) : FieldIdx G → ℕ × ℕ
  | .pinPoint _ => (0, 0)
  | .pinScale => (0, 0)
  | .pinCoeff i => (0, 1 + i)
  | .x₀ k => (k + 1, 0)
  | .scale₀ k => (k + 1, 1)
  | .deepPoint₀ k m => (k, deepSlot G.deep₀ (1 + G.pins) k m)
  | .coeff₀ k m => (k + 1, 2 + m)
  | .switchScale => (G.lanes₀ + 3, 0)
  | .switchPoint i => (G.lanes₀ + 1, i)
  | .switchCoeff i => (G.lanes₀ + 3, 1 + i)
  | .columnCoeff a => (G.lanes₀ + 3, 1 + G.switchPins + a)
  | .x₁ k => (G.lanes₀ + 4 + k, 0)
  | .scale₁ k => (G.lanes₀ + 4 + k, 1)
  | .deepPoint₁ k m =>
    (G.lanes₀ + 3 + k, deepSlot G.deep₁ (1 + G.switchPins + G.queries₀) k m)
  | .coeff₁ k m => (G.lanes₀ + 4 + k, 2 + m)

section Opening

variable {G : Geometry} {k : ℕ} [NeZero k]

/-- Block `n` of a wide challenge. -/
def blk (c : Fin k → Block) (n : ℕ) : Block := c (Fin.ofNat k n)

/-- The field element of slot `n` of a wide challenge: `F128::from_bytes` of its sample. -/
def slotF (c : Fin k → Block) (n : ℕ) : F128 := f128OfBlock (blk c n)

/-- The first `q` positions: the set that the capped loop gives when it reaches the cap. -/
def firstSet {P q : ℕ} (hq : q ≤ P) : PosSet P q :=
  ⟨Finset.univ.map (Fin.castLEEmb hq), by simp⟩

/-- **The positions of a group of positions.** The loop of `Transcript::positions`
(`pcs/beep/mod.rs:687-693`) on the positions of the first `K` blocks of the wide challenge:
the positions up to the first block at which `q` distinct ones are held. If `K` blocks hold
fewer, the set is `firstSet`. -/
def loopPos (h q K : ℕ) (hq : q ≤ 2 ^ h) (c : Fin k → Block) : PosSet (2 ^ h) q :=
  loopSetOr (firstSet hq) (List.ofFn fun i : Fin K => posOfBlock h (blk c i))

/-- The positions of a wide challenge read its first `K` blocks only. -/
theorem loopPos_congr (h q K : ℕ) (hq : q ≤ 2 ^ h) {c c' : Fin k → Block}
    (hc : ∀ i < K, blk c i = blk c' i) : loopPos h q K hq c = loopPos h q K hq c' := by
  unfold loopPos
  refine congrArg _ (congrArg List.ofFn (funext fun i => ?_))
  rw [hc i i.isLt]

/-- Position `a` of a set of positions, in increasing order: the order in which the Rust reads
the `BTreeSet`. -/
def posIdx {P q : ℕ} (s : PosSet P q) (a : Fin q) : Fin P := s.1.orderEmbOfFin s.2 a

variable (β : ℕ → F128) (h₁ h₂ K₀ K₁ : ℕ) (hq₀ : G.queries₀ ≤ 2 ^ h₁)
  (hq₁ : G.queries₁ ≤ 2 ^ h₂)

/-- **The field elements of an opening, read from one wide challenge in the slots of every
group.** Only the fields of the group of the challenge are read by `Disclosures.assemble`. The
binding points `z` are given. -/
def rustRaw (z : Fin G.pins → F128) (c : Fin k → Block) : Raw F128 G where
  pinPoint := z
  pinScale := slotF c 0
  pinCoeff i := slotF c (1 + i)
  x₀ _ := slotF c 0
  scale₀ _ := slotF c 1
  deepPoint₀ j m := slotF c (deepSlot G.deep₀ (1 + G.pins) j m)
  coeff₀ _ m := slotF c (2 + m)
  switchScale := slotF c 0
  switchPoint i := slotF c i
  switchCoeff i := slotF c (1 + i)
  pos₀ := posOf β (loopPos h₁ G.queries₀ K₀ hq₀ c)
  columnCoeff a := slotF c (1 + G.switchPins + a)
  x₁ _ := slotF c 0
  scale₁ _ := slotF c 1
  deepPoint₁ j m := slotF c (deepSlot G.deep₁ (1 + G.switchPins + G.queries₀) j m)
  coeff₁ _ m := slotF c (2 + m)
  pos₁ := posOf β (loopPos h₂ G.queries₁ K₁ hq₁ c)

/-- The wide challenge of group `i`, and a default for an index that is not a group. -/
def grpAt (oc : Fin G.groups → Fin k → Block) (i : ℕ) : Fin k → Block :=
  if h : i < G.groups then oc ⟨i, h⟩ else default

omit [NeZero k] in
/-- For an index `i` that is a group, `grpAt` is the wide challenge of group `i`; the default is
never read. Used when the field elements of the opening are read cell by cell
(`RustDecoderLaw.lean`, `ShadowFreeRust.lean`). -/
theorem grpAt_of_lt (oc : Fin G.groups → Fin k → Block) {i : ℕ} (h : i < G.groups) :
    grpAt oc i = oc ⟨i, h⟩ := dite_eq_left h

/-- The field elements of the opening, from the wide challenges of its groups: element `idx` is
the field element of its cell. -/
def fieldsOf (oc : Fin G.groups → Fin k → Block) (idx : FieldIdx G) : F128 :=
  slotF (grpAt oc (cellOf G idx).1) (cellOf G idx).2

end Opening

/-! ## The decoder and the code -/

/-- What the decoder is given about the header: the number of its samples, how the header coins
are read from one block for each sample, how they are read back from the header, and the
binding points of the opening as a function of the header. -/
structure HeaderReading (Stmt HC Hd : Type) (header : Stmt → HC → Hd) (G : Geometry) where
  /-- The number of samples of the header coins. -/
  nh : ℕ
  /-- The header coins, from one block for each sample. -/
  decH : (Fin nh → Block) → HC
  /-- The header coins, from the header. -/
  recH : Stmt → Hd → HC
  recH_header : ∀ x hc, recH x (header x hc) = hc
  /-- The binding points of the opening, from the header. -/
  z : Hd → Fin G.pins → F128

section Decoder

variable {Fp Fq2 : Type} [Field Fp] [DecidableEq Fp] [Field Fq2] [DecidableEq Fq2]
  {Stmt HC Hd : Type} {header : Stmt → HC → Hd} {G : Geometry}
  (R : HeaderReading Stmt HC Hd header G) (fq2 : Block → Fq2) (β : ℕ → F128) (k : ℕ)
  [NeZero k] (h₁ h₂ K₀ K₁ : ℕ) (hq₀ : G.queries₀ ≤ 2 ^ h₁) (hq₁ : G.queries₁ ≤ 2 ^ h₂)

/-- **The decoder of the coins of the Rust.** Its challenges are wide challenges of `k`
blocks. A header coin and a coin of the step list read block `0` of each of their challenges
(`rustDec`). The coins of a group of the opening are `novelCoins β` of the field elements
`rustRaw` of its wide challenge, with the binding points `R.z` of the header. -/
def rustDecoder (p : Profile) : Decoder p Fp Fq2 Stmt HC Hd header G (Fin k → Block) where
  nh := R.nh
  decH f := R.decH fun i => blk (f i) 0
  recH := R.recH
  recH_header := R.recH_header
  cnt := rustCnt
  dec c cs := rustDec fq2 c fun i => blk (cs i) 0
  dflt l := zeroVCoin (kind p l)
  pinDir hd i b := R.z hd i ^ 2 ^ (b : ℕ)
  pinMid hd i := shiftPoint β 0 G.lanes₁ G.finalWords (R.z hd i ^ 2 ^ G.lanes₀)
  rd hd c := novelCoins β (rustRaw β h₁ h₂ K₀ K₁ hq₀ hq₁ (R.z hd) c)

/-- **The decoder of the coins of the Rust, for any numbers of samples and any reading of a
coin from its samples.** A coin of the code `c` has `cnt c` wide challenges, and it is `dec c`
of block `0` of each. Every other field is that of `rustDecoder`: the header coins, the
default coins, the pin directions and the coins of a group of the opening. `rustDecoder` is
the case `rustCnt`, `rustDec` (`rustDecoder_eq_coded`), and `upperDecoder`
(`RustDecoderUpper.lean`) is the case `upperCnt`, `upperDec` (`upperDecoder_eq_coded`). A
statement about `codedDecoder cnt dec` is a statement about both. Nothing is claimed of the
law of a coin: it is that of `dec` on uniform blocks, whatever `dec` is. -/
def codedDecoder (cnt : CoinCode → ℕ)
    (dec : (c : CoinCode) → (Fin (cnt c) → Block) → (sorts Fp Fq2).Coin c) (p : Profile) :
    Decoder p Fp Fq2 Stmt HC Hd header G (Fin k → Block) where
  nh := R.nh
  decH f := R.decH fun i => blk (f i) 0
  recH := R.recH
  recH_header := R.recH_header
  cnt := cnt
  dec c cs := dec c fun i => blk (cs i) 0
  dflt l := zeroVCoin (kind p l)
  pinDir hd i b := R.z hd i ^ 2 ^ (b : ℕ)
  pinMid hd i := shiftPoint β 0 G.lanes₁ G.finalWords (R.z hd i ^ 2 ^ G.lanes₀)
  rd hd c := novelCoins β (rustRaw β h₁ h₂ K₀ K₁ hq₀ hq₁ (R.z hd) c)

/-- **The decoder of the pinned endpoints is `codedDecoder` at `rustCnt` and `rustDec`**, by
definition. -/
theorem rustDecoder_eq_coded (p : Profile) :
    rustDecoder (Fp := Fp) R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ p =
      codedDecoder R β k h₁ h₂ K₀ K₁ hq₀ hq₁ rustCnt (rustDec fq2) p :=
  rfl

/-- The field elements of an opening whose group `i` is read from the field elements `rs i`,
with the binding points `z`: what `Disclosures.assemble` keeps of the coins of each group. -/
def mixRaw (z : Fin G.pins → F128) (rs : ℕ → Raw F128 G) : Raw F128 G where
  pinPoint := z
  pinScale := (rs 0).pinScale
  pinCoeff := (rs 0).pinCoeff
  x₀ j := (rs (j + 1)).x₀ j
  scale₀ j := (rs (j + 1)).scale₀ j
  deepPoint₀ j := (rs j).deepPoint₀ j
  coeff₀ j := (rs (j + 1)).coeff₀ j
  switchScale := (rs (G.lanes₀ + 3)).switchScale
  switchPoint := (rs (G.lanes₀ + 1)).switchPoint
  switchCoeff := (rs (G.lanes₀ + 3)).switchCoeff
  pos₀ := (rs (G.lanes₀ + 2)).pos₀
  columnCoeff := (rs (G.lanes₀ + 3)).columnCoeff
  x₁ j := (rs (G.lanes₀ + 4 + j)).x₁ j
  scale₁ j := (rs (G.lanes₀ + 4 + j)).scale₁ j
  deepPoint₁ j := (rs (G.lanes₀ + 3 + j)).deepPoint₁ j
  coeff₁ j := (rs (G.lanes₀ + 4 + j)).coeff₁ j
  pos₁ := (rs (G.lanes₀ + G.lanes₁ + 4)).pos₁

omit [NeZero k] in
/-- The coins assembled from the coins `novelCoins β` of each group are `novelCoins β` of the
field elements of the groups. -/
theorem assemble_novelCoins (z : Fin G.pins → F128) (rs : ℕ → Raw F128 G) :
    assemble (fun i (b : Fin G.lanes₀) => z i ^ 2 ^ (b : ℕ))
        (fun i => shiftPoint β 0 G.lanes₁ G.finalWords (z i ^ 2 ^ G.lanes₀))
        (fun i => novelCoins β (rs i)) =
      novelCoins β (mixRaw z rs) :=
  rfl

/-- The field elements that the decoder reads from the groups are those of the cells. -/
theorem mixRaw_rustRaw (z : Fin G.pins → F128) (oc : Fin G.groups → Fin k → Block) :
    mixRaw z (fun i => rustRaw β h₁ h₂ K₀ K₁ hq₀ hq₁ z (grpAt oc i)) =
      rawOf (withPins z (fieldsOf oc))
        (posOf β (loopPos h₁ G.queries₀ K₀ hq₀ (grpAt oc (G.lanes₀ + 2))))
        (posOf β (loopPos h₂ G.queries₁ K₁ hq₁ (grpAt oc (G.lanes₀ + G.lanes₁ + 4)))) :=
  rfl

/-- **The coins that the frame of `codedDecoder` reads**, for any codes: the coins
`novelCoins β` of the field elements `rawOf`. The frame does not read `cnt` or `dec`.
`rustFrame_coins` is the case of `rustDecoder`. -/
theorem codedFrame_coins (cnt : CoinCode → ℕ)
    (dec : (c : CoinCode) → (Fin (cnt c) → Block) → (sorts Fp Fq2).Coin c) (p : Profile)
    (hd : Hd) (oc : Fin G.groups → Fin k → Block) :
    (codedDecoder (Fp := Fp) R β k h₁ h₂ K₀ K₁ hq₀ hq₁ cnt dec p).frame.coins hd oc =
      novelCoins β (rawOf (withPins (R.z hd) (fieldsOf oc))
        (posOf β (loopPos h₁ G.queries₀ K₀ hq₀ (grpAt oc (G.lanes₀ + 2))))
        (posOf β (loopPos h₂ G.queries₁ K₁ hq₁ (grpAt oc (G.lanes₀ + G.lanes₁ + 4))))) := by
  -- The coins are unfolded to `assemble` first: unified through the decoder, they cost a timeout.
  change assemble (fun i (b : Fin G.lanes₀) => R.z hd i ^ 2 ^ (b : ℕ))
      (fun i => shiftPoint β 0 G.lanes₁ G.finalWords (R.z hd i ^ 2 ^ G.lanes₀))
      (fun i => novelCoins β (rustRaw β h₁ h₂ K₀ K₁ hq₀ hq₁ (R.z hd) (grpAt oc i))) = _
  rw [assemble_novelCoins, mixRaw_rustRaw]

/-- **The coins that the frame of the decoder reads.** They are the coins `novelCoins β` of the
field elements `rawOf`, as in the model law `GoodProb.coinLawPins`: the binding points of the
header, the field element of the cell of every other name, and the positions that the two
loops draw from the groups `lanes₀ + 2` and `lanes₀ + lanes₁ + 4`. -/
theorem rustFrame_coins (p : Profile) (hd : Hd) (oc : Fin G.groups → Fin k → Block) :
    (rustDecoder (Fp := Fp) R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ p).frame.coins hd oc =
      novelCoins β (rawOf (withPins (R.z hd) (fieldsOf oc))
        (posOf β (loopPos h₁ G.queries₀ K₀ hq₀ (grpAt oc (G.lanes₀ + 2))))
        (posOf β (loopPos h₂ G.queries₁ K₁ hq₁ (grpAt oc (G.lanes₀ + G.lanes₁ + 4))))) :=
  codedFrame_coins R β k h₁ h₂ K₀ K₁ hq₀ hq₁ rustCnt (rustDec fq2) p hd oc

/-- **The column code of the decoder.** Symbol `j` of the encoding of a message of level 1 is its
evaluation at the field element of index `j`, and symbol `j` of the encoding of a final message
is the evaluation functional of index `j`: the vectors that `NovelCoins.novelCoins` gives for
an opened position. The opened positions of a level are those that the loop draws from the
group of the level, in increasing order. The tables have `2 ^ h₁` and `2 ^ h₂` columns. -/
def rustCode : ColumnCode F128 G Hd (Fin G.groups → Fin k → Block) (2 ^ h₁) (2 ^ h₂) where
  ev₀ j := evalPt (shiftPoint β 0 G.lanes₁ G.finalWords (bitsPoint β j))
  ev₁ j := typeVal β 0 G.finalWords (bitsPoint β j)
  pos₀ _ oc a := posIdx (loopPos h₁ G.queries₀ K₀ hq₀ (grpAt oc (G.lanes₀ + 2))) a
  pos₁ _ oc a := posIdx (loopPos h₂ G.queries₁ K₁ hq₁ (grpAt oc (G.lanes₀ + G.lanes₁ + 4))) a

/-- **The opened positions of the frame of `codedDecoder` are positions of the code**, for
any codes: the hypothesis `hK` of the endpoint. `rustCode_reads` and `upperCode_reads` are its
cases. -/
theorem codedCode_reads (cnt : CoinCode → ℕ)
    (dec : (c : CoinCode) → (Fin (cnt c) → Block) → (sorts Fp Fq2).Coin c) (p : Profile) :
    (rustCode (Hd := Hd) β k h₁ h₂ K₀ K₁ hq₀ hq₁).Reads
      (codedDecoder (Fp := Fp) R β k h₁ h₂ K₀ K₁ hq₀ hq₁ cnt dec p).frame :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- **The opened positions of the frame of the decoder are positions of the code**: the
hypothesis `hK` of the endpoint. -/
theorem rustCode_reads (p : Profile) :
    (rustCode (Hd := Hd) β k h₁ h₂ K₀ K₁ hq₀ hq₁).Reads
      (rustDecoder (Fp := Fp) R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ p).frame :=
  codedCode_reads R β k h₁ h₂ K₀ K₁ hq₀ hq₁ rustCnt (rustDec fq2) p

/-- **The positions of level 0 are read from the group of the positions of level 0**, so they
are known before the challenges of level 1: the hypothesis `hpos` of the endpoint. -/
theorem rustCode_earlyPos : (rustCode (Hd := Hd) β k h₁ h₂ K₀ K₁ hq₀ hq₁).EarlyPos := by
  intro hd oc oc' h
  have hlt : G.lanes₀ + 2 < G.groups := by
    change G.lanes₀ + 2 < G.lanes₀ + G.lanes₁ + 5
    omega
  funext a
  change posIdx (loopPos h₁ G.queries₀ K₀ hq₀ (grpAt oc (G.lanes₀ + 2))) a =
    posIdx (loopPos h₁ G.queries₀ K₀ hq₀ (grpAt oc' (G.lanes₀ + 2))) a
  rw [grpAt_of_lt oc hlt, grpAt_of_lt oc' hlt, h ⟨_, hlt⟩ le_rfl]

end Decoder

/-! ## The widths of the rounds and the stop rules of the loops -/

section Widths

variable (G : Geometry) (K₀ K₁ : ℕ)

/-- The numbers of squeezes of the rounds of the first stage: one for each of the `n` samples
of the header and of the step list, then the groups `0` to `lanes₀` of the opening. -/
def stage₁ (n : ℕ) : List ℕ :=
  List.replicate n 1 ++ (List.range (G.lanes₀ + 1)).map (groupWidth G K₀ K₁)

/-- The numbers of squeezes of the two rounds of the second stage: the points of the binding
at the switch, and the cap of the loop of the positions of level 0. -/
def stage₂ : List ℕ := [G.switchPins, K₀]

/-- The numbers of squeezes of the groups of field coins of the third stage: `gamma` at the
switch and the rounds of level 1. -/
def fields₃ : List ℕ :=
  (List.range (G.lanes₁ + 1)).map fun j => groupWidth G K₀ K₁ (G.lanes₀ + 3 + j)

/-- The numbers of squeezes of the rounds of the third stage: the groups of field coins and
the cap of the loop of the positions of level 1. -/
def stage₃ : List ℕ := fields₃ G K₀ K₁ ++ [K₁]

/-- The first stage has `n` rounds for the header and `lanes₀ + 1` for the groups of the opening.
The ROM games of the full work and `ShadowFreeRust.lean` take this count as the number of rounds of
the stage. -/
theorem length_stage₁ (n : ℕ) : (stage₁ G K₀ K₁ n).length = n + (G.lanes₀ + 1) := by
  simp [stage₁]

/-- The third stage has `lanes₁ + 2` rounds: `lanes₁ + 1` groups of field coins and the loop of the
positions of level 1. The round count of the stage in the ROM games of the full work and
`ShadowFreeRust.lean`. -/
theorem length_stage₃ : (stage₃ G K₀ K₁).length = G.lanes₁ + 2 := by
  simp [stage₃, fields₃]

/-- The stop rule of the second stage: the points at the switch are drawn and the squeezes
after them hold `queries₀` distinct positions. It is the condition of the `while` of
`Transcript::positions`. -/
def stop₂ (h₁ : ℕ) : List Block → Bool :=
  stageStop G.switchPins G.queries₀ (posOfBlock h₁)

/-- The stop rule of the third stage: the field coins of the stage are drawn and the squeezes
after them hold `queries₁` distinct positions. -/
def stop₃ (h₂ : ℕ) : List Block → Bool :=
  stageStop (fields₃ G K₀ K₁).sum G.queries₁ (posOfBlock h₂)

/-- No round squeezes more than `k` blocks, if no group does and `k` is not `0`. -/
theorem width_le {k : ℕ} (hk : ∀ g, groupWidth G K₀ K₁ g ≤ k) (hk₁ : 1 ≤ k) (n : ℕ) :
    ∀ w ∈ stage₁ G K₀ K₁ n ++ stage₂ G K₀ ++ stage₃ G K₀ K₁, w ≤ k := by
  have h₂ : G.switchPins = groupWidth G K₀ K₁ (G.lanes₀ + 1) := by
    simp [groupWidth]
  have h₃ : K₀ = groupWidth G K₀ K₁ (G.lanes₀ + 2) := by
    simp [groupWidth]
  have h₄ : K₁ = groupWidth G K₀ K₁ (G.lanes₀ + G.lanes₁ + 4) := by
    have e₂ : ¬ G.lanes₀ + G.lanes₁ + 4 ≤ G.lanes₀ := by omega
    have e₃ : ¬ G.lanes₀ + G.lanes₁ + 4 = G.lanes₀ + 1 := by omega
    have e₄ : ¬ G.lanes₀ + G.lanes₁ + 4 = G.lanes₀ + 2 := by omega
    have e₅ : ¬ G.lanes₀ + G.lanes₁ + 4 = G.lanes₀ + 3 := by omega
    have e₆ : ¬ G.lanes₀ + G.lanes₁ + 4 ≤ G.lanes₀ + 3 + G.lanes₁ := by omega
    simp [groupWidth, e₂, e₃, e₄, e₅, e₆]
  intro w hw
  simp only [stage₁, stage₂, stage₃, fields₃, List.mem_append, List.mem_replicate, List.mem_map,
    List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with ((⟨-, rfl⟩ | ⟨g, -, rfl⟩) | rfl | rfl) | ⟨j, -, rfl⟩ | rfl
  · exact hk₁
  · exact hk g
  · rw [h₂]
    exact hk _
  · rw [h₃]
    exact hk _
  · exact hk _
  · rw [h₄]
    exact hk _

end Widths

/-! ## The positions of level 0 are read from squeezed blocks -/

section Squeeze

variable {Fp Fq2 : Type} [Field Fp] [DecidableEq Fp] [Field Fq2] [DecidableEq Fq2]
  {Stmt HC Hd : Type} {header : Stmt → HC → Hd} {G : Geometry}
  (R : HeaderReading Stmt HC Hd header G) (fq2 : Block → Fq2) (β : ℕ → F128) (k : ℕ)
  [NeZero k] (h₁ h₂ K₀ K₁ : ℕ) (hq₀ : G.queries₀ ≤ 2 ^ h₁) (hq₁ : G.queries₁ ≤ 2 ^ h₂)

/-- Block `i` of a wide challenge, for `i` below `k`, is its block of index `i`. -/
theorem val_ofNat_of_lt {i : ℕ} (hi : i < k) : ((Fin.ofNat k i : Fin k) : ℕ) = i :=
  Nat.mod_eq_of_lt hi

/-- **The positions of the first opening do not change when the blocks that the rounds of the
first two stages do not squeeze are changed**, for `codedDecoder` at any codes: the hypothesis
`hsq` of the endpoint, for the widths `stage₁` and `stage₂`. The loop reads the first `K₀`
blocks of the wide challenge of its group, and the round of the group squeezes `K₀` blocks.
The number of samples of the step list does not enter. `rustCode_squeezePos` and
`upperCode_squeezePos` are its cases. -/
theorem codedCode_squeezePos (cnt : CoinCode → ℕ)
    (dec : (c : CoinCode) → (Fin (cnt c) → Block) → (sorts Fp Fq2).Coin c) (p : Profile)
    (hK₀ : K₀ ≤ k) :
    SqueezePos (codedDecoder (Fp := Fp) R β k h₁ h₂ K₀ K₁ hq₀ hq₁ cnt dec p)
      (rustCode (Hd := Hd) β k h₁ h₂ K₀ K₁ hq₀ hq₁)
      (stage₁ G K₀ K₁ (R.nh + (codedDecoder (Fp := Fp) R β k h₁ h₂ K₀ K₁ hq₀ hq₁ cnt dec p).np))
      (stage₂ G K₀) := by
  intro x sh sh' bs hsh hsh' hbs
  set n := R.nh + (codedDecoder (Fp := Fp) R β k h₁ h₂ K₀ K₁ hq₀ hq₁ cnt dec p).np with hn
  have hlt : G.lanes₀ + 2 < G.groups := by
    change G.lanes₀ + 2 < G.lanes₀ + G.lanes₁ + 5
    omega
  -- The width of the round of the positions of level 0.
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
    -- The goal is unfolded first: unified through `blk` and `groupsOf`, it costs a timeout.
    unfold blk groupsOf
    exact Rounds.regroup_getD_apply _ sh sh' bs (hsh.trans hsh'.symm) _ default _
      (by rw [hw, val_ofNat_of_lt k (lt_of_lt_of_le hi hK₀)]; exact hi)
  change Finset.univ.image (fun a => Fin.castAdd (2 ^ h₂) (posIdx _ a)) =
    Finset.univ.image (fun a => Fin.castAdd (2 ^ h₂) (posIdx _ a))
  exact congrArg (fun s => Finset.univ.image fun a => Fin.castAdd (2 ^ h₂) (posIdx s a)) hS

/-- **The positions of the first opening do not change when the blocks that the rounds of the
first two stages do not squeeze are changed**: the hypothesis `hsq` of the endpoint, for the
widths `stage₁` and `stage₂`. The loop reads the first `K₀` blocks of the wide challenge of
its group, and the round of the group squeezes `K₀` blocks. -/
theorem rustCode_squeezePos (p : Profile) (hK₀ : K₀ ≤ k) :
    SqueezePos (rustDecoder (Fp := Fp) R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ p)
      (rustCode (Hd := Hd) β k h₁ h₂ K₀ K₁ hq₀ hq₁)
      (stage₁ G K₀ K₁ (R.nh + (rustDecoder (Fp := Fp) R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ p).np))
      (stage₂ G K₀) :=
  codedCode_squeezePos R β k h₁ h₂ K₀ K₁ hq₀ hq₁ rustCnt (rustDec fq2) p hK₀

end Squeeze

end RustDecoder

end PQZcash.Hinoki.ZK
