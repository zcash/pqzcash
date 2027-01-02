module

public import PQZcash.Hinoki.ZK.RustDecoderLaw

@[expose] public section

/-!
# The decoder of the Rust reads the squeezed blocks only

The state of the hashed prover `Recovery.sqProver₃` has uniform blocks that no hash call
answers: for each round the blocks of its wide challenge that the round does not squeeze, and
for each of the two loops of the positions the blocks after its stop. This file proves that
the decoder `RustDecoder.rustDecoder` and the column code `RustDecoder.rustCode` do not read them.
It is the part of the statement "the prover does not read its shadow" that is about the
decoder. The part about the prover of the rounds and the game is neither stated nor proved in
Lean.

## Results

* `rustDecoder_decH_congr`, `rustDecoder_dec_congr`: a header coin and a coin of the step list
  read block `0` of each of their wide challenges.
* `loopPos_congr_of_stop`: of the wide challenge of a group of positions, the loop reads the blocks
  up to its stop only. These are the blocks that the chain of the stage squeezes when the loop stops
  before its cap.

## What is not proved

That the messages, the columns and the stop rules of `sqProver₃` are functions of the decoded
coins, and that the real game of the endpoint is therefore the game of the prover whose shadow
blocks are constants. The messages of a stage after a loop read the blocks after the stop only
on runs in which the loop has stopped or reached its cap, so that statement is about reachable
runs and is not an equality of functions.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle

namespace PositionsLoop

open GoodProb

/-- **The set of the loop does not read the tape after a stop.** Two tapes with the same first
`t` positions, on which the loop has stopped, give the same set. -/
theorem loopSetOr_congr_of_stop {P q : ℕ} (dflt : PosSet P q) {l l' : List (Fin P)} (t : ℕ)
    (ht : l.take t = l'.take t) (hs : posStop q (l.take t) = true) :
    loopSetOr dflt l = loopSetOr dflt l' :=
  calc loopSetOr dflt l = loopSetOr dflt (l.take t ++ l.drop t) := by
        rw [List.take_append_drop]
    _ = loopSetOr dflt (l.take t) := loopSetOr_append_of_stop _ _ _ hs
    _ = loopSetOr dflt (l'.take t) := by rw [ht]
    _ = loopSetOr dflt (l'.take t ++ l'.drop t) :=
        (loopSetOr_append_of_stop _ _ _ (ht ▸ hs)).symm
    _ = loopSetOr dflt l' := by rw [List.take_append_drop]

end PositionsLoop

namespace RustDecoder

open PQZcash.Fields Disclosures Schedule Recovery NovelCoins GoodProb PositionsLoop BlockField

section Loop

variable {k : ℕ} [NeZero k]

/-- **The positions of a wide challenge do not read the blocks after the stop of the loop.**
If two wide challenges have the same first `t` blocks, and the loop has stopped on the
positions of these blocks, they give the same set of positions. -/
theorem loopPos_congr_of_stop (h q K : ℕ) (hq : q ≤ 2 ^ h) {c c' : Fin k → Block} (t : ℕ)
    (hc : ∀ i < t, blk c i = blk c' i)
    (hs : posStop q ((List.ofFn fun i : Fin K => posOfBlock h (blk c i)).take t) = true) :
    loopPos h q K hq c = loopPos h q K hq c' :=
  loopSetOr_congr_of_stop _ t
    (take_ofFn_congr (fun j hj => congrArg (posOfBlock h) (hc j hj)) le_rfl) hs

end Loop

section Decoder

variable {Fp Fq2 : Type} [Field Fp] [DecidableEq Fp] [Field Fq2] [DecidableEq Fq2]
  {Stmt HC Hd : Type} {header : Stmt → HC → Hd} {G : Geometry}
  (R : HeaderReading Stmt HC Hd header G) (fq2 : Block → Fq2) (β : ℕ → F128) (k : ℕ)
  [NeZero k] (h₁ h₂ K₀ K₁ : ℕ) (hq₀ : G.queries₀ ≤ 2 ^ h₁) (hq₁ : G.queries₁ ≤ 2 ^ h₂)
  (p : Profile) (cnt : CoinCode → ℕ)
  (dec : (c : CoinCode) → (Fin (cnt c) → Block) → (sorts Fp Fq2).Coin c)

local notation "ℰ" => rustDecoder (Fp := Fp) R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ p

local notation "𝒞" => codedDecoder (Fp := Fp) R β k h₁ h₂ K₀ K₁ hq₀ hq₁ cnt dec p

/-- The header coins of `codedDecoder` read block `0` of each wide challenge, for any codes. -/
theorem codedDecoder_decH_congr {f f' : Fin R.nh → Fin k → Block}
    (h : ∀ i, blk (f i) 0 = blk (f' i) 0) : (𝒞).decH f = (𝒞).decH f' :=
  congrArg R.decH (funext h)

/-- A coin of the step list of `codedDecoder` reads block `0` of each of its wide challenges,
for any codes. -/
theorem codedDecoder_dec_congr (c : CoinCode) {cs cs' : Fin (cnt c) → Fin k → Block}
    (h : ∀ i, blk (cs i) 0 = blk (cs' i) 0) : (𝒞).dec c cs = (𝒞).dec c cs' :=
  congrArg (dec c) (funext h)

/-- The coins of the opening of `codedDecoder` are a function of the field elements other than
the binding points and of the two sets of positions, for any codes. -/
theorem codedFrame_coins_eq_of (hd : Hd) {oc oc' : Fin G.groups → Fin k → Block}
    (hf : ∀ a : FieldIdx G, isPin a = false → fieldsOf oc a = fieldsOf oc' a)
    (hp₀ : loopPos h₁ G.queries₀ K₀ hq₀ (grpAt oc (G.lanes₀ + 2)) =
      loopPos h₁ G.queries₀ K₀ hq₀ (grpAt oc' (G.lanes₀ + 2)))
    (hp₁ : loopPos h₂ G.queries₁ K₁ hq₁ (grpAt oc (G.lanes₀ + G.lanes₁ + 4)) =
      loopPos h₂ G.queries₁ K₁ hq₁ (grpAt oc' (G.lanes₀ + G.lanes₁ + 4))) :
    (𝒞).frame.coins hd oc = (𝒞).frame.coins hd oc' := by
  rw [codedFrame_coins, codedFrame_coins, withPins_congr (R.z hd) hf, hp₀, hp₁]

/-- The header coins read block `0` of each wide challenge. -/
theorem rustDecoder_decH_congr {f f' : Fin R.nh → Fin k → Block}
    (h : ∀ i, blk (f i) 0 = blk (f' i) 0) : (ℰ).decH f = (ℰ).decH f' :=
  codedDecoder_decH_congr R β k h₁ h₂ K₀ K₁ hq₀ hq₁ p rustCnt (rustDec fq2) h

/-- A coin of the step list reads block `0` of each of its wide challenges. -/
theorem rustDecoder_dec_congr (c : CoinCode) {cs cs' : Fin (rustCnt c) → Fin k → Block}
    (h : ∀ i, blk (cs i) 0 = blk (cs' i) 0) : (ℰ).dec c cs = (ℰ).dec c cs' :=
  codedDecoder_dec_congr R β k h₁ h₂ K₀ K₁ hq₀ hq₁ p rustCnt (rustDec fq2) c h

/-- The coins of the opening are a function of the field elements other than the binding
points and of the two sets of positions. -/
theorem rustFrame_coins_eq_of (hd : Hd) {oc oc' : Fin G.groups → Fin k → Block}
    (hf : ∀ a : FieldIdx G, isPin a = false → fieldsOf oc a = fieldsOf oc' a)
    (hp₀ : loopPos h₁ G.queries₀ K₀ hq₀ (grpAt oc (G.lanes₀ + 2)) =
      loopPos h₁ G.queries₀ K₀ hq₀ (grpAt oc' (G.lanes₀ + 2)))
    (hp₁ : loopPos h₂ G.queries₁ K₁ hq₁ (grpAt oc (G.lanes₀ + G.lanes₁ + 4)) =
      loopPos h₂ G.queries₁ K₁ hq₁ (grpAt oc' (G.lanes₀ + G.lanes₁ + 4))) :
    (ℰ).frame.coins hd oc = (ℰ).frame.coins hd oc' :=
  codedFrame_coins_eq_of R β k h₁ h₂ K₀ K₁ hq₀ hq₁ p rustCnt (rustDec fq2) hd hf hp₀ hp₁

end Decoder

end RustDecoder

end PQZcash.Hinoki.ZK
