module

public import PQZcash.Hinoki.Beep.Basis
public import PQZcash.Hinoki.Beep.Policy
meta import PQZcash.Hinoki.Beep.Basis
import all Init.Data.Array.Basic
import all Batteries.Data.Except

@[expose] public section

/-!
# The BEEP opening: the compact mask

The committed message is not the witness and its masks as they are. Its first words are random
pads, and each word that holds data has a pad added to it, times a scale. A public mixer says
which pad and which scale, from a seed that the proof carries. So a claim about the data words
is a claim about the committed message with other weights: each weight stays at its word, and
goes to the word's pad as well, times the scale. This file has the mixer and those weights.

The specification is `writeups/PIOP.md` of halo2, "Zero-knowledge masking":

* "The compact BEEP mask adds a scaled pad to each occupied word and stores each of the 2,048
  random pads at an anchor in the same message. The mixer spreads the pads across the final-fold
  blocks that hold data. The verifier extends the opening weights to cancel the pad
  contributions."

It gives neither the mixer nor the weights. They follow the Rust alone,
`halo2_proofs/src/plonk/hinoki/pcs/beep/compact_mask.rs`:

| Here | The Rust |
| --- | --- |
| `Mask.Layout`, `Policy.maskLayout` | `Layout`, `Policy::mask_layout` in `beep/mod.rs` |
| `Mask.visit` | `Layout::visit` |
| `Mask.extend` | `Layout::extend_weights` |
| `Beep.blake3Mixer` | the stream of `Layout::visit` |

## The mixer's stream

The mixer reads a stream that BLAKE3 derives from the seed, under the context string
`Halo2 BEEP compact mixer v1`. The oracles of `PQZcash/Hinoki/Blake3.lean` have none for it. So
the mixer here takes the stream as a function, from the index of a block of 64 bytes to the
block, and `blake3Mixer` is the stream of the verifier. What is proved holds of every stream.

## Two differences

A scale is 16 bytes of the stream, and the Rust reads on until they are not all zero. A
computation here is finite, so a scale takes a bound on its attempts, and the weights do not
extend if a scale meets it (`Mask.Failure.bound`). The bound only refuses: with a larger one the
weights extend to the same (`Mask.extend_mono`). That the verifier's stream meets the bound
for no seed is not proved, and no chance is stated for it: the stream is no oracle here. The
soundness theorems need neither: they hold for every bound on a scale, and a verifier within
larger limits is compared with the model at its own bound (`SamplingLimits.reading` in
`PQZcash/Hinoki/Beep/Limits.lean`).

The Rust takes the number of words less the number of data words before it checks that there
are that many, and would stop on a layout with more data words than words. Here the weights of
such a layout do not extend. Key generation builds none: its committed message has the data
words and 2,048 more at least (`Policy.dataWords_add_le_of_new?`).

## What is proved

The extended weights have a weight for each word of the committed message (`Mask.size_extend`).
And they open what the mask hides (`Mask.dot_extend`): the sum of a message of that many words
with the extended weights is the sum, with the weights of the claim, of the data words that the
mask hides in that message, where a word hides its own value plus its pad times its scale
(`Mask.unmask`). This holds of every message and every mixer, so a prover that opens the
extended weights has opened the claim's weights on some data words, whatever pads it chose.

That the mask hides anything is not proved, and the Rust says that "joint hiding for the full
Fiat–Shamir transcript remains an open argument". The two facts that the Rust's unit tests check
of the mixer are checked here on the same layouts and seeds (`§ Small cases`): the pads of a
lane are distinct and lie in other lanes, and every word from the first mixed block on is mixed
once.
-/

namespace PQZcash.Hinoki.Beep

open CompPoly CompPoly.Bytes
open PQZcash.Fields BF128Ghash

namespace Mask

/-- The layout of the compact mask (`Layout`). The Rust has 2,048 pads, as a constant. -/
structure Layout where
  /-- The number of data words: the words that hold the witness and its masks, which are the
  last ones of the message. -/
  active : ℕ
  /-- The number of words of the committed message. -/
  words : ℕ
  /-- The number of lanes of a block of the final fold. -/
  finalLanes : ℕ
  /-- The number of pads, which are the first words of the message (`PAD_WORDS`). -/
  pads : ℕ
  deriving DecidableEq

/-- A word that the mixer mixes: its position in the message, the position of its pad, and the
scale of the pad. -/
structure Mix where
  /-- The position of the word. -/
  position : ℕ
  /-- The position of the pad that is added to the word. -/
  pad : ℕ
  /-- What the pad is multiplied by, which is not zero. -/
  scale : F128
  deriving DecidableEq

/-- Why weights do not extend. -/
inductive Failure
  /-- The Rust refuses: the weights do not fit the layout, or the layout has too few pads. -/
  | refused
  /-- No scale within the bound on its attempts. The Rust has no such bound. -/
  | bound
  deriving DecidableEq

/-- The mixer's stream where it has been read to: the index of the next block of 64 bytes, and
the bytes of the blocks before it that are not read yet. -/
structure Cursor where
  /-- The index of the next block. -/
  next : ℕ
  /-- The bytes that are not read yet, of the blocks before it. -/
  buffer : List UInt8

/-- Bytes that were read from the stream, with the stream after them. -/
structure Read where
  /-- The bytes. -/
  bytes : List UInt8
  /-- The stream after them. -/
  cursor : Cursor

/-- Read the next `count` bytes of the stream, for `count` up to 64: from the bytes that are not
read yet, with one more block if they are too few. -/
def Cursor.read (blocks : ℕ → Block) (count : ℕ) (cursor : Cursor) : Read :=
  if count ≤ cursor.buffer.length then
    { bytes := cursor.buffer.take count
      cursor := { cursor with buffer := cursor.buffer.drop count } }
  else
    let buffer := cursor.buffer ++ (blocks cursor.next).toList
    { bytes := buffer.take count
      cursor := { next := cursor.next + 1, buffer := buffer.drop count } }

/-- A scale, with the stream after it. -/
structure Scaled where
  /-- The scale. -/
  scale : F128
  /-- The stream after it. -/
  cursor : Cursor

/-- **A scale**: the next 16 bytes of the stream that are not all zero, within `attempts` reads
of 16 bytes. The Rust has no such bound. -/
def scale (blocks : ℕ → Block) : ℕ → Cursor → Option Scaled
  | 0, _ => none
  | attempts + 1, cursor =>
    let read := cursor.read blocks 16
    if Bitz.fieldOfBytes read.bytes = 0 then scale blocks attempts read.cursor
    else some { scale := Bitz.fieldOfBytes read.bytes, cursor := read.cursor }

/-- The mixes of a lane, with the stream after them. -/
structure Mixed where
  /-- The mixes, in the order of the words. -/
  mixes : List Mix
  /-- The stream after them. -/
  cursor : Cursor

/-- **The mixes of the words of one lane**, at `positions`, of which `taken` have a pad already.
The pads that the lane may take are `available`, the taken ones first. The next word takes one
of the others: 8 bytes of the stream, as an integer, choose it, and it changes places with the
first of them. Then the word's scale is read. With no pad left, the Rust refuses. -/
def laneMixes (blocks : ℕ → Block) (attempts : ℕ) :
    List ℕ → ℕ → Array ℕ → Cursor → Except Failure Mixed
  | [], _, _, cursor => .ok { mixes := [], cursor := cursor }
  | position :: positions, taken, available, cursor =>
    if available.size ≤ taken then .error .refused
    else
      let read := cursor.read blocks 8
      let chosen := taken + ofListLE read.bytes % (available.size - taken)
      let swapped := available.swapIfInBounds taken chosen
      match scale blocks attempts read.cursor with
      | none => .error .bound
      | some scaled =>
        match laneMixes blocks attempts positions (taken + 1) swapped scaled.cursor with
        | .error failure => .error failure
        | .ok rest =>
          .ok
            { mixes :=
                { position := position, pad := swapped.getD taken 0, scale := scaled.scale }
                  :: rest.mixes
              cursor := rest.cursor }

/-- The mixes of the lanes `lanes`, one lane after another, from the first mixed block on. A
lane may take the pads that are not in it, and its words are a block apart. -/
def lanesMixes (layout : Layout) (blocks : ℕ → Block) (attempts firstBlock : ℕ) :
    List ℕ → Cursor → Except Failure (List Mix)
  | [], _ => .ok []
  | lane :: lanes, cursor =>
    let available := ((List.range layout.pads).filter (· % layout.finalLanes != lane)).toArray
    let first := firstBlock + lane
    let positions :=
      List.range' first (divCeil (layout.words - first) layout.finalLanes) layout.finalLanes
    match laneMixes blocks attempts positions 0 available cursor with
    | .error failure => .error failure
    | .ok mixed =>
      match lanesMixes layout blocks attempts firstBlock lanes mixed.cursor with
      | .error failure => .error failure
      | .ok rest => .ok (mixed.mixes ++ rest)

/-- **The mixes of a layout** (`visit`), from the mixer's stream and within `attempts` reads for
a scale. Every word from the first mixed block on is mixed, lane by lane. The first mixed block
is the block of the first data word, and the Rust refuses a layout where it starts among the
pads. -/
def visit (layout : Layout) (blocks : ℕ → Block) (attempts : ℕ) : Except Failure (List Mix) :=
  if layout.words < layout.active then .error .refused
  else
    let start := layout.words - layout.active
    let firstBlock := start - start % layout.finalLanes
    if firstBlock < layout.pads then .error .refused
    else
      lanesMixes layout blocks attempts firstBlock (List.range layout.finalLanes)
        { next := 0, buffer := [] }

section Product

variable (mul : F128 → F128 → F128)

/-- The product that the computations of this section take. -/
local infixl:70 " ⊗ " => mul

/-- The weights of the words of the message, from the weights of the data words and the mixes:
each data word has its weight, and the pad of a data word has the word's weight more, times the
scale. A mixed word before the first data word holds a pad alone, and has no weight. -/
def spreadWeights (layout : Layout) (weights : Array F128) (mixes : List Mix) : Array F128 :=
  let start := layout.words - layout.active
  mixes.foldl
    (fun extended mix =>
      if start ≤ mix.position then
        extended.modify mix.pad (· + mix.scale ⊗ weights.getD (mix.position - start) 0)
      else extended)
    (Array.replicate start 0 ++ weights)

/-- **The weights of a claim, extended to the committed message** (`extend_weights`). The claim
has a weight for each data word. The Rust refuses fewer weights than data words, and takes more
if the ones past the data words are zero. -/
def extend (layout : Layout) (blocks : ℕ → Block) (attempts : ℕ) (weights : Array F128) :
    Except Failure (Array F128) :=
  if weights.size < layout.active
      ∨ (weights.extract layout.active weights.size).any (· != 0) then
    .error .refused
  else
    match visit layout blocks attempts with
    | .error failure => .error failure
    | .ok mixes => .ok (spreadWeights mul layout (weights.extract 0 layout.active) mixes)

end Product

/-! ## More attempts for a scale

The bound on the attempts of a scale only refuses. With a larger bound, weights that extended
extend to the same. -/

/-- A scale within more attempts is the scale within fewer, if there is one. -/
theorem scale_mono {blocks : ℕ → Block} {few many : ℕ} (h : few ≤ many) {cursor : Cursor}
    {scaled : Scaled} (hfew : scale blocks few cursor = some scaled) :
    scale blocks many cursor = some scaled := by
  induction few generalizing many cursor with
  | zero => exact absurd hfew (by simp [scale])
  | succ few ih =>
    obtain ⟨many, rfl⟩ : ∃ m, many = m + 1 := ⟨many - 1, by omega⟩
    rw [scale] at hfew ⊢
    split
    · rename_i hzero
      rw [ite_eq_left hzero] at hfew
      exact ih (by omega) hfew
    · rename_i hzero
      rw [ite_eq_right hzero] at hfew
      exact hfew

/-- The mixes of a lane within more attempts for a scale are those within fewer. -/
theorem laneMixes_mono {blocks : ℕ → Block} {few many : ℕ} (h : few ≤ many)
    {positions : List ℕ} {taken : ℕ} {available : Array ℕ} {cursor : Cursor} {mixed : Mixed}
    (hfew : laneMixes blocks few positions taken available cursor = .ok mixed) :
    laneMixes blocks many positions taken available cursor = .ok mixed := by
  induction positions generalizing taken available cursor mixed with
  | nil => exact hfew
  | cons position positions ih =>
    rw [laneMixes] at hfew ⊢
    split
    · rename_i hnone
      rw [ite_eq_left hnone] at hfew
      exact hfew
    · rename_i hsome
      rw [ite_eq_right hsome] at hfew
      dsimp only at hfew ⊢
      cases hscale : scale blocks few
          (cursor.read blocks 8).cursor with
      | none =>
        rw [hscale] at hfew
        exact absurd hfew (by simp)
      | some scaled =>
        rw [hscale] at hfew
        rw [scale_mono h hscale]
        dsimp only at hfew ⊢
        cases hrest : laneMixes blocks few positions (taken + 1)
            (available.swapIfInBounds taken
              (taken + ofListLE (cursor.read blocks 8).bytes % (available.size - taken)))
            scaled.cursor with
        | error failure =>
          rw [hrest] at hfew
          exact absurd hfew (by simp)
        | ok rest =>
          rw [hrest] at hfew
          rw [ih hrest]
          exact hfew

/-- The mixes of several lanes within more attempts for a scale are those within fewer. -/
theorem lanesMixes_mono {layout : Layout} {blocks : ℕ → Block} {few many : ℕ} (h : few ≤ many)
    {firstBlock : ℕ} {lanes : List ℕ} {cursor : Cursor} {mixes : List Mix}
    (hfew : lanesMixes layout blocks few firstBlock lanes cursor = .ok mixes) :
    lanesMixes layout blocks many firstBlock lanes cursor = .ok mixes := by
  induction lanes generalizing cursor mixes with
  | nil => exact hfew
  | cons lane lanes ih =>
    rw [lanesMixes] at hfew ⊢
    cases hlane : laneMixes blocks few
        (List.range' (firstBlock + lane)
          (divCeil (layout.words - (firstBlock + lane)) layout.finalLanes) layout.finalLanes)
        0 ((List.range layout.pads).filter (· % layout.finalLanes != lane)).toArray cursor with
    | error failure =>
      rw [hlane] at hfew
      exact absurd hfew (by simp)
    | ok mixed =>
      rw [hlane] at hfew
      rw [laneMixes_mono h hlane]
      dsimp only at hfew ⊢
      cases hrest : lanesMixes layout blocks few firstBlock lanes mixed.cursor with
      | error failure =>
        rw [hrest] at hfew
        exact absurd hfew (by simp)
      | ok rest =>
        rw [hrest] at hfew
        rw [ih hrest]
        exact hfew

/-- The mixes of a layout within more attempts for a scale are those within fewer. -/
theorem visit_mono {layout : Layout} {blocks : ℕ → Block} {few many : ℕ} (h : few ≤ many)
    {mixes : List Mix} (hfew : visit layout blocks few = .ok mixes) :
    visit layout blocks many = .ok mixes := by
  unfold visit at hfew ⊢
  split
  · rename_i hwords
    rw [ite_eq_left hwords] at hfew
    exact hfew
  · rename_i hwords
    rw [ite_eq_right hwords] at hfew
    dsimp only at hfew ⊢
    split
    · rename_i hpads
      rw [ite_eq_left hpads] at hfew
      exact hfew
    · rename_i hpads
      rw [ite_eq_right hpads] at hfew
      exact lanesMixes_mono h hfew

/-- **A larger bound on the attempts of a scale changes no weights.** Weights that extend within
fewer attempts extend to the same within more. -/
theorem extend_mono {mul : F128 → F128 → F128} {layout : Layout} {blocks : ℕ → Block}
    {few many : ℕ} (h : few ≤ many) {weights extended : Array F128}
    (hfew : extend mul layout blocks few weights = .ok extended) :
    extend mul layout blocks many weights = .ok extended := by
  unfold extend at hfew ⊢
  split
  · rename_i hrefused
    rw [ite_eq_left hrefused] at hfew
    exact hfew
  · rename_i htakes
    rw [ite_eq_right htakes] at hfew
    cases hvisit : visit layout blocks few with
    | error failure =>
      rw [hvisit] at hfew
      exact absurd hfew (by simp)
    | ok mixes =>
      rw [hvisit] at hfew
      rw [visit_mono h hvisit]
      exact hfew

/-! ## What the extended weights open -/

/-- **The data word that a message hides at `index`**: the word at the data word's place, plus,
for each mix of that place, the mix's pad times its scale. The prover's mask puts the data word
plus its scaled pad at that place, and adding the scaled pad again takes it away. -/
def unmask (layout : Layout) (mixes : List Mix) (message : List F128) (index : ℕ) : F128 :=
  message.getD (layout.words - layout.active + index) 0
    + (mixes.map fun mix =>
      if mix.position = layout.words - layout.active + index then
        mix.scale * message.getD mix.pad 0
      else 0).sum

/-- The entries of the first list past the end of the second do not count in the sum of
products. -/
theorem dot_take_left {count : ℕ} {right : List F128} (h : right.length ≤ count)
    (left : List F128) : dot (· * ·) (left.take count) right = dot (· * ·) left right := by
  induction left generalizing count right with
  | nil => simp
  | cons a left ih =>
    cases right with
    | nil => rw [dot_nil_right, dot_nil_right]
    | cons b right =>
      obtain ⟨count, rfl⟩ : ∃ c, count = c + 1 := ⟨count - 1, by simp at h; omega⟩
      rw [List.take_succ_cons, dot_cons, dot_cons, ih (by simpa using h)]

/-- The sum of products of two lists is the sum, over the places of the first, of the products
of the entries, a missing entry of the second counting as zero. -/
theorem dot_eq_sum (left right : List F128) :
    dot (· * ·) left right
      = ∑ i ∈ Finset.range left.length, left.getD i 0 * right.getD i 0 := by
  induction left generalizing right with
  | nil => simp [dot]
  | cons a left ih =>
    cases right with
    | nil => simp [dot]
    | cons b right =>
      rw [dot_cons, ih, List.length_cons, Finset.sum_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      ring

/-- Adding to the weight of a word adds that much of the word to the sum, for a message that is
no longer than the weights. -/
private theorem sum_modify (weights : Array F128) (pad : ℕ) (weight : F128)
    (message : List F128) (hlength : message.length ≤ weights.size) :
    ∑ i ∈ Finset.range (weights.modify pad (· + weight)).size,
        (weights.modify pad (· + weight)).getD i 0 * message.getD i 0
      = ∑ i ∈ Finset.range weights.size, weights.getD i 0 * message.getD i 0
        + weight * message.getD pad 0 := by
  by_cases hpad : pad < weights.size
  · have hmem : pad ∈ Finset.range weights.size := Finset.mem_range.mpr hpad
    rw [Array.size_modify, ← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
    have hrest : ∀ i ∈ (Finset.range weights.size).erase pad,
        (weights.modify pad (· + weight)).getD i 0 * message.getD i 0
          = weights.getD i 0 * message.getD i 0 := by
      intro i hi
      have hne : pad ≠ i := fun h => Finset.ne_of_mem_erase hi h.symm
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_modify, hne]
    have hat : (weights.modify pad (· + weight)).getD pad 0 = weights.getD pad 0 + weight := by
      simp [Array.getD_eq_getD_getElem?, Array.getElem_modify, hpad]
    rw [Finset.sum_congr rfl hrest, hat]
    ring
  · have hsame : weights.modify pad (· + weight) = weights := by
      apply Array.ext
      · simp
      · intro i h₁ h₂
        have hne : pad ≠ i := by omega
        simp [Array.getElem_modify, hne]
    have hzero : message.getD pad 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
    rw [hsame, hzero, mul_zero, add_zero]

/-- The step that adds a mix to the weights. -/
private def mixStep (start : ℕ) (weights : Array F128) (extended : Array F128) (mix : Mix) :
    Array F128 :=
  if start ≤ mix.position then
    extended.modify mix.pad (· + mix.scale * weights.getD (mix.position - start) 0)
  else extended

/-- A mix does not change the number of weights. -/
private theorem size_mixStep (start : ℕ) (weights extended : Array F128) (mix : Mix) :
    (mixStep start weights extended mix).size = extended.size := by
  unfold mixStep
  split <;> simp

/-- Mixes do not change the number of weights. -/
private theorem size_foldl_mixStep (start : ℕ) (weights : Array F128) (mixes : List Mix)
    (extended : Array F128) :
    (mixes.foldl (mixStep start weights) extended).size = extended.size := by
  induction mixes generalizing extended with
  | nil => rfl
  | cons mix mixes ih => rw [List.foldl_cons, ih, size_mixStep]

/-- Each mix of a data word adds the word's weight, times the scale, at the word's pad. -/
private theorem sum_foldl_mixStep (start : ℕ) (weights : Array F128) (mixes : List Mix)
    (extended : Array F128) (message : List F128) (hlength : message.length ≤ extended.size) :
    ∑ i ∈ Finset.range (mixes.foldl (mixStep start weights) extended).size,
        (mixes.foldl (mixStep start weights) extended).getD i 0 * message.getD i 0
      = ∑ i ∈ Finset.range extended.size, extended.getD i 0 * message.getD i 0
        + (mixes.map fun mix =>
          if start ≤ mix.position then
            mix.scale * weights.getD (mix.position - start) 0 * message.getD mix.pad 0
          else 0).sum := by
  induction mixes generalizing extended with
  | nil => simp
  | cons mix mixes ih =>
    have hstep : message.length ≤ (mixStep start weights extended mix).size := by
      rw [size_mixStep]
      exact hlength
    rw [List.foldl_cons, ih _ hstep, List.map_cons, List.sum_cons, ← add_assoc, add_left_inj]
    unfold mixStep
    split
    · rw [sum_modify _ _ _ _ hlength]
    · rw [add_zero]

/-- The sum, over the data words, of a weight times what the mixes add to the word that the
mask hides there, is the sum over the mixes of data words of the weight of the word, times the
scale, times the pad. -/
private theorem sum_mixes (start : ℕ) (weights : Array F128) (mixes : List Mix)
    (message : List F128) :
    ∑ i ∈ Finset.range weights.size,
        weights.getD i 0 * (mixes.map fun mix =>
          if mix.position = start + i then mix.scale * message.getD mix.pad 0 else 0).sum
      = (mixes.map fun mix =>
          if start ≤ mix.position then
            mix.scale * weights.getD (mix.position - start) 0 * message.getD mix.pad 0
          else 0).sum := by
  induction mixes with
  | nil => simp
  | cons mix mixes ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, ih]
    rw [add_left_inj]
    by_cases hstart : start ≤ mix.position
    · rw [ite_eq_left hstart]
      have hite : ∀ i ∈ Finset.range weights.size,
          weights.getD i 0
              * (if mix.position = start + i then mix.scale * message.getD mix.pad 0 else 0)
            = if mix.position - start = i then
                mix.scale * weights.getD i 0 * message.getD mix.pad 0
              else 0 := by
        intro i _
        by_cases hi : mix.position = start + i
        · rw [ite_eq_left hi, ite_eq_left (by omega)]
          ring
        · rw [ite_eq_right hi, ite_eq_right (by omega), mul_zero]
      rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq]
      split
      · rfl
      · rename_i hout
        have hsize : weights.size ≤ mix.position - start := by
          simpa using hout
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hsize, Option.getD_none]
        ring
    · rw [ite_eq_right hstart]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [ite_eq_right (by omega), mul_zero]

/-- The weights before any mix open the words at the data words' places. -/
private theorem sum_placed (start : ℕ) (weights : Array F128) (message : List F128) :
    ∑ i ∈ Finset.range (Array.replicate start (0 : F128) ++ weights).size,
        (Array.replicate start (0 : F128) ++ weights).getD i 0 * message.getD i 0
      = ∑ i ∈ Finset.range weights.size, weights.getD i 0 * message.getD (start + i) 0 := by
  rw [Array.size_append, Array.size_replicate, Finset.sum_range_add]
  have hzero : ∑ i ∈ Finset.range start,
      (Array.replicate start (0 : F128) ++ weights).getD i 0 * message.getD i 0 = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hlt : i < start := Finset.mem_range.mp hi
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_append, hlt]
  rw [hzero, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_append]

/-- The spread weights are as many as the words before the data words and the weights. -/
theorem size_spreadWeights (mul : F128 → F128 → F128) (layout : Layout) (weights : Array F128)
    (mixes : List Mix) :
    (spreadWeights mul layout weights mixes).size
      = layout.words - layout.active + weights.size := by
  have h : ∀ (extended : Array F128),
      (mixes.foldl
        (fun extended mix =>
          if layout.words - layout.active ≤ mix.position then
            extended.modify mix.pad
              (· + mul mix.scale (weights.getD (mix.position - (layout.words - layout.active)) 0))
          else extended) extended).size = extended.size := by
    induction mixes with
    | nil => intro extended; rfl
    | cons mix mixes ih =>
      intro extended
      rw [List.foldl_cons, ih]
      split <;> simp
  rw [spreadWeights, h]
  simp

/-- **The spread weights open what the mask hides.** For weights of the data words and any
mixes, the sum of a message with the spread weights is the sum, with the weights, of the data
words that the message hides. The message is no longer than the spread weights. -/
theorem dot_spreadWeights (layout : Layout) (weights : Array F128) (mixes : List Mix)
    (message : List F128)
    (hlength : message.length ≤ layout.words - layout.active + weights.size) :
    dot (· * ·) (spreadWeights (· * ·) layout weights mixes).toList message
      = dot (· * ·) weights.toList
        ((List.range weights.size).map (unmask layout mixes message)) := by
  have hspread : spreadWeights (· * ·) layout weights mixes
      = mixes.foldl (mixStep (layout.words - layout.active) weights)
        (Array.replicate (layout.words - layout.active) 0 ++ weights) := rfl
  have hplaced : message.length
      ≤ (Array.replicate (layout.words - layout.active) (0 : F128) ++ weights).size := by
    simpa using hlength
  have hleft : ∀ (extended : Array F128) (i : ℕ),
      extended.toList.getD i 0 = extended.getD i 0 := by
    intro extended i
    simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  have hspreadAt := hleft (spreadWeights (· * ·) layout weights mixes)
  have hweightsAt := hleft weights
  have hright : ∀ i ∈ Finset.range weights.size,
      weights.getD i 0
          * ((List.range weights.size).map (unmask layout mixes message)).getD i 0
        = weights.getD i 0 * message.getD (layout.words - layout.active + i) 0
          + weights.getD i 0 * (mixes.map fun mix =>
            if mix.position = layout.words - layout.active + i then
              mix.scale * message.getD mix.pad 0
            else 0).sum := by
    intro i hi
    have hlt : i < weights.size := Finset.mem_range.mp hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt,
      Option.map_some, Option.getD_some, unmask, mul_add]
  rw [dot_eq_sum, dot_eq_sum, Array.length_toList, Array.length_toList]
  simp only [hspreadAt, hweightsAt]
  rw [Finset.sum_congr rfl hright, Finset.sum_add_distrib, hspread,
    sum_foldl_mixStep _ _ _ _ _ hplaced, sum_placed, sum_mixes]

/-- **The extended weights are one for each word of the committed message.** So the opening need
not check their number, where the Rust does. -/
theorem size_extend {mul : F128 → F128 → F128} {layout : Layout} {blocks : ℕ → Block}
    {attempts : ℕ} {weights extended : Array F128}
    (h : extend mul layout blocks attempts weights = .ok extended) :
    extended.size = layout.words := by
  unfold extend at h
  split at h
  · exact absurd h (by simp)
  · rename_i htakes
    cases hvisit : visit layout blocks attempts with
    | error failure =>
      rw [hvisit] at h
      exact absurd h (by simp)
    | ok mixes =>
      rw [hvisit] at h
      have hwords : ¬ layout.words < layout.active := by
        intro hlt
        unfold visit at hvisit
        rw [ite_eq_left hlt] at hvisit
        exact absurd hvisit (by simp)
      have hsize : ¬ weights.size < layout.active := fun hlt => htakes (Or.inl hlt)
      simp only [Except.ok.injEq] at h
      rw [← h, size_spreadWeights, Array.size_extract]
      omega

/-- **The extended weights open what the mask hides**, for every message of as many words as
the layout has, and every mixer's stream. If the weights of a claim extend, the sum of the
message with the extended weights is the sum, with the claim's weights, of the data words that
the message hides (`unmask`), for the mixes of the layout. -/
theorem dot_extend {layout : Layout} {blocks : ℕ → Block} {attempts : ℕ}
    {weights extended : Array F128}
    (h : extend (· * ·) layout blocks attempts weights = .ok extended) (message : List F128)
    (hlength : message.length = layout.words) :
    ∃ mixes, visit layout blocks attempts = .ok mixes
      ∧ dot (· * ·) extended.toList message
        = dot (· * ·) weights.toList
          ((List.range layout.active).map (unmask layout mixes message)) := by
  unfold extend at h
  split at h
  · exact absurd h (by simp)
  · rename_i htakes
    cases hvisit : visit layout blocks attempts with
    | error failure =>
      rw [hvisit] at h
      exact absurd h (by simp)
    | ok mixes =>
      rw [hvisit] at h
      have hwords : ¬ layout.words < layout.active := by
        intro hlt
        unfold visit at hvisit
        rw [ite_eq_left hlt] at hvisit
        exact absurd hvisit (by simp)
      have hsize : ¬ weights.size < layout.active := fun hlt => htakes (Or.inl hlt)
      have hdata : (weights.extract 0 layout.active).size = layout.active := by
        rw [Array.size_extract]
        omega
      simp only [Except.ok.injEq] at h
      refine ⟨mixes, rfl, ?_⟩
      rw [← h, dot_spreadWeights _ _ _ _ (by rw [hdata]; omega), hdata]
      -- The claim's weights past the data words meet no word, so they do not count.
      have htake : (weights.extract 0 layout.active).toList
          = weights.toList.take layout.active := by
        simp [Array.toList_extract]
      rw [htake, dot_take_left (by simp)]

end Mask

/-- The mask of a policy (`mask_layout`): the data words of the key in the committed message,
blocks of as many lanes as the folds leave words to a block, and 2,048 pads. -/
def Policy.maskLayout (p : Policy) : Mask.Layout where
  active := p.dataWords
  words := 2 ^ p.packedLog
  finalLanes := 2 ^ (p.packedLog - p.finalLog)
  pads := 2048

/-- **A policy that key generation builds has room for its pads**: its committed message has the
data words and 2,048 words more at least. So the mask of such a policy never has more data
words than words, which the Rust takes for granted when it extends weights. -/
theorem Policy.dataWords_add_le_of_new? {logWords firstRate secondRate queryWork secondFoldLog
    dataWords : ℕ} {slackLogs : Option Slacks} {p : Policy}
    (h : Policy.new? logWords firstRate secondRate queryWork secondFoldLog dataWords slackLogs
      = some p) :
    p.maskLayout.active + p.maskLayout.pads ≤ p.maskLayout.words := by
  unfold Policy.new? at h
  dsimp only at h
  split at h
  · rw [Option.some.injEq] at h
    rw [← h]
    show dataWords + 2048 ≤ 2 ^ max logWords (arity (dataWords + 2048))
    calc dataWords + 2048 ≤ 2 ^ arity (dataWords + 2048) := le_two_pow_arity _
      _ ≤ 2 ^ max logWords (arity (dataWords + 2048)) :=
        Nat.pow_le_pow_right (by decide) (le_max_right _ _)
  · exact absurd h (by simp)

/-- **The policy of a key has room for its pads**: a policy that is read from a frame is one that
key generation builds. -/
theorem Policy.dataWords_add_le_of_ofFrame? {logWords dataWords : ℕ} {frame : Vector UInt8 6}
    {p : Policy} (h : Policy.ofFrame? logWords dataWords frame = some p) :
    p.maskLayout.active + p.maskLayout.pads ≤ p.maskLayout.words := by
  unfold Policy.ofFrame? at h
  dsimp only at h
  rw [Option.filter_eq_some_iff] at h
  exact Policy.dataWords_add_le_of_new? h.1

/-- A policy that key generation builds is for the number of data words that it was built
with. -/
theorem Policy.dataWords_of_new? {logWords firstRate secondRate queryWork secondFoldLog
    dataWords : ℕ} {slackLogs : Option Slacks} {p : Policy}
    (h : Policy.new? logWords firstRate secondRate queryWork secondFoldLog dataWords slackLogs
      = some p) :
    p.dataWords = dataWords := by
  unfold Policy.new? at h
  dsimp only at h
  split at h
  · rw [Option.some.injEq] at h
    rw [← h]
  · exact absurd h (by simp)

/-- **A policy that is read from a frame is for the number of data words that it was read
with.** So the mask of a key's policy has an active word for each word of the key's witness and
its masks, which is the number of weights that a packed claim for the key has. -/
theorem Policy.dataWords_of_ofFrame? {logWords dataWords : ℕ} {frame : Vector UInt8 6}
    {p : Policy} (h : Policy.ofFrame? logWords dataWords frame = some p) :
    p.dataWords = dataWords := by
  unfold Policy.ofFrame? at h
  dsimp only at h
  rw [Option.filter_eq_some_iff] at h
  exact Policy.dataWords_of_new? h.1

/-- **The stream of the verifier's mixer**: what BLAKE3's key derivation gives a seed under the
context string `Halo2 BEEP compact mixer v1`, by its blocks of 64 bytes (`Layout::visit`). The
oracles of `PQZcash/Hinoki/Blake3.lean` do not model this stream. -/
def blake3Mixer (seed : Digest) : ℕ → Block :=
  let root :=
    (Hash.Blake3.Mode.deriveKey "Halo2 BEEP compact mixer v1".toUTF8.toList).root seed.toList
  fun index => root.outputBlock index

namespace Mask

/-! ## Small cases

The mixer on a layout of 32 words with 8 pads, against a stream of fixed bytes, which the kernel
checks, and on the two layouts of the Rust's unit tests, with BLAKE3's stream, which `#guard`
evaluates when this file is built. -/

/-- A stream for the tests: byte `n` of it is `31 * n + 7` modulo 256. -/
def testBlocks (index : ℕ) : Block :=
  Vector.ofFn fun i : Fin 64 => UInt8.ofNat (31 * (64 * index + i.val) + 7)

/-- A stream for the tests whose bytes 8 to 23 are zero, and every other byte 7: the first read
for the first scale is zero. -/
def testZeroScale (index : ℕ) : Block :=
  Vector.ofFn fun i : Fin 64 => if index = 0 ∧ 8 ≤ i.val ∧ i.val < 24 then 0 else 7

/-- A layout for the tests: 32 words, of which the last 6 hold data, in blocks of 4 lanes, with
8 pads. The first data word is word 26, so the first mixed block starts at word 24. -/
def testLayout : Layout := { active := 6, words := 32, finalLanes := 4, pads := 8 }

/-- Whether the mixes of a layout are what the Rust's unit tests ask of them
(`reweights_the_opening_and_assigns_distinct_unrevealed_pads`): no pad is in the lane of its
word, no scale is zero, and no two words of a lane have the same pad. -/
def distinctUnrevealed (layout : Layout) (mixes : List Mix) : Bool :=
  mixes.all (fun mix =>
      mix.pad % layout.finalLanes != mix.position % layout.finalLanes && mix.scale != 0
        && mix.pad < layout.pads)
    && (List.range layout.finalLanes).all fun lane =>
      ((mixes.filter (·.position % layout.finalLanes == lane)).map (·.pad)).Nodup

/-- The words from the first mixed block on are mixed, lane by lane and once each: the 8 words
from word 24 on. The pads are distinct in each lane and lie in other lanes, and the scales are
not zero. -/
example :
    (match visit testLayout testBlocks 2 with
      | .ok mixes =>
        mixes.map (·.position) == [24, 28, 25, 29, 26, 30, 27, 31]
          && distinctUnrevealed testLayout mixes
      | .error _ => false) = true := by
  decide +kernel

/-- What the Rust refuses, each on a layout that the other two tests take. A layout of no word
and no pad with a data word has more data words than words. With 12 data words in 16 words, the
first mixed block starts at word 4, among the 8 pads, though a lane has only 3 words to mix.
With 30 data words in 64 words, the first mixed block starts at word 32, past the pads, and a
lane has 8 words to mix where 6 pads are in the other lanes. -/
example :
    visit { active := 1, words := 0, finalLanes := 1, pads := 0 } testBlocks 2 = .error .refused
      ∧ visit { testLayout with words := 16, active := 12 } testBlocks 2 = .error .refused
      ∧ visit { testLayout with words := 64, active := 30 } testBlocks 2 = .error .refused := by
  decide +kernel

/-- A scale that is zero is read again. Against a stream whose first 16 bytes for a scale are
zero, one attempt meets the bound, and two give the scale of bytes of 7, as do three. -/
example :
    visit testLayout testZeroScale 1 = .error .bound
      ∧ (match visit testLayout testZeroScale 2 with
        | .ok mixes =>
          (mixes.head?.map (·.scale)) == some (Bitz.fieldOfBytes (List.replicate 16 7))
        | .error _ => false) = true
      ∧ visit testLayout testZeroScale 3 = visit testLayout testZeroScale 2 := by
  decide +kernel

/-- Weights for the tests: one for each of `count` data words. -/
def testWeights (count : ℕ) : Array F128 :=
  (Array.range count).map fun k => fieldOfNat (3 * k + 5)

/-- The Rust refuses fewer weights than data words, and weights past the data words that are not
zero. It takes weights past them that are zero, and extends to the same. -/
example :
    extend F128.mulFast testLayout testBlocks 2 (testWeights 5) = .error .refused
      ∧ extend F128.mulFast testLayout testBlocks 2 (testWeights 7) = .error .refused
      ∧ extend F128.mulFast testLayout testBlocks 2 (testWeights 6 ++ #[0, 0])
        = extend F128.mulFast testLayout testBlocks 2 (testWeights 6) := by
  decide +kernel

/-- The extended weights on the small layout: one for each word, the weights of the claim at the
six data words, no weight at the words between the pads and the data words, and what
`dot_extend` says of a message with fixed words. -/
example :
    (match extend F128.mulFast testLayout testBlocks 2 (testWeights 6),
        visit testLayout testBlocks 2 with
      | .ok extended, .ok mixes =>
        let message := (List.range 32).map fun k => fieldOfNat (7 * k + 11)
        extended.size == 32 && extended.extract 26 32 == testWeights 6
          && (extended.extract 8 26).all (· == 0)
          && dot F128.mulFast extended.toList message
            == dot F128.mulFast (testWeights 6).toList
              ((List.range 6).map (unmask testLayout mixes message))
      | _, _ => false) = true := by
  decide +kernel

/-- The mask of the policy of the Recovery key: 30,231 data words in `2 ^ 15` words, blocks of
`2 ^ 7` lanes, and 2,048 pads. -/
example :
    (Policy.new? 15 6 8 18 3 30231 (some { first := 14, second := 10 })).map (·.maskLayout)
      = some { active := 30231, words := 32768, finalLanes := 128, pads := 2048 } := by
  decide +kernel

/-- A seed for the tests: 32 bytes of one value. -/
def testSeed (byte : UInt8) : Digest := Vector.replicate 32 byte

/-- The mixer seed of the recorded Recovery proof (`Fixtures/Recovery/Honest/Fixture.lean`). -/
def recordedSeed : Digest :=
  #v[0xc8, 0xcf, 0xd9, 0xf5, 0x81, 0x1e, 0x5e, 0x35, 0x4a, 0xa9, 0x70, 0xc4, 0x1f, 0x8c, 0xed,
    0xf0, 0xe4, 0xee, 0x5f, 0x4e, 0x68, 0x95, 0x58, 0x39, 0xb8, 0xac, 0x5c, 0x99, 0x9c, 0x80,
    0xed, 0x57]

-- A known answer for the verifier's mixer: the first 16 bytes that the Rust read of the stream
-- of that seed, as the fixture records them. They fix the context string of the stream.
#guard ((blake3Mixer recordedSeed 0).toList.take 16)
  == [0x5a, 0x82, 0x15, 0xd9, 0xe1, 0xd1, 0xd5, 0xba, 0x06, 0x13, 0x41, 0xab, 0xc3, 0x50, 0x32,
    0x8f]

-- The layout and the seed of the Rust's first unit test,
-- `reweights_the_opening_and_assigns_distinct_unrevealed_pads`, with BLAKE3's stream: every word
-- from word 2,560 on is mixed, 5,632 of them, and the pads are distinct in each lane, lie in
-- other lanes, and have scales that are not zero.
#guard (match visit { active := 5500, words := 8192, finalLanes := 256, pads := 2048 }
    (blake3Mixer (testSeed 42)) 2 with
  | .ok mixes =>
    mixes.length == 5632
      && distinctUnrevealed { active := 5500, words := 8192, finalLanes := 256, pads := 2048 } mixes
  | .error _ => false)

-- The layout and the seed of the Rust's second, `mixes_every_word_of_the_first_occupied_block`:
-- the first data word, word 2,431, is the last of its block, and every word from word 2,304 on
-- is mixed once.
#guard (match visit { active := 5761, words := 8192, finalLanes := 128, pads := 2048 }
    (blake3Mixer (testSeed 7)) 2 with
  | .ok mixes =>
    (mixes.map (·.position)).mergeSort == List.range' 2304 (8192 - 2304)
  | .error _ => false)

end Mask

end PQZcash.Hinoki.Beep
