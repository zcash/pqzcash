module

public import PQZcash.Hinoki.Soundness.Join.Opening.Data

@[expose] public section

/-!
# The compact mask of the opening, for an honest prover

The opening's claim is about the whole committed message, and the ring switch's claim about the
data words that the compact mask hides in it (`PQZcash/Hinoki/Soundness/Join/Opening/Data.lean`).
An honest prover holds the data words, picks a pad for each of the first `pads` words, and commits
to the message that hides the data under the pads (`maskedOf`): the pads first, and at the place
of each data word the word plus, for each mix of that place, the mix's pad times its scale
(`Beep.Mask.visit`).

This file proves that the verifier takes the mask off that message and finds the data again
(`dataOf_honestMessage`), so that the ring switch's claim of the data gives the opening's claim
of the committed message (`holdsOf_honestMessage`). The claim that the opening takes is then the
one that the ring switch leaves, `RingSwitch.Packing.PackedHolds`, the same predicate as in the
soundness side's `Beep.Join.packedHolds_iff_holdsOf`.

## What is proved, and what is not

Both hold for every pad and every data words of the policy's number. `holdsOf_honestMessage`
takes that the claim's weights extend (`Beep.Mask.extend`), which the verifier tests of every
proof: it holds for the weights that the ring switch leaves if the mixer finds each scale within
the verifier's bound. Nothing here is about the hiding of the mask.
-/

namespace PQZcash.Hinoki.Complete.Opening

open PQZcash.Fields
open PQZcash.Hinoki.Beep PQZcash.Hinoki.Beep.Join
open RingSwitch (PackedClaim)
open RingSwitch.Packing (PackedHolds)

/-! ## The pads of the mixes -/

/-- Every entry of an array of positions is below `bound`. -/
def AllBelow (bound : ℕ) (a : Array ℕ) : Prop := ∀ k (hk : k < a.size), a[k] < bound

/-- Swapping two entries keeps every entry below the bound. -/
theorem allBelow_swapIfInBounds {bound : ℕ} {a : Array ℕ} (h : AllBelow bound a) (i j : ℕ) :
    AllBelow bound (a.swapIfInBounds i j) := by
  intro k hk
  rw [Array.getElem_swapIfInBounds]
  split_ifs <;> exact h _ _

/-- **The pads of a lane's mixes are among the pads that it may take.** -/
theorem pad_lt_of_laneMixes {blocks : ℕ → Block} {attempts bound : ℕ} :
    ∀ (positions : List ℕ) (taken : ℕ) (available : Array ℕ) (cursor : Mask.Cursor)
      (mixed : Mask.Mixed), AllBelow bound available →
      Mask.laneMixes blocks attempts positions taken available cursor = .ok mixed →
      ∀ mix ∈ mixed.mixes, mix.pad < bound
  | [], _, _, _, mixed, _, h => by
    simp only [Mask.laneMixes, Except.ok.injEq] at h
    subst h
    simp
  | position :: positions, taken, available, cursor, mixed, hbelow, h => by
    unfold Mask.laneMixes at h
    by_cases hsize : available.size ≤ taken
    · simp only [hsize, ↓reduceIte] at h
      exact absurd h (by simp)
    · simp only [hsize, ↓reduceIte] at h
      split at h
      · exact absurd h (by simp)
      · rename_i scaled _
        split at h
        · exact absurd h (by simp)
        · rename_i rest hrest
          simp only [Except.ok.injEq] at h
          subst h
          have hswapped := allBelow_swapIfInBounds hbelow taken
            (taken
              + CompPoly.Bytes.ofListLE (cursor.read blocks 8).bytes % (available.size - taken))
          intro mix hmix
          rcases List.mem_cons.mp hmix with rfl | hmix
          · have htaken : taken < (available.swapIfInBounds taken
                (taken + CompPoly.Bytes.ofListLE (cursor.read blocks 8).bytes
                  % (available.size - taken))).size := by
              rw [Array.size_swapIfInBounds]
              omega
            show (available.swapIfInBounds taken _).getD taken 0 < bound
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem htaken, Option.getD_some]
            exact hswapped taken htaken
          · exact pad_lt_of_laneMixes positions _ _ _ rest hswapped hrest mix hmix

/-- **The pads of the mixes of the lanes are pads.** -/
theorem pad_lt_of_lanesMixes {layout : Mask.Layout} {blocks : ℕ → Block} {attempts firstBlock : ℕ} :
    ∀ (lanes : List ℕ) (cursor : Mask.Cursor) (mixes : List Mask.Mix),
      Mask.lanesMixes layout blocks attempts firstBlock lanes cursor = .ok mixes →
      ∀ mix ∈ mixes, mix.pad < layout.pads
  | [], _, mixes, h => by
    simp only [Mask.lanesMixes, Except.ok.injEq] at h
    subst h
    simp
  | lane :: lanes, cursor, mixes, h => by
    simp only [Mask.lanesMixes] at h
    split at h
    · exact absurd h (by simp)
    · rename_i mixed hmixed
      split at h
      · exact absurd h (by simp)
      · rename_i rest hrest
        simp only [Except.ok.injEq] at h
        subst h
        have hbelow : AllBelow layout.pads
            ((List.range layout.pads).filter (· % layout.finalLanes != lane)).toArray := by
          intro k hk
          have hmem := Array.getElem_mem hk
          rw [List.mem_toArray, List.mem_filter, List.mem_range] at hmem
          exact hmem.1
        intro mix hmix
        rcases List.mem_append.mp hmix with hmix | hmix
        · exact pad_lt_of_laneMixes _ _ _ _ mixed hbelow hmixed mix hmix
        · exact pad_lt_of_lanesMixes lanes _ rest hrest mix hmix

/-- **What the mixes of a layout give**: every pad of a mix is a pad, the pads come before the
data words, and the data words are words of the message. -/
theorem of_visit {layout : Mask.Layout} {blocks : ℕ → Block} {attempts : ℕ} {mixes : List Mask.Mix}
    (h : Mask.visit layout blocks attempts = .ok mixes) :
    (∀ mix ∈ mixes, mix.pad < layout.pads) ∧ layout.pads ≤ layout.words - layout.active
      ∧ layout.active ≤ layout.words := by
  unfold Mask.visit at h
  by_cases hwords : layout.words < layout.active
  · simp only [hwords, ↓reduceIte] at h
    exact absurd h (by simp)
  by_cases hpads : layout.words - layout.active - (layout.words - layout.active) % layout.finalLanes
      < layout.pads
  · simp only [hwords, hpads, ↓reduceIte] at h
    exact absurd h (by simp)
  · simp only [hwords, hpads, ↓reduceIte] at h
    refine ⟨pad_lt_of_lanesMixes _ _ mixes h, ?_, by omega⟩
    have := Nat.mod_le (layout.words - layout.active) layout.finalLanes
    omega

/-! ## The honest prover's message -/

/-- **The message that hides the data words**, as an honest prover commits to it, for the mixes
of the layout and a pad for each pad word: the pad at each of the first `pads` words, and at the
place of data word `k` the word plus, for each mix of that place, the mix's pad times its scale.
The words between the pads and the data are zero. -/
def maskedOf (layout : Mask.Layout) (mixes : List Mask.Mix) (pad : ℕ → F128) (data : List F128) :
    List F128 :=
  (List.range layout.words).map fun i =>
    if i < layout.pads then pad i
    else if layout.words - layout.active ≤ i then
      data.getD (i - (layout.words - layout.active)) 0
        + (mixes.map fun mix => if mix.position = i then mix.scale * pad mix.pad else 0).sum
    else 0

/-- The message that hides the data has a word for each word of the layout. -/
theorem length_maskedOf (layout : Mask.Layout) (mixes : List Mask.Mix) (pad : ℕ → F128)
    (data : List F128) : (maskedOf layout mixes pad data).length = layout.words := by
  rw [maskedOf, List.length_map, List.length_range]

/-- **Taking the mask off finds the data word again**, if the pads of the mixes are pads and the
pads come before the data words. -/
theorem unmask_maskedOf {layout : Mask.Layout} {mixes : List Mask.Mix}
    (hmix : ∀ mix ∈ mixes, mix.pad < layout.pads)
    (hroom : layout.pads ≤ layout.words - layout.active) (hwords : layout.active ≤ layout.words)
    (pad : ℕ → F128) (data : List F128) {k : ℕ} (hk : k < layout.active) :
    Mask.unmask layout mixes (maskedOf layout mixes pad data) k = data.getD k 0 := by
  have h2 : (2 : F128) = 0 := CharTwo.two_eq_zero
  have hat : ∀ i, i < layout.words → (maskedOf layout mixes pad data).getD i 0
      = if i < layout.pads then pad i
        else if layout.words - layout.active ≤ i then
          data.getD (i - (layout.words - layout.active)) 0
            + (mixes.map fun mix => if mix.position = i then mix.scale * pad mix.pad else 0).sum
        else 0 := fun i hi => by
    rw [maskedOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
    rfl
  have hpads : ∀ mix ∈ mixes, (maskedOf layout mixes pad data).getD mix.pad 0 = pad mix.pad :=
    fun mix hm => by
      rw [hat mix.pad (by have := hmix mix hm; omega), ite_eq_left (hmix mix hm)]
  have hsum : (mixes.map fun mix =>
        if mix.position = layout.words - layout.active + k then
          mix.scale * (maskedOf layout mixes pad data).getD mix.pad 0
        else 0)
      = mixes.map fun mix =>
        if mix.position = layout.words - layout.active + k then mix.scale * pad mix.pad else 0 :=
    List.map_congr_left fun mix hm => by rw [hpads mix hm]
  rw [Mask.unmask, hsum, hat _ (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    Nat.add_sub_cancel_left]
  linear_combination
    (mixes.map fun mix =>
      if mix.position = layout.words - layout.active + k then mix.scale * pad mix.pad
      else 0).sum * h2

/-- **The message that an honest prover commits to in the opening**, for the policy, the seed
of the mixer, a pad for each pad word, and the data words: the message that hides the data under
the pads, for the mixes of the verifier's mixer. -/
def honestMessage (p : Policy) (seed : Digest) (pad : ℕ → F128) (data : List F128) : List F128 :=
  maskedOf p.maskLayout (mixesOf p seed) pad data

/-- **The verifier finds the data words in an honest prover's message**, if the mixer's layout
is not refused and there are as many data words as the policy has. -/
theorem dataOf_honestMessage {p : Policy} {seed : Digest} {mixes : List Mask.Mix}
    (hvisit : Mask.visit p.maskLayout (blake3Mixer seed) bounds.scales = .ok mixes)
    (pad : ℕ → F128) {data : List F128} (hdata : data.length = p.dataWords) :
    dataOf p seed (honestMessage p seed pad data) = data := by
  have hmixes : mixesOf p seed = mixes := by rw [mixesOf, hvisit]
  obtain ⟨hmix, hroom, hwords⟩ := of_visit hvisit
  refine List.ext_getElem (by rw [length_dataOf, hdata]) fun k hk hk' => ?_
  simp only [dataOf, List.getElem_map, List.getElem_range, honestMessage, hmixes]
  rw [unmask_maskedOf hmix hroom hwords pad data (by rw [length_dataOf] at hk; exact hk),
    List.getD_eq_getElem _ _ hk']

/-- **The opening's claim holds of an honest prover's message.** If the claim's weights extend,
the ring switch's claim holds of the data words (`PackedHolds`), and there are as many data words
as the policy has, then the message that an honest prover commits to has `2 ^ packedLog` words,
and the opening's claim holds of it with the extended weights (`HoldsOf`), whatever the pads. -/
theorem holdsOf_honestMessage {p : Policy} {claim : PackedClaim} {extended : Array F128}
    (hextend : Mask.extend (· * ·) p.maskLayout (blake3Mixer claim.mixerSeed) bounds.scales
      claim.weights = .ok extended)
    (pad : ℕ → F128) {data : List F128} (hdata : data.length = p.dataWords)
    (hpacked : PackedHolds claim.weights claim.target data) :
    (honestMessage p claim.mixerSeed pad data).length = 2 ^ p.packedLog
      ∧ HoldsOf extended.toList claim.target (honestMessage p claim.mixerSeed pad data) := by
  have hlength : (honestMessage p claim.mixerSeed pad data).length = 2 ^ p.packedLog :=
    length_maskedOf _ _ _ _
  obtain ⟨mixes, hvisit, -⟩ := Mask.dot_extend hextend _ hlength
  refine ⟨hlength, (packedHolds_iff_holdsOf hextend hlength).mp ?_⟩
  rw [dataOf_honestMessage hvisit pad hdata]
  exact hpacked

end PQZcash.Hinoki.Complete.Opening
