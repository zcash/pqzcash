module

public import PQZcash.Hinoki.Soundness.Beep
public import PQZcash.Hinoki.Soundness.RingSwitch.Packing

@[expose] public section

/-!
# From the opening's claim to the ring switch's

The opening and the ring switch state the packed claim of two different lists of words. This
file says which words of the one are the words of the other, and proves that the two claims are
the same.

## The two claims

The commitment holds a message of `2 ^ packedLog` words: the committed message. The opening's
claim is about all of it: the sum of its words with the claim's weights extended to the compact
mask is the target (`Beep.HoldsOf`). The ring switch's claim is about the data: the sum of the
data words with the claim's own weights is the target (`RingSwitch.Packing.PackedHolds`).

## Which words the data are

The data words are the last `dataWords` places of the committed message, and the pads of the
mask are its first 2,048. A place holds its data word plus its pad times a scale, and the mixer
of the proof's seed says which pad and which scale (`Mask.visit`). `dataAt scales` takes the mask
off, read within `scales` reads for a scale: its word `k` is the committed word at the place
`2 ^ packedLog - dataWords + k`, plus that place's pad times its scale (`Mask.unmask`,
`wordOf_dataAt`). The field has characteristic two,
so adding the scaled pad again takes it away.

The weight `k` of the claim goes with the data word `k`. So `dataAt` is the message that the
ring switch's lemma reads: its first `witnessWords` words hold the bits of the witness, 128 to a
word (`RingSwitch.Packing.bitsOf`), and the words after those are the masks
(`RingSwitch.Packing.masksOf`). A word past the data reads as zero (`wordOf_dataAt_of_le`), and
the claim has no weight for one.

## What is proved, and what is not

Proved: for the weights that the verifier extends within any limit on the reads of a scale, and
every committed message of `2 ^ packedLog` words, the ring switch's claim holds of the data, with
the mask read within the same limit, exactly if the opening's claim holds of the committed
message (`packedHolds_iff_holdsOfAt`). It is `Mask.dot_extend`. `mixesOf`, `dataOf` and
`packedHolds_iff_holdsOf` are the same at the model's limit, which the honest prover's lemmas
use.

Not proved: that the data words are what an honest prover committed to. Nothing here is about
the prover's mask.
-/

namespace PQZcash.Hinoki.Beep.Join

open CompPoly PQZcash.Fields BF128Ghash
open PQZcash.Hinoki.Merkle
open RingSwitch (PackedClaim)
open RingSwitch.Packing (PackedHolds wordOf)

/-! ## The extended weights -/

/-- **The weights of a claim, extended to the committed message**, as the verifier extends them:
with the mixer of the claim's seed, within `scales` reads for a scale. The list is empty if the
weights do not extend, and then the opening is refused. -/
def extendedOf (scales : ℕ) (p : Policy) (claim : PackedClaim) : List F128 :=
  match Mask.extend (· * ·) p.maskLayout (blake3Mixer claim.mixerSeed) scales
      claim.weights with
  | .ok extended => extended.toList
  | .error _ => []

/-- The extended weights are the ones that the stage extended. -/
theorem extendedOf_eq {scales : ℕ} {p : Policy} {claim : PackedClaim} {extended : Array F128}
    (h : Mask.extend (· * ·) p.maskLayout (blake3Mixer claim.mixerSeed) scales
      claim.weights = .ok extended) :
    extendedOf scales p claim = extended.toList := by
  rw [extendedOf, h]

/-- Weights that extend have a weight for each word of the committed message. -/
theorem length_toList_of_extend {scales : ℕ} {p : Policy} {claim : PackedClaim}
    {extended : Array F128}
    (h : Mask.extend (· * ·) p.maskLayout (blake3Mixer claim.mixerSeed) scales
      claim.weights = .ok extended) :
    extended.toList.length = 2 ^ p.packedLog := by
  rw [Array.length_toList, Mask.size_extend h]
  rfl

/-! ## The data words -/

/-- **The mixes of a policy's mask**, for the seed of a proof's mixer and within `scales` reads
for a scale: for each mixed place of the committed message, its pad and the scale of the pad.
There is none if the layout is refused, and then the opening is. -/
def mixesAt (scales : ℕ) (p : Policy) (seed : Digest) : List Mask.Mix :=
  match Mask.visit p.maskLayout (blake3Mixer seed) scales with
  | .ok mixes => mixes
  | .error _ => []

/-- **The mixes of a policy's mask within the model's bound on a scale**, `mixesAt` at
`bounds.scales`: what the honest prover's lemmas (`PQZcash/Hinoki/Complete/`) read the mask
with. -/
def mixesOf (p : Policy) (seed : Digest) : List Mask.Mix :=
  match Mask.visit p.maskLayout (blake3Mixer seed) bounds.scales with
  | .ok mixes => mixes
  | .error _ => []

/-- **The data words that a committed message hides**, for the seed of the proof's mixer, with
the mask read within `scales` reads for a scale: for each of the policy's data words, the
committed word at its place plus that place's pad times its scale (`Mask.unmask`). These are
the words that the ring switch's claim is about. -/
def dataAt (scales : ℕ) (p : Policy) (seed : Digest) (full : List F128) : List F128 :=
  (List.range p.dataWords).map (Mask.unmask p.maskLayout (mixesAt scales p seed) full)

/-- **The data words within the model's bound on a scale**, `dataAt` at `bounds.scales`: what
the honest prover's lemmas read. -/
def dataOf (p : Policy) (seed : Digest) (full : List F128) : List F128 :=
  (List.range p.dataWords).map (Mask.unmask p.maskLayout (mixesOf p seed) full)

/-- There is a data word for each data word of the policy. -/
theorem length_dataAt (scales : ℕ) (p : Policy) (seed : Digest) (full : List F128) :
    (dataAt scales p seed full).length = p.dataWords := by
  rw [dataAt, List.length_map, List.length_range]

/-- There is a data word for each data word of the policy, within the model's bound. -/
theorem length_dataOf (p : Policy) (seed : Digest) (full : List F128) :
    (dataOf p seed full).length = p.dataWords :=
  length_dataAt bounds.scales p seed full

/-- **Which word the ring switch reads at `k`**: the committed word at the place
`2 ^ packedLog - dataWords + k`, plus the pad of that place times its scale. -/
theorem wordOf_dataAt (scales : ℕ) (p : Policy) (seed : Digest) (full : List F128) {k : ℕ}
    (hk : k < p.dataWords) :
    wordOf (dataAt scales p seed full) k
      = full.getD (2 ^ p.packedLog - p.dataWords + k) 0
        + ((mixesAt scales p seed).map fun mix =>
            if mix.position = 2 ^ p.packedLog - p.dataWords + k then
              mix.scale * full.getD mix.pad 0
            else 0).sum := by
  rw [wordOf, dataAt, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  rfl

/-- Past the data words the ring switch reads zero. -/
theorem wordOf_dataAt_of_le (scales : ℕ) (p : Policy) (seed : Digest) (full : List F128)
    {k : ℕ} (hk : p.dataWords ≤ k) : wordOf (dataAt scales p seed full) k = 0 := by
  rw [wordOf, List.getD_eq_getElem?_getD,
    List.getElem?_eq_none (by rw [length_dataAt]; exact hk)]
  rfl

/-! ## The step -/

/-- **The ring switch's claim holds of the data exactly if the opening's claim holds of the
committed message**, for the weights that the verifier extended within `scales` reads for a
scale, the mask read within the same, and every committed message of `2 ^ packedLog` words. -/
theorem packedHolds_iff_holdsOfAt {scales : ℕ} {p : Policy} {claim : PackedClaim}
    {extended : Array F128}
    (hextend : Mask.extend (· * ·) p.maskLayout (blake3Mixer claim.mixerSeed) scales
      claim.weights = .ok extended)
    {full : List F128} (hlength : full.length = 2 ^ p.packedLog) :
    PackedHolds claim.weights claim.target (dataAt scales p claim.mixerSeed full)
      ↔ HoldsOf extended.toList claim.target full := by
  obtain ⟨mixes, hvisit, hdot⟩ := Mask.dot_extend hextend full hlength
  have hmixes : mixesAt scales p claim.mixerSeed = mixes := by rw [mixesAt, hvisit]
  rw [PackedHolds, HoldsOf, dataAt, hmixes, hdot]
  rfl

/-- **The ring switch's claim holds of the data exactly if the opening's claim holds of the
committed message**, within the model's bound on a scale. -/
theorem packedHolds_iff_holdsOf {p : Policy} {claim : PackedClaim} {extended : Array F128}
    (hextend : Mask.extend (· * ·) p.maskLayout (blake3Mixer claim.mixerSeed) bounds.scales
      claim.weights = .ok extended)
    {full : List F128} (hlength : full.length = 2 ^ p.packedLog) :
    PackedHolds claim.weights claim.target (dataOf p claim.mixerSeed full)
      ↔ HoldsOf extended.toList claim.target full :=
  packedHolds_iff_holdsOfAt hextend hlength

end PQZcash.Hinoki.Beep.Join
