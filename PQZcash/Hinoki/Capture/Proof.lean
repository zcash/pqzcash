import PQZcash.Hinoki.Capture.Replay
import PQZcash.Hinoki.Proof

/-!
# The proof of a capture, decoded

A capture carries the proof as the verifier read it. `Capture.proofDecodes` decodes it by the
layout of `PQZcash/Hinoki/Proof.lean`, and compares its parts with what the checks of
`PQZcash/Hinoki/Capture/Replay.lean` read from the proof at fixed offsets. So those readers and
the layout are compared on every captured proof. The readers stay as they are: the checks that use
them are stated for a capture alone, and decoding needs two lengths that a capture does not carry.

No check reads the rounds of the bit sumcheck yet. That a proof decodes shows that its bytes split
by the layout, and not that a round's coefficients are the ones that the verifier computes with.

The exporter decodes a proof with halo2's `from_bytes` before it runs the verifier, so a proof
that `from_bytes` refuses has no capture. Every capture's proof decodes, then, and the fixtures'
own tests change a proof to show what decoding refuses.
-/

namespace PQZcash.Hinoki

namespace Capture

/-- The shape of a proof for the key of a capture: a round of the bit sumcheck for each bit of an
address in the witness grid, and the lengths `pallas` and `reduction` of the Pallas stream and of
the BitZ reduction stream. A capture does not carry those two lengths, which the key derives from
the compiled circuit, so they are given. -/
def proofShape (c : Capture) (pallas reduction : ℕ) : ProofShape where
  rounds := c.key.logBits
  pallas := pallas
  reduction := reduction

/-- **The proof of a capture decodes**, for a key that fixes the lengths `pallas` and `reduction`
of its two streams. `Proof.decode?` accepts it, and its parts spell the proof again. The root, the
mixer seed, the binding values and the nonce are the ones that `bindsStatement` reads. The length
of the Pallas stream, its first field element if it has one, the first column of the bit sumcheck,
and the BitZ reduction stream are the ones that `pallasLength?`, `firstPallasElement?`,
`firstColumn?` and `reductionStream?` read. -/
def proofDecodes (c : Capture) (pallas reduction : ℕ) : Bool :=
  match Proof.decode? (c.proofShape pallas reduction) (unhex c.proof) with
  | some p =>
    p.encode == unhex c.proof
      && p.root.toList == c.root
      && p.mixerSeed.toList == c.mixerSeed
      && p.bindingValues.toList == c.bindingValues
      && p.nonce.toNat == c.nonce
      && c.pallasLength? == some p.pallas.length
      && (p.pallas.length < 32 || c.firstPallasElement? == some (leNat (p.pallas.take 32)))
      && c.firstColumn? == some p.bits.columns[0].toNat
      && c.reductionStream? == some p.reduction
  | none => false

end Capture

end PQZcash.Hinoki
