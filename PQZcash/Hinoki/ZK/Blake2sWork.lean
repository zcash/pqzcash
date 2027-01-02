module

public import PQZcash.Hinoki.ZK.Work
public import PQZcash.Hinoki.ZK.Blake2sTranscript

@[expose] public section

/-!
# The nonce search over BLAKE2s

The test of a nonce in `Transcript.checkWork`: a work hash is accepted if its first 8 bytes have
`bits` leading zeros (`blake2sWorkOk`).

* `blake2s_workAccept`: a uniform hash is accepted with probability `2 ^ -bits`.

The circuit's proof of work (`Transcript.checkCircuitWork`) hashes a sample in place of a digest
and tests 4 bytes. It is not in this file.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp CompPoly.DelimitedCodec
open scoped ENNReal

/-- The test of a work hash: `bits` leading zeros in its first 8 bytes. -/
def blake2sWorkOk (bits : ℕ) (answer : Block) : Bool :=
  decide (bits ≤ Transcript.leadingZeros 8 answer)

/-- A uniform work hash is accepted with probability `2 ^ -bits`. -/
theorem blake2s_workAccept {bits : ℕ} (hb : bits ≤ 64) :
    workAccept (blake2sWorkOk bits) = (2 ^ bits)⁻¹ := by
  rw [workAccept, ← Transcript.leadingZeros_prob (width := 8) (by norm_num) hb]
  congr 1
  ext b
  simp [blake2sWorkOk]

end PQZcash.Hinoki.ZK
