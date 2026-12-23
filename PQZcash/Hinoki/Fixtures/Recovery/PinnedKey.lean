import Mathlib.Data.Nat.Notation

/-!
# The pinned Recovery key

The Recovery fixtures are runs of the verifier on one key: the key of orchard's IronwoodJoinSplit
recovery circuit. Orchard pins that key by its digest, and refuses to build a key with another
one. This file names the digest, so that each fixture can state which key it is a run of. It
also gives the two lengths that the key fixes in a proof, for the fixtures that decode one.
-/

namespace PQZcash.Hinoki.Fixtures.Recovery

/-- The digest of the Recovery key, in hexadecimal: the 32 bytes of orchard's
`src/circuit_data/circuit_description_ironwood_recovery`.
`scripts/regenerate-fingerprint-fixtures.sh` compares this with that file at the pinned orchard
commit. -/
def pinnedKeyDigest : String := "9abdc15cb863e504b115b0e4d3e11c28215cfd1b1af0487190c83535b132cd79"

/-- The length of the Pallas stream of a Recovery proof, in bytes. The key fixes it: halo2's
`from_bytes` refuses a proof whose Pallas stream has another length. Nothing in Lean derives it
from the key yet, so it is given here as orchard's stored Recovery proof has it, which the
verifier accepts. -/
def pallasLength : ℕ := 4264

/-- The length of the BitZ reduction stream of a Recovery proof, in bytes, which the key fixes
and which is given here in the same way. -/
def reductionLength : ℕ := 11306

end PQZcash.Hinoki.Fixtures.Recovery
