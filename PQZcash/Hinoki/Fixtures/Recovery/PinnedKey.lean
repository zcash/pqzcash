module

public import PQZcash.Hinoki.Proof
public import PQZcash.Hinoki.Relation

@[expose] public section

/-!
# The pinned Recovery key

The Recovery fixtures are runs of the verifier on one key: the key of orchard's IronwoodJoinSplit
recovery circuit. Orchard pins that key by its digest, and refuses to build a key with another
one. This file names the digest, so that each fixture can state which key it is a run of.

It also gives what the fixtures need of the key itself, which is too large to commit: the shape
that it fixes for a proof, and what it declares of its public inputs. The key check,
`PQZcash/Hinoki/Fixtures/KeyCheck.lean`, reads the key and compares these with what the key
gives. CI runs it on the key that it generates.
-/

namespace PQZcash.Hinoki.Fixtures.Recovery

/-- The digest of the Recovery key, in hexadecimal: the 32 bytes of orchard's
`src/circuit_data/circuit_description_ironwood_recovery`.
`scripts/regenerate-fingerprint-fixtures.sh` compares this with that file at the pinned orchard
commit. -/
def pinnedKeyDigest : String := "9abdc15cb863e504b115b0e4d3e11c28215cfd1b1af0487190c83535b132cd79"

/-- **What the Recovery key fixes of the layout of a proof**: 22 rounds of the bit sumcheck, a
Pallas stream of 4,264 bytes, a BitZ reduction stream of 11,306, and an opening stream of 21,904
bytes and from 92 to 811 Merkle hashes. halo2's `from_bytes` refuses a proof of another shape. It
is `Key.proofShape?` of the key, which the key check compares. -/
def proofShape : ProofShape where
  rounds := 22
  pallas := 4264
  reduction := 11306
  opening := { fixed := 21904, minHashes := 92, maxHashes := 811 }

/-- The number of instance columns of the Recovery circuit, which the key check compares with
the key's compiled circuit. -/
def instanceColumns : ℕ := 3

/-- What the Recovery key declares of its public inputs, which the key check compares with the
key's compiled circuit: a column of two integers of 128 bits and four field elements, a column of
two integers of 128 bits, and a column of one signed integer of 64 bits. -/
def instanceRule : Relation.InstanceRule :=
  .shape [[.unsigned 128, .unsigned 128, .field, .field, .field, .field],
    [.unsigned 128, .unsigned 128], [.signed 64]]

end PQZcash.Hinoki.Fixtures.Recovery
