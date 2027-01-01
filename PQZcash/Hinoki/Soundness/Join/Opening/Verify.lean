module

public import PQZcash.Hinoki.Soundness.Join.Opening.Queries

@[expose] public section

/-!
# The message of a proof's bytes, by a log

The opening's step is about a message that is a function of a log and of the proof's root, seed
and binding evaluations (`messageOfLog`). This file gives the message with nothing left to
name: it is a function of the key, of a log and of the proof's bytes.

`messageOfBytes key log bytes` is the message of the proof that the bytes decode to, for the
key's policy: `messageOfLog` at the proof's root, seed and binding evaluations
(`messageOfBytes_eq`). Every step of it is computed: the committed message too, by a search
through every message of the length (`Beep.committed`), which is not a decoder that one could
run at a policy's sizes.

## What is proved, and what is not

Proved: that the message of the bytes is the message of the proof (`messageOfBytes_eq`).

Not proved here: the opening's step for an accepted `Key.verify`, with that message. Where the
log has to be split so that each set is fixed before its challenge, and the chance of each way
to go wrong, are the composition's. The sets of the exchange depend on the binding points, so
the log before a challenge has to hold the two queries that sample those, and nothing makes an
adversary ask them in that order.
-/

namespace PQZcash.Hinoki.Beep.Join

open CompPoly PQZcash.Fields BF128Ghash
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Merkle
open RingSwitch (PackedClaim)
open RingSwitch.Packing (PackedHolds)

/-! ## The message of a proof's bytes -/

/-- **The message of a proof's bytes, by a log**: the message of the opening for the key's policy
and the root, the seed and the binding evaluations of the proof that the bytes decode to, with the
mask read within `scales` reads for a scale. It is the empty list for a key with no policy and for
bytes that are not a proof. -/
def messageOfBytes (scales : ℕ) (key : Key) (log : blake3.Log)
    (bytes : List UInt8) : List F128 :=
  match key.policy?, key.decodeProof? bytes with
  | some policy, some proof =>
    messageOfLog scales policy log proof.root proof.mixerSeed proof.bindingValues
  | _, _ => []

/-- The message of a proof's bytes is the message of the proof, for the key's policy. -/
theorem messageOfBytes_eq {scales : ℕ} {key : Key} {policy : Policy}
    (hpolicy : key.policy? = some policy) {bytes : List UInt8} {proof : Proof}
    (hdecode : key.decodeProof? bytes = some proof) (log : blake3.Log) :
    messageOfBytes scales key log bytes
      = messageOfLog scales policy log proof.root proof.mixerSeed proof.bindingValues := by
  rw [messageOfBytes, hpolicy, hdecode]

end PQZcash.Hinoki.Beep.Join
