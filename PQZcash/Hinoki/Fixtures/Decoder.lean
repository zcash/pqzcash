module

public import PQZcash.Hinoki.Common.Decode.Backend
meta import PQZcash.Hinoki.Common.Decode.Backend

@[expose] public section

/-!
# Executable two-lane decoding check

Run with `lake env lean --run PQZcash/Hinoki/Fixtures/Decoder.lean`.
The word is at the exact threshold after replacing three of eight rows.
This exercises the field-root backend and coefficient conversion on a
small code, independently of proof generation. Compare the metered
decoder to the unmetered choice and check the arithmetic cost bound.
-/

open PQZcash.Fields PQZcash.Hinoki PQZcash.Hinoki.Beep PQZcash.Hinoki.Beep.Analysis

namespace DecoderCheck

def policy : Policy := ⟨2, ⟨1, 2⟩, ⟨1, 2⟩, 0, some ⟨3, 3⟩, 4⟩
def input : List F128 := [fieldOfNat 13, fieldOfNat 19, fieldOfNat 5, fieldOfNat 2]
def points : List F128 := [fieldOfNat 6, fieldOfNat 7]
def sent := Johnson.codeword (setting policy .first).basis (Johnson.firstCode policy) input
def received (i : Fin (Johnson.firstCode policy).positions) : List F128 :=
  if i.val < 3 then [0, 0] else sent i

end DecoderCheck

open DecoderCheck Common.Decode

def main : IO Unit := do
  let t := (setting policy .first).agreement
  unless t == 5 && countAgreement sent received == t do
    throw (IO.userError "wrong test distance")
  let values := evaluationsAt policy points input
  unless Common.Decode.select policy received points values == some input do
    throw (IO.userError "failed to recover the message")
  let s := setting policy .first
  let (msgs, work) := meter packedBackend s (Setting.lanesOf received) s.code.lanes
  let n := s.code.positions
  let limit := s.code.lanes * perLane n (RR.rootLimit (backendLimit n))
  unless 0 < work && work ≤ limit do
    throw (IO.userError "decoded work outside the model bound")
  let choose := fun vs => (msgs.filter (isCandidate policy received points vs)).argmax priority
  unless choose values == some input do
    throw (IO.userError "metered decoder disagrees")
  unless choose (values.map (· + 1)) == none do
    throw (IO.userError "accepted inconsistent binding values")
  IO.println s!"Charged {work} arithmetic work units."
  IO.println "Recovered both lanes with three row errors and rejected changed binding values."
