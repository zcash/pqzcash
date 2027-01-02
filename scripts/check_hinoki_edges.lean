import PQZcash.Hinoki.TraceRefinement.Release

open PQZcash.Hinoki.Spec
open PQZcash.Hinoki.TraceRefinement

private def frame (tag : Nat) (v : ByteArray) := bytes [tag] ++ le v.size ++ v

-- One DEEP sample and two batch samples suffice to exercise the fold guard.
private def foldEvents (x : Nat) : ByteArray :=
  let field := numbers [0,0]
  let pair := frame 0 (field ++ field)
  let sample := frame 1 field
  let nonce := frame 0 (le 0)
  sample ++ pair ++ pair ++ nonce ++
    frame 1 (numbers [x,0]) ++ nonce ++ sample ++ sample

private def folds (x y : Nat) (first : Bool) : Except String (Nat × Nat) := do
  let raw := foldEvents x ++ foldEvents y
  let frames ← TranscriptReplay.readFrames raw 0 raw.size
  TranscriptReplay.checkFolds raw frames 0 ⟨1,1,#[1,1]⟩ first

private def checkBranches : IO Unit := do
  for (x,y) in [(0,1),(1,0)] do
    match folds x y true with
    | .error e => unless e.startsWith "zero first-level BEEP fold challenge" do throw (IO.userError e)
    | .ok _ => throw (IO.userError "zero first-level fold accepted")
  for (x,y,first,lane) in [(0,1,false,2),(1,0,false,1),(1,1,true,3),(2,2,false,0)] do
    let (omitted,stop) ← IO.ofExcept (folds x y first)
    unless omitted == lane && stop == 16 do throw (IO.userError "fold guards or omitted lane")
  -- At zero work bits every candidate qualifies. Only nonce zero is first.
  let digest := numbers [0,0,0,0]
  IO.ofExcept (OpeningWork.checkNonce digest 0 0 17)
  match OpeningWork.checkNonce digest 1 0 17 with
  | .error e => unless e.endsWith "skipped an earlier valid nonce" do throw (IO.userError e)
  | .ok _ => throw (IO.userError "later nonce accepted")

/-- Exercise both Pallas sampling modes with identical low bytes. The high
two bits are discarded only in the gate's upper-limb representation. -/
private def checkPallasSamples : IO Unit := do
  let sample := 3*2^126 + 2^90 + 19
  let work := frame 1 (le 0 32) ++ frame 0 (le 0)
  for (width,upper) in [(16,true),(64,false)] do
    let raw := work ++ frame 1 (le sample width)
    let frames ← IO.ofExcept (TranscriptReplay.readFrames raw 0 raw.size)
    match PallasRun.grind upper ⟨raw,frames,0,0⟩ with
    | .ok x state =>
      unless state.pos == 3 && (if upper then x*2^128 % PallasRun.q == sample % 2^126
        else x == sample) do throw (IO.userError "Pallas challenge decoding")
    | .error msg _ => throw (IO.userError msg)
    if let .ok _ _ := PallasRun.grind (!upper) ⟨raw,frames,0,0⟩ then
      throw (IO.userError "incorrect Pallas challenge width accepted")

-- Transcript draws almost never land on interpolation nodes. Exercise the
-- endpoints directly and check the distinct work degree of the GKR draw.
private def checkBatchPoints : IO Unit := do
  let m := 3
  for rho in [0, m, 2*m, 2*m+1] do
    let pallas := frame 1 (le rho 64)
    let fs ← IO.ofExcept (TranscriptReplay.readFrames pallas 0 pallas.size)
    let accepted := decide (rho > 2*m)
    match PallasRun.batchPoint m ⟨pallas,fs,0,0⟩ with
    | .ok x _ => unless accepted && x == rho do throw (IO.userError "Pallas batch point")
    | .error msg _ => if accepted then throw (IO.userError msg)
    let gkr := frame 0 (le 0) ++ frame 1 (le rho 16) ++ frame 0 (le 0 16) ++ frame 0 (le 0 16)
    let fs ← IO.ofExcept (TranscriptReplay.readFrames gkr 0 gkr.size)
    match OpeningWork.Schedule.batchEvaluations {frames := fs} gkr m with
    | .ok state =>
      unless accepted && state.next == fs.size &&
          state.sites.toList.map (·.bits) == [KeyPolicy.ceilLog (3*(2*m))] do
        throw (IO.userError "GKR batch point or work degree")
    | .error msg => if accepted then throw (IO.userError msg)

private def checkFp64Sites : IO Unit := do
  let columns := (List.replicate CircuitWire.fp64Columns (frame 0 (le 0))).foldl (· ++ ·) .empty
  let good := frame 1 (numbers [0,1])
  let bad := frame 1 (numbers [2^64-59,0])
  let mixes := (List.replicate CircuitWire.fp64Columns good).foldl (· ++ ·) .empty
  let round := frame 0 (numbers [0,0]) ++ frame 0 (numbers [0,0]) ++
    frame 1 (le 0 32) ++ frame 0 (le 0)
  let context := frame 1 (le 0 32)
  for (raw,accepted) in [(columns ++ bad ++ mixes ++ round ++ bad ++ good ++ context,true),
      (columns ++ mixes ++ bad ++ round ++ good ++ context,false),
      (columns ++ mixes ++ round ++ bad ++ context,false)] do
    let frames ← IO.ofExcept (TranscriptReplay.readFrames raw 0 raw.size)
    match CircuitWire.fp64Frames raw frames 0 1 with
    | .ok fs =>
      unless accepted && fs.size == 56 do throw (IO.userError "misplaced fp64 rejection accepted")
    | .error msg => if accepted then throw (IO.userError msg)

-- Controlled primitive effects. None of these examples assert that a captured
-- random stream contains a rejected coordinate.
def main : IO Unit := do
  checkBranches
  checkPallasSamples
  checkBatchPoints
  checkFp64Sites
  let q := 2^64 - 59
  let x := numbers [2,3]
  let y := numbers [q-1,4]
  let bad := numbers [1,q]
  let bad' := numbers [q,0]
  let values := #[bad',x,y]
  let draw := fun i => values[i]?.getD .empty
  let raw := x ++ bad ++ bad' ++ y
  unless roundPads raw 16 2 3 draw == some (x ++ x ++ y ++ y) do
    throw (IO.userError "round pad replacement order")
  unless (roundPads raw 16 2 2 draw).isNone && (roundPads raw 16 2 4 draw).isNone &&
      (roundPads raw 16 2 3 (fun _ => .empty)).isNone do
    throw (IO.userError "unsupported entropy read accepted")
  let frames ← IO.ofExcept (TranscriptReplay.readFrames
    (bytes [1] ++ le 16 ++ bad ++ bytes [1] ++ le 16 ++ y) 0 50)
  let stop ← IO.ofExcept (CircuitWire.fp64Sample (bytes [1] ++ le 16 ++ bad ++ bytes [1] ++ le 16 ++ y)
    frames 0)
  unless stop == 2 do throw (IO.userError "fp64 rejection stopped too early")
  let record := (Proof.mk x y x y x y x).record
  let w ← IO.ofExcept (decodeWire record)
  unless w.record == record do throw (IO.userError "wire round trip")
  for invalid in [record.push 0,record.extract 0 (record.size-1),le (2^32) ++ record] do
    if let .ok _ := decodeWire invalid then throw (IO.userError "invalid wire length accepted")
  IO.println "fold guards, omitted lanes, work, batch points, Pallas, fp64, entropy and wire edge cases passed"
