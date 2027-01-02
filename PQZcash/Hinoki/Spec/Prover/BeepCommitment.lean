module

public import PQZcash.Hinoki.Spec.Prover.BeepFolds

@[expose] public section

/-!
# Rebuilding the two BEEP commitments

Step 1 commits to the masked message. An additive FFT evaluates its lanes on each
coset, and hashing complete rows in position order yields the first Merkle root.
In Step 7 the first four fold challenges determine a shorter message. Its tree uses
the same coset construction, with a seed-derived salt prepended to each row.
Rebuilding both trees checks the recorded roots against every row of each message.
-/

namespace PQZcash.Hinoki.Spec
namespace HonestCommitment

open HonestRows TranscriptReplay

/-- Select runs of n bits at 8n-bit intervals. -/
def groupMask (bits n : Nat) : Nat :=
  ((2 ^ (8 * bits) - 1) / (2 ^ (8 * n) - 1)) * (2 ^ n - 1)

def spreadStages : Array (Nat × Nat) :=
  #[64,32,16,8,4,2,1].map fun n => (7*n, groupMask 128 n)

def gatherStages : Array (Nat × Nat) :=
  #[1,2,4,8,16,32,64,128].map fun n => (7*n, groupMask 256 (2*n))

/-- Space the coefficients of a binary polynomial into bytes. The product of two
128-term polynomials has coefficients at most 128, so integer multiplication preserves
all coefficients in these byte positions without carrying to the next one. -/
def spaced (v : Nat) : Nat := Id.run do
  let mut x := v
  for (shift, mask) in spreadStages do x := (x ||| (x <<< shift)) &&& mask
  return x

def fieldMask : Nat := 2 ^ 128 - 1
def byteLowBits : Nat := groupMask 256 1

@[inline] def reduceHigh (x : Nat) : Nat := x ^^^ (x <<< 1) ^^^ (x <<< 2) ^^^ (x <<< 7)

/-- Take each coefficient modulo two and reduce x^128 to x^7+x^2+x+1. -/
def timesSpaced (scalar x : Nat) : Nat := Id.run do
  if x == 0 then return 0
  let mut p := (scalar * spaced x) &&& byteLowBits
  for (shift, mask) in gatherStages do p := (p ||| (p >>> shift)) &&& mask
  let hi := reduceHigh (p >>> 128)
  return ((p ^^^ hi) &&& fieldMask) ^^^ reduceHigh (hi >>> 128)

def twiddles (b : Basis) (log : Nat) : Array (Array Nat) := Id.run do
  let onBits := Array.ofFn (n := log) fun j => factors b log (2 ^ j.val)
  let mut stages := #[]
  for i in [:log] do
    let mut table := #[0]
    for j in [i+1:log] do
      let v := onBits[j]![i]!
      for k in [:table.size] do table := table.push (table[k]! ^^^ v)
    stages := stages.push table
  return stages

/-- One additive FFT coset. The short blocks use polynomial multiplication with a
pre-spaced twiddle. Long blocks amortize a byte table over their butterflies. -/
def fft (b : Basis) (stages : Array (Array Nat)) (message : Array Nat) (lanes coset : Nat) :
    Array Nat := Id.run do
  let log := stages.size
  let shifts := factors b log (coset <<< log)
  let mut values := message
  for step in [:log] do
    let i := log - 1 - step
    let half := lanes <<< i
    let stage := stages[i]!
    for k in [:stage.size] do
      let t := stage[k]! ^^^ shifts[i]!
      let base := k * (2 * half)
      let table := if half ≥ 256 && t > 1 then byteProducts t else #[]
      let scalar := if half < 256 && t > 1 then spaced t else 0
      for j in [:half] do
        let low := base+j
        let high := low+half
        let y := values[high]!
        let scaled := if t == 0 || y == 0 then 0 else if t == 1 then y else
          if half ≥ 256 then product table y else timesSpaced scalar y
        let x := values[low]! ^^^ scaled
        values := (values.set! low x).set! high (x ^^^ y)
  return values

def leafChain := ({ personalization := "HinokiL1".toUTF8 } : Blake2s.Params).chain 0
def saltedChain := ({ personalization := "HinokiA1".toUTF8 } : Blake2s.Params).chain 0
def nodeChain := ({ personalization := "HinokiN1".toUTF8 } : Blake2s.Params).chain 0

/-- Hash a complete row directly from its little-endian 32-bit words. -/
def leaf (values : @& Array Nat) (start lanes : Nat) (salt : @& Array UInt32) : Array UInt32 := Id.run do
  let mut chain := if salt.isEmpty then leafChain else saltedChain
  let words := salt.size + 4 * lanes
  for block in [:(words + 15)/16] do
    let mut chunk := Array.emptyWithCapacity 16
    for j in [:16] do
      let i := 16 * block + j
      let w := if i < salt.size then salt[i]! else if i ≥ words then 0 else
        let r := i - salt.size
        (values[start + r/4]! >>> (32 * (r%4))).toUInt32
      chunk := chunk.push w
    let stop := min (16*(block+1)) words
    chain := Blake2s.compress chain chunk (4*stop).toUInt64 (stop == words)
  return chain

def tree (initial : Array (Array UInt32)) (height : Nat) : Array UInt32 := Id.run do
  let mut layer := initial
  for _ in [:height] do
    let mut parents := Array.emptyWithCapacity (layer.size / 2)
    for i in [:layer.size / 2] do
      parents := parents.push (Blake2s.compress nodeChain (layer[2*i]! ++ layer[2*i+1]!) 64 true)
    layer := parents
  return layer[0]!

def cosetRoot (b : Basis) (stages : Array (Array Nat)) (message : Array Nat) (lanes coset : Nat)
    (saltBlock : Array UInt32) : Array UInt32 := Id.run do
  let block := fft b stages message lanes coset
  let rows := 2 ^ stages.size
  let mut leaves := Array.emptyWithCapacity rows
  for r in [:rows] do
    let salt := if saltBlock.isEmpty then #[] else
      Blake2s.xofBlock saltBlock (coset*rows + r).toUInt32
    leaves := leaves.push (leaf block (lanes*r) lanes salt)
  return tree leaves stages.size

/-- Cosets have disjoint row intervals. Their tasks return roots in ascending coset
order, irrespective of the order in which the native runtime evaluates them. -/
def root (b : Basis) (message : Array Nat) (laneLog log positionLog : Nat) (saltBlock : Array UInt32) :
    ByteArray := Id.run do
  let stages := twiddles b log
  let rate := positionLog - log
  let mut jobs := #[]
  for coset in [:2 ^ rate] do
    jobs := jobs.push (Task.spawn fun _ => cosetRoot b stages message (2 ^ laneLog) coset saltBlock)
  let digest := tree (jobs.map Task.get) rate
  return Blake2s.appendDigest ByteArray.empty digest 32

end HonestCommitment

open HonestRows TranscriptReplay

/-- Recompute both complete BEEP roots from the physical message and the second-tree
salt seed at the supported key. The initial four fold challenges determine its message. -/
def checkCommitments (events masked seed : ByteArray) : Except String Unit := do
  unless seed.size == 32 do throw "BEEP commitment requires a 32-byte salt seed"
  let (frames, _) ← checkedOpening events
  let (_, active, firstRoot) ← readBinding events
  let profile ← openingProfile active
  let log := profile.packedLog
  unless masked.size == 16 * 2 ^ log do throw "BEEP masked message length"
  let message := Array.ofFn (n := 2 ^ log) fun i => word128 masked i.val
  let b := basis log
  let root₀ := HonestCommitment.root b message 4 (log-4) profile.first.positionLog #[]
  unless root₀ == firstRoot do throw "BEEP first honest commitment differs"
  let mut middle := message
  let mut cursor := 4
  for n in profile.first.foldSamples do
    let challenge := cursor + n + 3
    middle := foldLow middle (fieldAt events frames[challenge]!)
    cursor := challenge + n + 3
  let salt := Blake2s.digestWords { xofLength := Blake2s.unknownXofLength }
    "Hinoki/S1/row-salts".toUTF8 seed
  let root₁ := HonestCommitment.root b middle 3 (log-7) profile.second.positionLog
    (salt ++ Array.replicate salt.size 0)
  let expected := frames[cursor]!
  unless root₁ == events.extract expected.payload expected.stop do throw "BEEP second honest commitment differs"

end PQZcash.Hinoki.Spec
