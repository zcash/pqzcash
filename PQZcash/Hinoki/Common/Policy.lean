module

public import PQZcash.Hinoki.Common.Suite
public import PQZcash.Hinoki.Key
public import PQZcash.Hinoki.Common.Fixed
public import PQZcash.Hinoki.Common.FoldSchedule

@[expose] public section

/-!
# Hinoki's compact opening with a trailing zero suffix

The frame of this profile starts with three flag bits. Only the occupied
prefix of the message contributes to the dimension at each BEEP level.
See `crates/hinoki/src/pcs/beep/mod.rs` and `fixed_mask.rs`.
-/

namespace PQZcash.Hinoki.Common

open Beep CompPoly.Bytes CompPoly.DelimitedCodec

def frame (p : Policy) : Vector UInt8 6 :=
  p.frame.set 0 (p.frame[0] ||| 0x20)

/-- All per-level counts are derived once from the same policy. -/
structure Schedule where
  policy : Policy
  first : Security
  second : Security
  finalWords : ℕ
  deriving DecidableEq

def schedule (p : Policy) : Schedule :=
  let dim := occupied p / 2 ^ p.first.lanesLog
  let finalWords := occupied p / lanes p
  { policy := p
    first := levelSecurity (p.first.code p.packedLog) dim (p.slackLogs.map (·.first)) p.queryWork
    second := levelSecurity (p.second.code p.secondLog) finalWords
      (p.slackLogs.map (·.second)) p.queryWork
    finalWords := finalWords }

def Schedule.views (s : Schedule) : ℕ :=
  let p := s.policy
  2 + Policy.foldViews s.first p.packedLog p.first.lanesLog
    + s.first.queries * 2 ^ p.first.lanesLog + s.second.bindingSamples p.secondLog
    + Policy.foldViews s.second p.secondLog p.second.lanesLog
    + s.second.queries * (2 ^ p.second.lanesLog - 1) + s.finalWords

/-- Only the second tree has salts. Include them in the fixed length. -/
def Schedule.lengths (s : Schedule) (before : ℕ) : OpeningLengths :=
  let p := s.policy
  let a := siblingBounds s.first.queries s.first.positions
  let b := siblingBounds s.second.queries s.second.positions
  { fixed := before + (s.views - 2) * 16 + 2 * (p.first.lanesLog + p.second.lanesLog + 2) * 8
      + 32 + s.second.queries * 32
    minHashes := a.least + b.least
    maxHashes := a.greatest + b.greatest }

/-- Recover the policy from the key. Re-encoding also checks every flag,
including the two slack nibbles, and the packed logarithm. -/
def schedule? (logWords dataWords : ℕ) (bytes : Vector UInt8 6) : Option Schedule := do
  let log := max logWords (arity (dataWords + pads))
  let rate := fun (i : Fin 6) => bytes[i].toNat % 16
  let slack := fun (i : Fin 6) => bytes[i].toNat / 16
  let slacks ← if slack 3 = 0 ∧ slack 5 = 0 then pure none else do
    guard (0 < slack 3 ∧ slack 3 ≤ 7 ∧ 0 < slack 5 ∧ slack 5 ≤ 7)
    pure (some (⟨slack 3 + 7, slack 5 + 7⟩ : Slacks))
  let fold := bytes[4].toNat
  let p : Policy := ⟨log, ⟨4, rate 3⟩, ⟨fold, rate 5⟩, bytes[1].toNat, slacks, dataWords⟩
  guard (10 ≤ log ∧ log ≤ 18 ∧ 4 ≤ rate 3 ∧ rate 3 ≤ 7 ∧ 5 ≤ rate 5 ∧ rate 5 ≤ 8)
  guard (3 ≤ fold ∧ fold ≤ 4 ∧ p.queryWork ≤ 24 ∧ frame p = bytes)
  let s := schedule p
  guard (s.first.bindingSamples log ≤ 2 ∧ s.first.queries ≤ s.first.positions
    ∧ s.second.queries ≤ s.second.positions)
  guard (Fixed.Fits p
    ∧ s.views + 2 ^ p.first.lanesLog ≤ Fixed.padCount p)
  return s

/-- The policy and proof shape are derived from the same grid and masks. -/
structure Parameters where
  schedule : Schedule
  witnessWords : ℕ
  shape : ProofShape

def parameters? (key : Key) : Option Parameters := do
  guard key.relation.upperLimbs
  let layout ← key.bitz?
  let masks := BinaryMasks.ofLayout layout key.relation.binaryArity
  let s ← schedule? layout.grid.logWords masks.committedWords key.frame
  let lengths := masks.proofLengths layout key.relation.binaryGates key.relation.compactWork
  return { schedule := s, witnessWords := masks.witnessWords
           shape := { rounds := key.logBits, pallas := key.relation.pallasLayout.proofLength
                      reduction := lengths.reduction
                      opening := s.lengths lengths.openingPrefix } }

def bridgeTag := "Halo2 BitZ masked BEEP bridge v2".toUTF8.toList
def pallasTag := "masked Pallas circuit reduction v2-upper-limb".toUTF8.toList

def dktTag : List UInt8 := "beep-dkt26-v1".toUTF8.toList

/-- An explicit first-level raise is permitted only within the range
already covered by the lossless search. It changes the digest and binding
transcript, while leaving sample counts, work and proof shape unchanged. -/
def Schedule.permitsRaise (s : Schedule) (rows : ℕ) : Bool :=
  if rows = 0 then true else
  match s.policy.slackLogs with
  | none => false
  | some logs =>
    let p := s.policy
    let code := p.first.code p.packedLog
    let dim := occupied p / 2 ^ p.first.lanesLog
    let t := johnsonAt code dim logs.first
    decide (rows ≤ 1024 ∧ rows ≤ lossless code t.outside (129 - p.queryWork) s.first.queries)

def policySuffix (p : Policy) (rows : ℕ) : List (List UInt8) :=
  (if rows = 0 then [] else
    ["Halo2 BEEP fold agreement raise v1".toUTF8.toList, encodeU64 rows]) ++
  (if p.slackLogs.isSome then [dktTag] else [])

/-- The v3 key digest, given the compiled circuit digest. The S1 fixture
loader computes the latter with `Common.circuitDigest?`. -/
def keyDigest (key : Key) (p : Policy) (foldRaise : ℕ := 0) : Digest :=
  let slack := p.slackLogs.getD ⟨8, 8⟩
  domain "zcash/halo2-hinoki/key/v3" (encodeU64 bridgeTag.length ++ bridgeTag
    ++ encodeU64 pallasTag.length ++ pallasTag ++ encodeU64 key.domain.length ++ key.domain
    ++ key.circuitDigest.toList ++ [key.logRows.toUInt8, key.logBits.toUInt8]
    ++ (frame p).toList ++ encodeU64 p.dataWords ++ encodeU64 128 ++ encodeU64 128
    ++ toListLE 4 8 ++ encodeU64 2 ++ [slack.first.toUInt8, slack.second.toUInt8]
    ++ (policySuffix p foldRaise).flatten ++ toListLE 4 10)

end PQZcash.Hinoki.Common
