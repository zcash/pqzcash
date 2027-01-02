module

public import PQZcash.Hinoki.Spec.Keygen.FixedMask

@[expose] public section

/-!
# The two-level BEEP key policy

The audit drivers open the packed message with four folds at the first level and three
at the second. Given the layout and explicit Johnson slacks, reproduce the integer
rounding in `pcs/beep/mod.rs` to derive query counts and serialize the opening schedule.
-/

namespace PQZcash.Hinoki.Spec

namespace KeyPolicy

def ceilDiv (n d : Nat) : Nat := (n + d - 1) / d

def ceilLog (n : Nat) : Nat :=
  if n ≤ 1 then 0 else (n - 1).log2 + 1

def ceilSqrt (n : Nat) : Nat :=
  let root := n.sqrt
  if root * root = n then root else root + 1

def johnson (positions dimension slackLog : Nat) : Nat × Nat :=
  let agreement := ceilSqrt (positions * dimension) + ceilDiv positions (2 ^ slackLog)
  let overlap := dimension - 1
  let list := positions * (agreement - overlap) /
    (agreement * agreement - positions * overlap)
  (agreement, list)

/-- Stop at the first accepted 64-bit mantissa bound. Once the agreement set has been
exhausted, the next draw gives the Rust fallback `agreement + 1`. -/
def distinctQueries (positions agreement requiredBits : Nat) : Nat :=
  go agreement 0 (2 ^ 64) 0
where
  go : Nat → Nat → Nat → Nat → Nat
    | 0, i, _, _ => i + 1
    | remaining + 1, i, mantissa, exponent =>
      let rounded := ceilDiv (mantissa * (agreement - i)) (positions - i)
      let shift := 64 - rounded.log2
      let m := rounded * 2 ^ shift
      let e := exponent + shift
      if e > requiredBits ∨ (e = requiredBits ∧ m = 2 ^ 64) then i + 1
      else go remaining (i + 1) m e

structure Level where
  positions : Nat
  queries : Nat
  foldWork : Nat
  batchWork : Nat
  bindingSamples : Nat
  foldSamples : List Nat

/-- Spend only agreement slack that leaves the number of queries unchanged.
Both audited profiles use explicit Johnson slack and have no explicit fold raise.
Each bisection at least halves the remaining interval. -/
def losslessRaise (positions agreement folds bits queries : Nat) : Nat :=
  let hi := (positions - 1 - agreement) / folds
  go (hi.log2 + 1) 0 hi
where
  go : Nat → Nat → Nat → Nat
    | 0, lo, _ => lo
    | fuel + 1, lo, hi =>
      if lo ≥ hi then lo else
      let mid := lo + ceilDiv (hi - lo) 2
      if distinctQueries positions (agreement + folds * mid) bits = queries then
        go fuel mid hi
      else go fuel lo (mid - 1)

/-- Integer DKT26 exceptional count for the two admitted profiles. Start with
the rounded sufficient multiplicity, then tighten it with the exact square test. -/
def exceptionalCount (positions dimension agreement : Nat) : Nat :=
  let r := ceilSqrt ((dimension - 1) * positions)
  let m := tighten (max 3 (ceilDiv r (2 * (agreement - r))))
  ceilDiv (positions^2 * (2*m+1)^3) (3*(dimension-1)) + 1
where
  tighten : Nat → Nat
    | 0 => 0
    | m + 1 =>
      if 3 ≤ m ∧ (2*m*agreement)^2 ≥ (2*m+1)^2 * (dimension-1) * positions then
        tighten m
      else m + 1

/-- Reproduce the DKT26 branch of the explicit-slack policy. The extra work
bit is used only if it removes at least one sample across the entire level. -/
def level (log foldLog rateLog slackLog dimension queryWork : Nat) : Level :=
  let positions := 2 ^ (log - foldLog + rateLog)
  let (agreement, list) := johnson positions dimension slackLog
  let queries := distinctQueries positions agreement (129 - queryWork)
  let d := losslessRaise positions agreement foldLog (129 - queryWork) queries
  let lines := max 2 (1 + ceilDiv (positions - agreement) (d + 1))
  let prod := exceptionalCount positions dimension agreement * list
  let samples := fun (work : Nat) =>
    let t := 2^work - 2*list + 1
    let bits := 128 + 3 * ceilLog prod - (t * (t-1) * (t-lines)).log2
    (List.range foldLog).map fun i => ceilDiv bits (128 - (log - (i + 1)))
  let minimum := ceilLog (lines + 2*list)
  let foldWork := if minimum < 14 ∧ (samples (minimum+1)).sum < (samples minimum).sum then
      minimum + 1 else minimum
  let batchWork := ceilLog list
  { positions, queries, foldWork, batchWork
    bindingSamples := ceilDiv (128 + 2 * batchWork) (128 - log)
    foldSamples := samples foldWork }

def Level.fields (l : Level) : List Nat :=
  [l.positions, l.queries, l.foldWork, l.batchWork, l.bindingSamples] ++ l.foldSamples

/-- A fold discloses two field words for every sample and two additional field words. -/
def Level.foldViews (l : Level) : Nat :=
  (l.foldSamples.map fun n => 2 * n + 2).sum

end KeyPolicy

/-- The 23 little-endian `u64` values of the audit drivers' `key/policy` record,
before serialization. `packedLog` is the selected log in the frame. -/
def policy (active packedLog rate0 rate1 slack0 slack1 queryWork : Nat) : List Nat :=
  let stop := messageEnd active 128
  let l0 := KeyPolicy.level packedLog 4 rate0 slack0 (stop / 16) queryWork
  let l1 := KeyPolicy.level (packedLog - 4) 3 rate1 slack1 (stop / 128) queryWork
  let views := 2 + l0.foldViews + 16 * l0.queries + l1.bindingSamples +
    l1.foldViews + 7 * l1.queries + stop / 128
  [active, 2 ^ packedLog, 128, stop, pads active 128, views] ++ l0.fields ++ l1.fields

theorem policy_length (active packedLog rate0 rate1 slack0 slack1 queryWork : Nat) :
    (policy active packedLog rate0 rate1 slack0 slack1 queryWork).length = 23 := by
  simp [policy, KeyPolicy.Level.fields, KeyPolicy.level]

theorem policy_js2 :
    policy 30887 16 6 8 14 10 18 =
      [30887, 65536, 128, 34048, 2082, 1009, 262144, 32, 15, 13, 2, 3, 3, 3, 3,
        131072, 25, 15, 9, 2, 3, 2, 2] := by decide +kernel

/-- OrchardRecovery at 34525 data words. The key probe of common `a71b2fe4` printed these
values for the production key (`ZK/notes/fixed-placement.md`, section 3). -/
theorem policy_orchard_recovery :
    policy 34525 16 6 8 14 10 18 =
      [34525, 65536, 128, 37632, 2110, 1064, 262144, 33, 14, 13, 2, 3, 3, 3, 3,
        131072, 26, 11, 9, 2, 3, 3, 3] := by decide +kernel

/-- SaplingRecovery at 51932 data words, as the key probe of common `a71b2fe4` printed. -/
theorem policy_sapling_recovery :
    policy 51932 16 6 8 14 10 18 =
      [51932, 65536, 128, 55040, 2246, 1262, 262144, 36, 14, 13, 2, 3, 3, 3, 3,
        131072, 28, 11, 9, 2, 3, 3, 3] := by decide +kernel

/-- IronwoodJoinSplit with five inputs at 69332 data words, as the key probe of common
`a71b2fe4` printed. -/
theorem policy_js5 :
    policy 69332 17 6 8 14 10 18 =
      [69332, 131072, 128, 72448, 2382, 1336, 524288, 33, 14, 13, 2, 3, 3, 3, 3,
        262144, 26, 11, 9, 2, 3, 3, 3] := by decide +kernel

/-- The Orchard key switch (`KeySwitchOrchardKey`) at 125201 data words, as a key probe of common
`a71b2fe4` printed. The data words are measured; that the Rust computes this record is not a
theorem, and there is no trace capture of this key. -/
theorem policy_key_switch_orchard :
    policy 125201 17 6 8 14 10 18 =
      [125201, 131072, 128, 128384, 2819, 1851, 524288, 37, 14, 13, 2, 3, 3, 3, 3,
        262144, 28, 12, 9, 2, 3, 3, 3] := by decide +kernel

theorem policy_ks_auth :
    policy 3665 13 4 7 12 10 13 =
      [3665, 8192, 128, 6784, 1624, 1195, 8192, 54, 13, 10, 2, 3, 3, 3, 3,
        8192, 32, 12, 9, 2, 2, 2, 2] := by decide +kernel

end PQZcash.Hinoki.Spec
