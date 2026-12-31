module

public import PQZcash.Hinoki.Common.Exceptional
public import PQZcash.Hinoki.Soundness.Bound.Quotient
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Parts
public import PQZcash.Hinoki.Soundness.KeyConditions.Checks

@[expose] public section

/-!
# Checking a soundness bound on an S1 key

Use natural numbers so the same check runs on the exported keys and in
the kernel. The soundness theorem for this check is in `Common.Concrete`.
-/

namespace PQZcash.Hinoki.Common

open Beep Beep.Analysis PQZcash.Hinoki.Composition

def Schedule.security (s : Schedule) : Tier → Security
  | .first => s.first
  | .second => s.second

def Schedule.coordinates (s : Schedule) : Round → ℕ
  | .binding => 2
  | .batch => 3
  | .fold tier index .points => samplesFor s.policy s.security tier index
  | .fold _ _ .challenge => 1
  | .fold tier index .batch => samplesFor s.policy s.security tier index + 1
  | .pin => s.second.bindingSamples s.policy.secondLog
  | .queries _ => 0
  | .join => 1 + s.second.bindingSamples s.policy.secondLog + s.first.queries

def Schedule.work (s : Schedule) : Round → ℕ
  | .binding | .pin | .fold _ _ .points => 0
  | .batch => s.first.batchWork
  | .fold tier _ .challenge => (s.security tier).foldWork
  | .fold tier _ .batch => (s.security tier).batchWork
  | .queries _ => s.policy.queryWork
  | .join => s.second.batchWork

def Schedule.space (s : Schedule) : Round → ℕ
  | .queries tier => (tier.positions s.policy).descFactorial (s.security tier).queries
  | round => (2 ^ 128) ^ s.coordinates round

def Schedule.setSize (s : Schedule) : Round → ℕ
  | .fold tier i .points =>
    pointCount (setting s.policy tier) (samplesFor s.policy s.security tier i) i
  | r => setSizeFor s.policy s.security r

def Schedule.term (s : Schedule) (round : Round) : Term :=
  ⟨s.setSize round, s.space round, s.work round⟩

def openingClasses (s : Schedule) : List Class :=
  (rounds s.policy).map fun r => ⟨1, s.term r⟩

def Schedule.workFits (s : Schedule) : Bool :=
  decide (∀ r ∈ rounds s.policy, s.work r ≤ 64)

/-- Up to 105000 candidates per fingerprint, with the probability of
retries accounted for by a factor of 50 per sample. -/
def fingerprintTerm : Term := ⟨(50 * 105000) ^ 3, (2 ^ 62) ^ 3, 0⟩

/-- Only the first class of BitZ changes. The product tree is unchanged. -/
def bitzClasses (c : Counts) : List Class := ⟨1, fingerprintTerm⟩ :: c.bitz.tail

def stageClasses (c : Counts) : List Class :=
  sixthClasses c ++ (bitzClasses c ++ (c.bitSumcheck ++ c.pallas))

def units (c : Class) : ℕ :=
  (c.count * c.term.set * 2 ^ 128) / c.term.denominator + 1

def classes (c : Counts) (s : Schedule) : List Class :=
  stageClasses c ++ openingClasses s

/-- Numerator over 2^256 at a combined prover and verifier query limit.
The ordered game adds at most two binding queries per transcript query.
Each charged query costs `u` units of 2^-128. Each of the 36 digest events
costs one unit of 2^-256 per unordered pair of charged queries. -/
def budgetNumerator (queries u : ℕ) : ℕ :=
  let n := 3 * queries
  n * u * 2 ^ 128 + 36 * (n * (n - 1) / 2)

/-- Round the upper bound up to a power of two. A zero numerator reports
256 bits. Reject an improper schedule or a bound greater than one. -/
def budgetBits? (c : Counts) (s : Schedule) (queries : ℕ) : Option ℕ :=
  let cs := classes c s
  let k := arity (budgetNumerator queries (cs.map units).sum)
  if s.workFits && decide (Class.Proper cs ∧ k ≤ 256) then some (256 - k) else none

def checkBudget (c : Counts) (s : Schedule) (bits : ℕ) (queries : ℕ := 2 ^ 64) : Bool :=
  (budgetBits? c s queries).any (bits ≤ ·)

/-- Compute the certified exponent for a total number of oracle queries.
The caller must separately establish that the game stays within this limit. -/
def keyBits? (key : Key) (queries : ℕ) : Option ℕ :=
  match parameters? key, hl : key.bitz?, hs : key.ringSwitchSetup? with
  | some params, some layout, some setup =>
    let P : StageParts key := ⟨layout, setup, params.schedule.policy, hl, hs⟩
    if decide (key.header.domain.length < 2 ^ 64) && key.soundnessConditions &&
        key.relation.inRange then budgetBits? P.counts params.schedule queries
    else none
  | _, _, _ => none

/-- Check a requested bound of 2^-bits. The default preserves the original
2^64-query benchmark. -/
def checkKey (key : Key) (bits : ℕ) (queries : ℕ := 2 ^ 64) : Bool :=
  (keyBits? key queries).any (bits ≤ ·)

end PQZcash.Hinoki.Common
