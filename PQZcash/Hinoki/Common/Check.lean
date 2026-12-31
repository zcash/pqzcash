module

public import PQZcash.Hinoki.Bitz.Fingerprint.Branches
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

/-- Count all passing divisors, allowing a factor of 50 for retries on
each of the three fingerprint samples. -/
def fingerprintTerm : Term :=
  ⟨(50 * Bitz.Fingerprint.divisorBound) ^ 3, (2 ^ 62) ^ 3, 0⟩

/-- Only the first class of BitZ changes. The product tree is unchanged. -/
def bitzClasses (c : Counts) : List Class := ⟨1, fingerprintTerm⟩ :: c.bitz.tail

/-- Only the gate rounds, projection and final batch of forms call
`Pallas.grind`. The other five classes use plain Pallas challenges. -/
def pallasClasses (c : Counts) : List Class :=
  [⟨arity c.equations, Term.pallas 1⟩,
   ⟨c.gateRounds, Term.pallas c.gateDegree 10⟩,
   ⟨c.ownSacrifices, Term.pallas 1⟩,
   ⟨1, Term.pallas c.factors 10⟩,
   ⟨c.batchRounds, Term.pallas 1⟩,
   ⟨c.batchRounds, Term.pallas 2⟩,
   ⟨if c.batched then 1 else 0, Term.pallas 1⟩,
   ⟨1, Term.pallas c.forms 10⟩]

def circuitClasses (c : Counts) : List Class := c.bitSumcheck ++ pallasClasses c

def stageClasses (c : Counts) : List Class :=
  sixthClasses c ++ (bitzClasses c ++ circuitClasses c)

/-- Upper approximation in units of 2^-256, rounded once per class. -/
def units (c : Class) : ℕ :=
  (c.count * c.term.set * 2 ^ 256 + c.term.denominator - 1) / c.term.denominator

/-- Number of nonces absorbed by the start of the block, excluding the header. -/
def Schedule.nonceCount (s : Schedule) : Round → ℕ
  | .binding => 0
  | .batch => 1
  | .fold tier i part =>
    let base := match tier with
      | .first => 1
      | .second => 3 + 2 * s.policy.first.lanesLog
    base + 2 * i + (match part with | .points => 0 | .challenge => 1 | .batch => 2)
  | .pin => 1 + 2 * s.policy.first.lanesLog
  | .queries .first => 2 + 2 * s.policy.first.lanesLog
  | .join => 3 + 2 * s.policy.first.lanesLog
  | .queries .second => 4 + 2 * s.policy.first.lanesLog + 2 * s.policy.second.lanesLog

/-- Each block begins in the binding context, after the second root, or
after a nonce. A batch and the DEEP points following it share a block. -/
inductive Slot
  | binding
  | pin
  | worked (nonces : ℕ)
  deriving DecidableEq

def Schedule.slot (s : Schedule) : Round → Slot
  | .binding => .binding
  | .pin => .pin
  | r => .worked (s.nonceCount r)

/-- Only tests that can be charged together contribute to this sum. -/
def Schedule.slotCost {α : Type} [AddMonoid α] (s : Schedule) (cost : Round → α) (k : Slot) :
    α :=
  ((rounds s.policy).map fun r => if s.slot r = k then cost r else 0).sum

def Schedule.maxCost {α : Type} [AddMonoid α] [Max α] (s : Schedule) (cost : Round → α) : α :=
  ((rounds s.policy).map fun r => s.slotCost cost (s.slot r)).foldr max 0

def Schedule.openingUnits (s : Schedule) : ℕ :=
  s.maxCost fun r => units ⟨1, s.term r⟩

def bitzUnits (c : Counts) : ℕ :=
  let cols := c.grid.logColumns + 2
  let rows := 4 * (c.grid.logRows + 1)
  units ⟨1, fingerprintTerm⟩ + units ⟨1, Term.block cols (2 * cols)⟩ +
    units ⟨(Bitz.layerRounds c.grid).length, Term.block 1 2⟩ +
    max (units ⟨1, Term.block 1 2⟩) (units ⟨1, Term.block rows (2 * rows)⟩)

/-- The four disjoint contexts share the original query budget. The two
sumchecks share one context, so add their charges before taking the
maximum. Only binding can use the additional prefetched queries. -/
def verifierUnits (c : Counts) (s : Schedule) : ℕ :=
  max (max (((circuitClasses c).map units).sum) (bitzUnits c))
      (max (((sixthClasses c).map units).sum) s.openingUnits) +
    3 * units ⟨1, s.term .binding⟩

def classes (c : Counts) (s : Schedule) : List Class :=
  stageClasses c ++ openingClasses s

/-- Numerator over 2^256 at a combined prover and verifier query limit.
The ordered game adds at most two binding queries per transcript query.
Each original query costs `u` units of 2^-256. Each of the 36 digest events
costs one unit of 2^-256 per unordered pair of charged queries. -/
def budgetNumerator (queries u : ℕ) : ℕ :=
  let n := 3 * queries
  queries * u + 36 * (n * (n - 1) / 2)

/-- Round the upper bound up to a power of two. A zero numerator reports
256 bits. Reject an improper schedule or a bound greater than one. -/
def budgetBits? (c : Counts) (s : Schedule) (queries : ℕ) : Option ℕ :=
  let cs := classes c s
  let k := arity (budgetNumerator queries (verifierUnits c s))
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
