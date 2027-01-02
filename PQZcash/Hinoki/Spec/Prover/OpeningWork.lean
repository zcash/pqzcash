module

public import PQZcash.Hinoki.Spec.Keygen.Preprocess
public import PQZcash.Hinoki.Spec.Prover.TranscriptReplay

@[expose] public section

/-!
# Replaying work and fingerprint sampling in Steps 4–7

A work nonce depends on the transcript just before its absorption. Walk the
schedule to locate each such state and check that the recorded nonce is the
first success. In Step 4 the same ordering fixes which samples yield the three
distinct fingerprint primes. The earlier circuit work is checked in `CircuitWire`.
-/

namespace PQZcash.Hinoki.Spec
namespace OpeningWork

open TranscriptReplay

def workDomain : String := "Halo2 BitZ opening proof of work v1"

def validNonce (state : State) (nonce bits : Nat) : Bool :=
  bits ≤ 64 && readLength (state.update (le nonce)).digest 0 < 2 ^ (64 - bits)

def checkNonce (digest : ByteArray) (nonce bits offset : Nat) : Except String Unit := do
  let domain := workDomain.toUTF8
  let state := initialState.update (le domain.size ++ domain ++ digest ++ le bits 4)
  unless validNonce state nonce bits do
    throw s!"opening nonce at byte {offset} fails its {bits}-bit threshold"
  for candidate in [:nonce] do
    if validNonce state candidate bits then
      throw s!"opening nonce at byte {offset} skipped an earlier valid nonce"

structure Site where
  offset : Nat
  bits : Nat
  deriving Inhabited

/-- Check the work at each scheduled frame using the digest before absorbing it.
    Transcript replay has already validated all frames and their sampled bytes. -/
def checkSites (input : @& ByteArray) (frames : @& Array Frame) (initial : State)
    (sites : @& Array Site) (compact : Bool) : Except String Unit := do
  let mut state := initial
  let mut work := 0
  for frame in frames do
    if work < sites.size && sites[work]!.offset == frame.offset then
      let nonce := readLength input frame.payload
      if compact && nonce ≥ 2 ^ 16 then
        throw s!"compact nonce at byte {frame.offset} exceeds its wire width"
      checkNonce state.digest nonce sites[work]!.bits frame.offset
      work := work + 1
    state := state.update (input.extract frame.offset frame.stop)
  unless work == sites.size do
    throw "missing a scheduled proof-of-work event"

def powMod (base exponent modulus : Nat) : Nat := Id.run do
  let mut acc := 1
  let mut base := base % modulus
  let mut remaining := exponent
  for _ in [:exponent.log2 + 1] do
    if remaining % 2 == 1 then
      acc := acc * base % modulus
    base := base * base % modulus
    remaining := remaining / 2
  return acc

/-- The deterministic Miller–Rabin predicate used for `u64` candidates by the
    production BitZ fingerprint sampler. -/
def prime64 (n : Nat) : Bool := Id.run do
  if n < 2 || n ≥ 2 ^ 64 then
    return false
  for small in #[2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] do
    if n % small == 0 then
      return n == small
  let mut odd := n - 1
  let mut twos := 0
  for _ in [:64] do
    if odd % 2 == 1 then
      break
    odd := odd / 2
    twos := twos + 1
  for base in #[2, 325, 9375, 28178, 450775, 9780504, 1795265022] do
    if base % n == 0 then
      continue
    let mut x := powMod base odd n
    if x == 1 || x == n - 1 then
      continue
    for _ in [1:twos] do
      x := x * x % n
      if x == n - 1 then
        break
    unless x == n - 1 do
      return false
  return true

def primeCount : Nat := 3

def checkPrimeFrames (input : @& ByteArray) (frames : @& Array Frame) (start : Nat) :
    Except String Nat := do
  let mut accepted := #[]
  let mut next := start
  for _ in [start:frames.size] do
    if accepted.size == primeCount then
      break
    let sample ← expect frames next sampleTag lengthBytes 1
    let candidate := readLength input frames[next]!.payload ||| 2 ^ 63 ||| 1
    next := sample
    if !accepted.contains candidate && prime64 candidate then
      next ← expect frames next absorbTag lengthBytes 1
      let event := frames[sample]!
      unless readLength input event.payload == candidate do
        throw s!"BitZ fingerprint prime mismatch at byte {event.offset}"
      accepted := accepted.push candidate
  unless accepted.size == primeCount do
    throw "BitZ fingerprint sampling did not produce three distinct primes"
  return next

structure Schedule where
  frames : Array Frame
  next : Nat := 0
  sites : Array Site := #[]

def Schedule.consume (s : Schedule) (tag : UInt8) (size count : Nat) :
    Except String Schedule := do
  let next ← expect s.frames s.next tag size count
  return { s with next }

def Schedule.message (s : Schedule) : Except String Schedule :=
  s.consume absorbTag fieldBytes 1

def Schedule.challenge (s : Schedule) (coordinates : Nat) (degree : Nat := coordinates) : Except String Schedule := do
  let nonce ← s.consume absorbTag lengthBytes 1
  let next ← nonce.consume sampleTag fieldBytes coordinates
  let site := ⟨s.frames[s.next]!.offset, KeyPolicy.ceilLog (3 * degree)⟩
  return { next with sites := s.sites.push site }

def Schedule.rounds (s : Schedule) (rounds : Nat) : Except String Schedule := do
  let mut state := s
  for _ in [:rounds] do
    state ← state.consume absorbTag fieldBytes 2
    state ← state.challenge 1
  return state

def Schedule.product (s : Schedule) (input : @& ByteArray) : Except String Schedule := do
  let children ← s.consume absorbTag fieldBytes 2
  let sacrifice ← children.challenge 1
  let tau := s.frames[children.next + 1]!
  if fieldEqualsSmall input tau 0 then
    throw s!"zero product sacrifice challenge at byte {tau.offset}"
  let differences ← sacrifice.consume absorbTag fieldBytes 2
  differences.challenge 1

def Schedule.batchedChildren (s : Schedule) : Except String Schedule := do
  let children ← s.consume absorbTag fieldBytes 2
  children.challenge 1

/-- One point with work scaled to the product degree, followed by A(ρ) and B(ρ). -/
def Schedule.batchEvaluations (s : Schedule) (input : ByteArray) (m : Nat) :
    Except String Schedule := do
  let sampled ← s.challenge 1 (2*m)
  let rho := s.frames[s.next+1]!
  if readLE input rho.payload fieldBytes ≤ 2*m then
    throw "GKR batch challenge in interpolation domain"
  sampled.consume absorbTag fieldBytes 2

def Schedule.label (s : Schedule) (input : @& ByteArray) (name : String) :
    Except String Schedule := do
  let bytes := name.toUTF8
  let next ← s.consume absorbTag bytes.size 1
  let frame := s.frames[s.next]!
  unless input.extract frame.payload frame.stop == bytes do
    throw s!"expected {name} at byte {frame.offset}"
  return next

def reductionHeader (frames : Array Frame) (input : @& ByteArray) (compact : Bool) :
    Except String Schedule := do
  let mut state : Schedule := { frames }
  state ← state.consume absorbTag Blake2s.digestBytes 3
  state ← state.consume absorbTag 2 1
  state ← state.consume absorbTag 6 1
  if compact then
    state ← state.label input "compact opening work v1"
  state ← state.label input "masked binary reduction v1"
  state.label input "masked GKR products v2"

def columnsLog : Nat := 6
def foldLog : Nat := 2
def quotientBytes : Nat := 3
def productChecks : Nat := 4
def traceLanes : Nat := 128

/-- Gate arities of the pinned JS2 and key-switch authorizations. -/
def ringGateLog (p : Profile) : Nat := if p.rowLog == 16 then 21 else 18

/-- Locate the Step 4 work frames and check the prime samples between the quotient messages. -/
def bitzSites (input : @& ByteArray) (frames : Array Frame) (p : Profile) (compact : Bool) :
    Except String (Array Site) := do
  let mut state ← reductionHeader frames input compact
  state ← state.consume absorbTag (KeyPolicy.ceilDiv (64 + p.rowLog) 8 * 2 * p.columns) 1
  state ← state.consume absorbTag quotientBytes 1
  let afterPrimes ← checkPrimeFrames input frames state.next
  state := { state with next := afterPrimes }
  state ← state.consume absorbTag quotientBytes (primeCount + 2)
  let laneLog := columnsLog + foldLog
  state ← state.challenge laneLog
  for depth in [:p.rowLog + 1] do
    state ← state.rounds (laneLog + depth)
    state ← state.batchedChildren
  let layers := p.rowLog + 1
  state ← state.batchEvaluations input layers
  state ← state.challenge (layers + 3)
  if let some extra := frames[state.next]? then
    throw s!"surplus BitZ work transcript frame at byte {extra.offset}"
  return state.sites

/-- Locate the binary sumcheck and ring-switch work frames in their shared transcript. -/
def ringSites (input : @& ByteArray) (frames : Array Frame) (p : Profile) (compact : Bool)
    (gateLog : Nat) : Except String (Array Site) := do
  let header ← reductionHeader frames input compact
  let digest ← header.consume absorbTag Blake2s.digestBytes 1
  let gate ← digest.label input "masked binary gate sumcheck v1"
  let weighted ← gate.challenge gateLog
  let linear ← weighted.message
  let rounds ← linear.rounds p.productLog
  let products ← rounds.product input
  let checks ← products.challenge productChecks
  let bindings ← checks.label input "Halo2 BitZ binary cell bindings v1"
  let seed ← bindings.consume sampleTag Blake2s.digestBytes 1
  let targets ← seed.consume absorbTag fieldBytes 2
  let batch ← targets.consume sampleTag fieldBytes 1
  let point ← batch.rounds (p.rowLog + columnsLog)
  let packed ← point.consume absorbTag (fieldBytes * traceLanes) 1
  let delta ← packed.challenge traceLanes
  let announced ← delta.message
  let eta ← announced.challenge 1
  let stop ← eta.consume sampleTag Blake2s.digestBytes 1
  if let some extra := frames[stop.next]? then
    throw s!"surplus ring-switch work transcript frame at byte {extra.offset}"
  return stop.sites

/-- Locate the opening work frames for the two BEEP levels. -/
def beepSites (frames : @& Array Frame) (p : Profile) (active packedLog : Nat) :
    Except String (Array Site) := do
  let stop := messageEnd active 128
  let first := KeyPolicy.level packedLog 4 p.rate p.slack (stop / 16) p.work
  let second := KeyPolicy.level (packedLog - 4) 3 p.rate' 10 (stop / 128) p.work
  let foldSites := fun (level : KeyPolicy.Level) =>
    level.foldSamples.flatMap fun _ => [level.foldWork, level.batchWork]
  let widths := [first.batchWork] ++ foldSites first ++ [p.work, second.batchWork] ++
    foldSites second ++ [p.work]
  -- The validated opening suffix has exactly one eight-byte absorb per work site.
  let nonces := frames.filter fun f => f.tag == absorbTag && f.size == lengthBytes
  unless nonces.size == widths.length do
    throw "wrong number of BEEP proof-of-work sites"
  return nonces.zipWith (fun frame bits => ⟨frame.offset, bits⟩) widths.toArray

end OpeningWork

open TranscriptReplay OpeningWork

/-- Check the work threshold and first successful nonce at every BitZ, ring-switch and BEEP site.
    Circuit sumcheck work belongs to proof-stream validation. -/
def checkWork (events : ByteArray) : Except String Unit := do
  let (suffix, wire) ← checkedOpening events
  let openingFrames := suffix.extract 0 wire.finalQuery.rowsIndex
  let (start, active, _) ← readBinding events
  let (circuit, packedLog) ←
    match active with
    | 30887 => pure (Circuit.js2, 16)
    | 3665 => pure (Circuit.ks, 13)
    | _ => throw "unsupported transcript work profile"
  let p := profile circuit
  let compact := p.rowLog == 16
  let midpoint := start + (events.size - start) / 2
  let frames ← readFrames events start midpoint
  let domains := frames.filter (·.tag == domainTag)
  let bitz ← readFrames events domains[1]!.stop domains[2]!.offset
  let ring ← readFrames events domains[2]!.stop domains[3]!.offset
  let openingPrefix ← readFrames events domains[3]!.stop domains[4]!.offset
  let bitzState ← startDomain events domains[1]! bitzReductionDomain
  let ringState ← startDomain events domains[2]! "Halo2 BitZ ring switch v2"
  let beepState ← startDomain events domains[3]! "Halo2 BEEP opening v2"
  let beepState ← replay events beepState openingPrefix
  checkSites events bitz bitzState (← bitzSites events bitz p compact) compact
  checkSites events ring ringState (← ringSites events ring p compact (ringGateLog p)) compact
  checkSites events openingFrames beepState (← beepSites openingFrames p active packedLog) false

end PQZcash.Hinoki.Spec
