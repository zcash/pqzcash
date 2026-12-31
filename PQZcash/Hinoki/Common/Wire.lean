module

public import PQZcash.Hinoki.Common.Encoding
public import PQZcash.Hinoki.Common.Policy
public import PQZcash.Hinoki.RingSwitch.Claim

@[expose] public section

/-!
# S1 transcript framing

The shared reductions record individual values so the stage readers can
recover each of them. The concrete suite hashes the corresponding Rust
frames. In particular the fixed-width groups are single messages, and
ring switch receives the digest of the completed BitZ exchange.
-/

namespace PQZcash.Hinoki.Common

open CompPoly.Bytes CompElliptic.Fields.Pasta
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace Wire

open Transcript (Entry)

abbrev History := List Entry

/-- Separate a pending sample from the complete entries of a logical query. -/
def read : ℕ → List UInt8 → History → History × Option ℕ
  | 0, _, rev | _, [], rev => (rev.reverse, none)
  | fuel + 1, tag :: rest, rev =>
    let n := ofListLE (rest.take 8)
    let tail := rest.drop 8
    if tag == 1 && tail.isEmpty && n != 0 then (rev.reverse, some n)
    else
      let e := if tag == 1 then Entry.sampled (tail.take n) else .absorbed (tail.take n)
      read fuel (tail.drop n) (e :: rev)

def grouped (xs : History) : Entry := .absorbed (xs.flatMap Entry.payload)

def groupAt (xs : History) (start n : ℕ) : History :=
  xs.take start ++ grouped ((xs.drop start).take n) :: xs.drop (start + n)

/-- One weight length and a single vector frame, including an empty vector. -/
def vectors : ℕ → History → History
  | 0, xs => xs
  | _ + 1, [] => []
  | k + 1, e :: xs =>
    let n := ofListLE e.payload
    e :: grouped (xs.take n) :: vectors k (xs.drop n)

/-- Only the fold polynomial is a second field vector before the same
work nonce. There are two nonces per fold and two per level. -/
def openingBody (p : Beep.Policy) : ℕ → ℕ → History → History
  | 0, _, _ | _, _, [] => []
  | fuel + 1, nonces, e :: xs =>
    let width := e.payload.length
    if e.tag == 0 && (width == 16 || width == 32) then
      let fields := e :: xs.takeWhile (fun x => x.tag == 0 && x.payload.length == width)
      let rest := xs.drop (fields.length - 1)
      let tail := openingBody p fuel nonces rest
      let firstEnd := 1 + 2 * p.first.lanesLog
      let secondEnd := firstEnd + 2 + 2 * p.second.lanesLog
      -- Neither the pins at firstEnd nor the final message at secondEnd
      -- are followed by a fold polynomial.
      if width == 16 && nonces % 2 == 1 && nonces != firstEnd && nonces < secondEnd then
        grouped (fields.take (fields.length - 2)) :: grouped (fields.drop (fields.length - 2)) :: tail
      else if width == 16 && nonces == firstEnd + 1 && !(rest.head?.any (·.payload.length == 32)) then
        -- The first multiproof always absorbs a sibling frame, even if empty.
        grouped fields :: grouped [] :: tail
      else grouped fields :: tail
    else e :: openingBody p fuel (if e.tag == 0 && width == 8 then nonces + 1 else nonces) xs

def policy (p : Beep.Policy) (rows : ℕ) (xs : History) : History :=
  xs.take 3 ++ (policySuffix p rows).map Entry.absorbed

def opening (p : Beep.Policy) (rows : ℕ) (xs : History) : History :=
  let front := policy p rows xs ++ (xs.drop 4).take 3
  let rest := vectors 3 (xs.drop 7)
  front ++ rest.take 7 ++ openingBody p rest.length 0 (rest.drop 7)

/-- The linear message precedes all gate rounds. Each round has the
masked coefficients, work seed, nonce and coordinate, in this order. -/
def circuit (r : Relation) (xs : History) (size : Option ℕ) : History × Option ℕ :=
  let n := xs.findIdx (fun e => e.tag == 1)
  let tag := n + 2 + arity r.equations.size
  let degree := r.gateDegree
  let stride := degree + 3
  let first := tag + 2 + degree + 2
  let upper := fun i => r.upperLimbs && degree ≤ 256 && first ≤ i &&
    (i - first) % stride == 0 && (i - first) / stride < r.gateRounds
  let entries := xs.zipIdx.filterMap fun (e, i) =>
    if i + 3 == n then none
    else if i + 1 == n then some (.absorbed bridgeTag : Entry)
    else if i == tag then some (.absorbed pallasTag)
    else if upper i then some (.sampled (e.payload.take 16))
    else some e
  (entries, if upper xs.length then some 16 else size)

def header (r : Relation) : ℕ := if r.compactWork then 9 else 8

def withoutSeed (xs : History) : History := xs.take 2 ++ xs.drop 3

def reduction (r : Relation) (folds : ℕ) (xs : History) : History :=
  withoutSeed (groupAt xs (header r) folds)

/-- Trace packing follows the last sampled sumcheck coordinate. The 128
values form the only run of 128 absorbed field elements in ring switch. -/
def traces : ℕ → History → History
  | 0, _ | _, [] => []
  | fuel + 1, e :: xs =>
    if e.tag == 0 && e.payload.length == 16 &&
        ((xs.take 127).takeWhile fun x => x.tag == 0 && x.payload.length == 16).length == 127 then
      grouped (e :: xs.take 127) :: xs.drop 127
    else e :: traces fuel xs

def ring (r : Relation) (digest : Digest) (xs : History) : History :=
  let n := header r
  withoutSeed (xs.take n) ++ .absorbed digest.toList :: traces xs.length (xs.drop (n + 1))

def body (entries : History) (size : Option ℕ) : List UInt8 :=
  Transcript.encode entries ++ size.elim [] Transcript.samplePrefix

/-- The S1 byte input before domain separation, and whether the Pallas
reader needs a zero-extended 16-byte answer. -/
def frameQuery (key : Key) (folds : ℕ) (p : Option Beep.Policy) (rows : ℕ)
    (handoff : Thunk Digest)
    (ctx : Context) (input : List UInt8) : List UInt8 × Bool :=
  match ctx with
  | .openingWork | .circuitWork => (input, false)
  | _ =>
    let (history, size) := read input.length input []
    let (entries, len) := match ctx with
      | .circuitProof => circuit key.relation history size
      | .fp64Reduction => (reduction key.relation folds history, size)
      | .ringSwitch => (ring key.relation handoff.get history, size)
      | .witnessBinding => (p.elim [] (policy · rows history) ++ history.drop 4, size)
      | .opening => (p.elim [] (opening · rows history), size)
      | _ => (history, size)
    (body entries len, ctx == .circuitProof && size == some 64 && len == some 16)

def query (key : Key) (folds : ℕ) (p : Option Beep.Policy) (rows : ℕ)
    (handoff : Thunk Digest)
    (ctx : Context) (input : List UInt8) : Block :=
  let (bytes, upper) := frameQuery key folds p rows handoff ctx input
  let answer := transcript ctx bytes
  if upper then Vector.ofFn fun i => if i.val < 16 then answer[i] else 0
  else answer

def oracle (key : Key) (folds : ℕ) (p : Option Beep.Policy) (rows : ℕ)
    (handoff : Thunk Digest) :
    blake3.Tables := fun i =>
  match i with
  | .transcript => fun (ctx, input) => query key folds p rows handoff ctx input
  | .merkleLeaf => tablesBase .merkleLeaf
  | .merkleSaltedLeaf => tablesBase .merkleSaltedLeaf
  | .merkleNode => tablesBase .merkleNode
  | .bindingWeights => tablesBase .bindingWeights

/-- Compute the handoff once from the verified reduction transcript.
The ring-switch table is never read in these earlier stages. -/
def reductionDigest (key : Key) (inputs : List (List Fp)) (bytes : List UInt8)
    (params : Parameters) (folds : ℕ) : Option Digest := do
  let proof ← decodeProof? params.shape bytes
  let O := oracle key folds none 0 (Thunk.mk fun _ => Vector.replicate 32 0)
  let t ← (Verifier.start key.header inputs proof).runTables O
  let pal ← ((key.pallasReduction inputs proof t).runTables O).toOption
  let bits ← ((key.bitSumcheck pal.batch.words proof pal.transcript).runTables O).toOption
  -- Only the transcript is needed here. The main verifier checks the claim.
  let layout ← key.bitz?
  let x := Bitz.Inputs.of layout.grid pal.claim bits.terminal proof.bits
  let done ← ((Bitz.runExchange Bitz.primeAttempts layout (Bitz.fits layout x)
    key.frame key.relation.compactWork proof bits.transcript).runTables O).toOption
  return domain (label .fp64Reduction) (Transcript.encode
    (reduction key.relation folds done.transcript.history))

end Wire

/-- Keep the handoff thunk shared across all transcript queries. Returning
a function directly would let the compiler move its allocation inside each query. -/
structure Prepared where
  get : blake3.Tables

@[noinline] def tables (key : Key) (inputs : List (List Fp)) (bytes : List UInt8)
    (foldRaise : ℕ := 0) : Prepared :=
  let folds := (key.bitz?.map (·.folds)).getD 0
  let params := parameters? key
  let handoff := Thunk.mk fun _ =>
    (params.bind fun p => Wire.reductionDigest key inputs bytes p folds).getD (Vector.replicate 32 0)
  ⟨Wire.oracle key folds (params.map (·.schedule.policy)) foldRaise handoff⟩

end PQZcash.Hinoki.Common
