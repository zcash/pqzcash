module

public import PQZcash.Hinoki.Common.Key
public import PQZcash.Hinoki.Common.Check
public import PQZcash.Hinoki.Common.Verifier
public import PQZcash.Hinoki.Soundness.KeyConditions.Checks
meta import PQZcash.Hinoki.Common.Key
meta import PQZcash.Hinoki.Common.Check
meta import PQZcash.Hinoki.Common.Verifier
meta import PQZcash.Hinoki.Soundness.KeyConditions.Checks

@[expose] public section

/-!
# Comparing Lean with the three keys and two proofs of Hinoki's known-answer tests

`scripts/check-hinoki-common.sh` builds the keys and verifies both proofs in
Rust first. Only the compiled circuit, the two digests, the shape and the
proof bytes cross the boundary. Every challenge and claim is computed in Lean.
-/

open PQZcash.Hinoki PQZcash.Hinoki.Common

namespace CommonCheck

-- Standard BLAKE2s-256 vectors and the 64 bytes across the first two
-- BLAKE2Xs nodes in crates/hinoki/src/suite.rs.
open CompPoly.Bytes PQZcash.Hash.Blake2s

#guard (digest (Vector.replicate 8 0) []).toList ==
  (toListLE 32 0x69217a3079908094e11121d042354a7c1f55b6482ca1a51e1b250dfd1ed0eef9).reverse
#guard (digest (Vector.replicate 8 0) [97, 98, 99]).toList ==
  (toListLE 32 0x508c5e8c327c14e2e1a72ba34eeb452f37458b209ed63a294d999b4c86675982).reverse
#guard (weights (Vector.ofFn fun i => i.val.toUInt8) 0).toList ==
  (toListLE 32 0xd6e538eec69ab4715f111c3fdab718a94fe48dedab3dd8fa339caf66e19530ac).reverse ++
  (toListLE 32 0x7aedf60ba28aeae4151d85ce7eb26a1b9ccd7b0aca2e85405024700e4233c393).reverse

-- Pinned layouts from pcs/beep/fixed_mask.rs and both sides of block 88.
private def layout (words fold : ℕ) : Beep.Policy :=
  ⟨17, ⟨4, 6⟩, ⟨fold, 8⟩, 18, none, words⟩

#guard [(61776, 4, 1382), (100352, 4, 1532), (3700, 3, 232), (125201, 3, 1427)].all
  fun (words, fold, count) =>
    let p := layout words fold
    decide (Fixed.Fits p) && Fixed.copied p == count
#guard [3, 4].all fun fold =>
  let width := 2 ^ (4 + fold)
  let boundary := 88 * width - pads
  let p := layout (boundary + 1) fold
  Fixed.group p (boundary - 1) == boundary / 16 - 1 &&
    Fixed.group p boundary == boundary / 16 &&
    Fixed.group p (boundary + width - 1) == boundary / 16 &&
    Fixed.group p (boundary + width) == boundary / 16 + 1

-- The two compact profiles in pcs/beep/mod.rs, including the slack
-- nibbles, sibling bounds and fixed cost of the second tree's salts.
#guard (schedule? 16 33427 #v[0xf0, 18, 4, 6, 4, 7]).any fun s =>
  (s.first.queries, s.second.queries, s.views) == (39, 34, 1383)
#guard (schedule? 15 29076 #v[0xef, 18, 4, 0x76, 3, 0x38]).any fun s =>
  let lens := s.lengths 0
  (s.first.queries, s.second.queries, s.views) == (37, 28, 1096) &&
    (lens.fixed, lens.minHashes, lens.maxHashes) == (18576, 27, 746)
#guard (schedule? 15 29076 #v[0xcf, 18, 4, 0x76, 3, 0x38]).isNone

-- The first level can spend spare agreement only up to the next query.
#guard (schedule? 17 98975 #v[0xf1, 18, 4, 0x76, 4, 0x38]).any fun s =>
  s.permitsRaise 80 && !s.permitsRaise 81 && (s.first.foldWork, s.second.foldWork) == (15, 12)
#guard (schedule? 17 99500 #v[0xf1, 18, 4, 0x76, 4, 0x38]).any fun s =>
  s.permitsRaise 22 && !s.permitsRaise 64
#guard (schedule? 16 33427 #v[0xf0, 18, 4, 6, 4, 7]).any fun s =>
  s.permitsRaise 0 && !s.permitsRaise 1

def load (path : System.FilePath) : IO Key := do
  let bytes ← IO.FS.readBinFile path
  unless bytes.size ≥ 80 do throw <| IO.userError "short key header"
  let start := 80 + 32 * RingSwitch.wordAt bytes 72
  unless bytes.size ≥ start do throw <| IO.userError "short coefficient table"
  let relation ← IO.ofExcept (Relation.parse (bytes.extract start bytes.size))
  let some digest := circuitDigest? relation (bytes.extract 80 start)
    | throw <| IO.userError "unsupported circuit or invalid coefficient table"
  unless digest.toList == (bytes.extract 32 64).toList do
    throw <| IO.userError "circuit digest disagrees with Rust"
  let key : Key :=
    { domain := "known answers".toUTF8.toList
      circuitDigest := digest
      logRows := bytes[64]!.toNat, logBits := bytes[65]!.toNat
      frame := Vector.ofFn fun i => bytes[66 + i.val]!
      relation := { relation with upperLimbs := true } }
  let some params := parameters? key | throw <| IO.userError "invalid S1 parameters"
  unless key.soundnessConditions do throw <| IO.userError "key fails the reduction hypotheses"
  unless (keyDigest key params.schedule.policy).toList == (bytes.extract 0 32).toList do
    throw <| IO.userError "key digest disagrees with Rust"
  return key

def describe : Failure → String
  | .key => "parameters"
  | .encoding => "encoding"
  | .instance => "instance"
  | .work => "circuit work"
  | .pallas => "Pallas"
  | .bits => "bit sumcheck"
  | .reduction => "BitZ"
  | .ringSwitch => "ring switch"
  | .opening reason remaining =>
    let why := match reason with
      | some .mask => "mask"
      | some .work => "work"
      | some .short => "short stream"
      | some .bound => "sampling limit"
      | some .zeroChallenge => "zero challenge"
      | some .equation => "final equation"
      | some .noLane => "no lane"
      | some .merkle => "Merkle opening"
      | some .leftover => "trailing data"
      | none => "unknown reason"
    s!"BEEP {why} with {remaining} bytes remaining"

def checkedKey (directory : System.FilePath) (name : String) (bits : ℕ)
    (budgets : List ℕ) : IO Key := do
  let key ← load (directory / s!"{name}.key")
  unless checkKey key bits && keyBits? key (2^64) == some bits do
    throw <| IO.userError s!"{name} failed the soundness check for {bits} bits"
  IO.println s!"{name} conditional soundness bound 2^-{bits} at 2^64 total queries"
  for queries in budgets do
    match keyBits? key queries with
    | some b => IO.println s!"{name} conditional soundness bound 2^-{b} at {queries} total queries"
    | none => IO.println s!"{name} has no certified bound at {queries} total queries"
  return key

def compare (directory : System.FilePath) (name : String) (bits : ℕ) (budgets : List ℕ)
    (inputs : List (List CompElliptic.Fields.Pasta.Fp)) : IO Unit := do
  let key ← checkedKey directory name bits budgets
  let proof ← IO.FS.readBinFile (directory / s!"{name}.proof")
  -- The accepted proof and the altered Merkle path each run every stage.
  let accepted ← IO.asTask do
    unless Common.verify key inputs proof.toList do
      throw <| IO.userError s!"{name} rejected the stored proof"
  let reject := fun input (bytes : ByteArray) expected => do
    let result := (Common.run key input bytes.toList).runTables (tables key input bytes.toList).get
    match result with
    | .error why =>
      unless why = expected do
        throw <| IO.userError s!"{name} failed at {describe why}, expected {describe expected}"
    | .ok _ => throw <| IO.userError s!"{name} accepted a case rejected by Rust"
  reject inputs (proof.extract 0 (proof.size - 1)) .encoding
  reject inputs (proof.push 0) .encoding
  let seeded := proof.extract 0 32 ++ ByteArray.mk (Array.replicate 32 0) ++ proof.extract 32 proof.size
  reject inputs seeded .encoding
  if name == "binary_circuit" then
    reject [[256]] proof .instance
    let last := proof.size - 1
    reject inputs (proof.set! last (proof[last]! ^^^ 1)) (.opening (some .merkle) 0)
  IO.ofExcept (← IO.wait accepted)
  IO.println s!"{name} accepted ({proof.size} bytes), rejection cases matched"

end CommonCheck

def main (args : List String) : IO Unit := do
  let directory :: limits := args | throw <| IO.userError "expected the exported key and proof directory"
  let budgets ← limits.mapM fun arg => do
    let some n := arg.toNat? | throw <| IO.userError s!"expected a decimal query count, got {arg}"
    return n
  let directory : System.FilePath := directory
  let product ← CommonCheck.checkedKey directory "product_gate" 50 budgets
  let some params := parameters? product | throw <| IO.userError "invalid product gate schedule"
  let raised ← IO.FS.readBinFile (directory / "product_gate.raised")
  unless params.schedule.permitsRaise 16 &&
      (keyDigest product params.schedule.policy 16).toList == raised.toList do
    throw <| IO.userError "raised product gate digest disagrees with Rust"
  IO.println "product_gate digests matched, including a 16-row raise"
  let indexed ← IO.asTask (CommonCheck.compare directory "indexed_lookup" 50 budgets [])
  CommonCheck.compare directory "binary_circuit" 53 budgets [[77]]
  IO.ofExcept (← IO.wait indexed)
