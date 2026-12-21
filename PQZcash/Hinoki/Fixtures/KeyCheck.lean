import PQZcash.Hinoki.Capture.Key
import PQZcash.Hinoki.Fixtures.Recovery.Honest.Fixture
import PQZcash.Hinoki.Fixtures.Recovery.RejectedBitSumcheck.Fixture
import PQZcash.Hinoki.Fixtures.Recovery.RejectedEncoding.Fixture
import PQZcash.Hinoki.Fixtures.Recovery.RejectedEquation.Fixture
import PQZcash.Hinoki.Fixtures.Recovery.RejectedFp64Reduction.Fixture
import PQZcash.Hinoki.Fixtures.Recovery.RejectedInstance.Fixture
import PQZcash.Hinoki.Fixtures.Recovery.RejectedOpening.Fixture
import PQZcash.Hinoki.Fixtures.Recovery.RejectedPallasReduction.Fixture
import PQZcash.Hinoki.Fixtures.Recovery.RejectedRange.Fixture
import PQZcash.Hinoki.Fixtures.Recovery.RejectedRingSwitch.Fixture
import PQZcash.Hinoki.Fixtures.Recovery.RejectedTrace.Fixture
import PQZcash.Hinoki.Fixtures.Recovery.RejectedWork.Fixture

/-!
# Loading the Recovery key

The Recovery key is too large to commit, so the fixtures carry its digests and the key is
generated: `scripts/regenerate-fingerprint-fixtures.sh --key PATH` writes it. This program loads
it:

```text
lake env lean --run PQZcash/Hinoki/Fixtures/KeyCheck.lean PATH
```

It checks that the file is a key file, that its key is the key of every Recovery fixture, and that
its compiled circuit fits them (`PQZcash/Hinoki/Capture/Key.lean`). It exits with 1 if a check
fails. It does not hash the file: each fixture's `capture_keyDigest` checks its key digest
against its key, and nothing yet checks the compiled circuit against the circuit digest. CI runs
it after regenerating the fixtures (`.github/workflows/fixtures.yml`).
-/

open PQZcash.Hinoki PQZcash.Hinoki.Capture

/-- The Recovery fixtures, by name. -/
def recoveryFixtures : List (String × Capture) :=
  [("Honest", Fixtures.Recovery.Honest.capture),
    ("RejectedInstance", Fixtures.Recovery.RejectedInstance.capture),
    ("RejectedWork", Fixtures.Recovery.RejectedWork.capture),
    ("RejectedPallasReduction", Fixtures.Recovery.RejectedPallasReduction.capture),
    ("RejectedBitSumcheck", Fixtures.Recovery.RejectedBitSumcheck.capture),
    ("RejectedFp64Reduction", Fixtures.Recovery.RejectedFp64Reduction.capture),
    ("RejectedRingSwitch", Fixtures.Recovery.RejectedRingSwitch.capture),
    ("RejectedEncoding", Fixtures.Recovery.RejectedEncoding.capture),
    ("RejectedRange", Fixtures.Recovery.RejectedRange.capture),
    ("RejectedTrace", Fixtures.Recovery.RejectedTrace.capture),
    ("RejectedEquation", Fixtures.Recovery.RejectedEquation.capture),
    ("RejectedOpening", Fixtures.Recovery.RejectedOpening.capture)]

/-- Load the key file named on the command line and check it against the Recovery fixtures. -/
def main (args : List String) : IO UInt32 := do
  let [path] := args
    | IO.eprintln "usage: lake env lean --run PQZcash/Hinoki/Fixtures/KeyCheck.lean PATH"
      return 2
  let bytes ← IO.FS.readBinFile path
  let some file := KeyFile.parse bytes
    | IO.eprintln s!"{path} is not a key file"
      return 1
  let some key := KeyInput.parse file.keyInput
    | IO.eprintln "the key digest's input does not parse"
      return 1
  let some header := CircuitHeader.parse file.circuitInput
    | IO.eprintln "the compiled circuit is too short"
      return 1
  IO.println s!"{path}: {bytes.size} bytes, of which the compiled circuit is \
    {file.circuitInput.size}"
  IO.println s!"domain {String.fromUTF8! key.domain}, grid of 2^{key.logRows} rows and \
    2^{key.logBits} bits, frame {hexOf key.frame}"
  IO.println s!"compiled circuit: {header.bits} witness bits, {header.slots} slots, \
    {header.equations} equations, {header.products} products, {header.publicCells} public \
    cells, {header.instanceColumns} instance columns"
  let mut failed := false
  for (name, capture) in recoveryFixtures do
    let agrees := key.agrees capture.key && header.agrees capture
    IO.println s!"{name}: {if agrees then "the key of this run" else "NOT the key of this run"}"
    failed := failed || !agrees
  IO.println "not checked: that the file hashes to the fixtures' digests, which needs BLAKE3"
  return if failed then 1 else 0
