# Provenance of the fixtures

Every `Fixture.lean` under this directory is generated. None is edited by hand, and
`scripts/check_fixture_manifest.sh` checks each against its digest in `MANIFEST.tsv`.

## Hinoki S1 known answers

`./scripts/check-hinoki-common.sh` checks a separate set of examples from
[zakura-core/common](https://github.com/zakura-core/common/tree/a71b2fe4381f7d80ca62083b8b0bb8b1fc1c08a6/crates/hinoki/src/proof/tests).
The script fetches its pinned commit into a temporary directory. To use a local clone
containing the commit, run `COMMON_SRC=../common ./scripts/check-hinoki-common.sh` from
the repository root. The script archives the commit and ignores local changes.

The script checks each key at a combined prover and verifier budget of $2^{64}$
oracle calls. Pass additional total query counts in decimal to report their
conditional bounds too. For example, `./scripts/check-hinoki-common.sh 4294967296 1000000000000`
also reports the bounds at $2^{32}$ and $10^{12}$ calls. These limits affect only
the soundness calculation. The script verifies the same stored proofs in every run.

The script runs the upstream fixed-layout, fold-raise and known-answer tests with
proof regeneration disabled. It makes the gate schedule and instance columns visible
to a test module in the temporary copy. The extra test in `scripts/hinoki-common.rs` exports the compiled relations,
coefficient tables in compiler order, key parameters, expected digests and stored proofs.
The relation uses the existing Lean reader's interchange format. No transcripts, intermediate
claims or hash states cross from Rust to Lean.

`CommonCheck.lean` reconstructs the chunked circuit digest and the v3 key digest for the
product gate, binary circuit and indexed lookup keys. The binary encoder covers listed gates
with consecutive placement and no temporary products or word additions. It checks each
address before encoding a block. Both implementations verify the two stored proofs and
reject truncated and extended copies, including a copy with a 32-byte seed inserted
after the root. The S1 decoder supplies zero in the shared arithmetic record's seed
slot. Each pinned key uses the fixed pad layout and a zero explicit fold raise. The
Lean checks also cover the layout boundary, four upstream pad counts and the limits
on explicit raises. For the binary circuit both implementations reject a public
input above the byte range and a change to the final Merkle salt. The product gate test
checks the pinned digests and compares an additional key digest with a 16-row raise.
These files are temporary and have no entries in `MANIFEST.tsv`.

## Recovery pins

The Recovery regeneration script is `scripts/regenerate-fingerprint-fixtures.sh`.

| Source | Commit | Branch |
| --- | --- | --- |
| [zcash/orchard](https://github.com/zcash/orchard) | `f2df96c35ab5dd72b5dcd371097825218b8e736b` | `recovery-fingerprint-verifier` |
| [zcash/halo2](https://github.com/zcash/halo2) | `2c083931f40ab48c20822eb5be45ec69685f28e2` | `hinoki-fingerprint-verifier` |

Orchard pins the three Halo 2 crates to that commit in its `Cargo.toml`, and the script asserts
that orchard's `Cargo.lock` resolves `halo2_proofs` to it through the canonical URL. The Halo 2
commit is the capture tooling on top of the gadgets branch that the Recovery circuit needs.

The branches are movable and the commits are not. The script fetches a pin by its SHA when its
branch has moved past it.

## How a capture is made

Orchard's `recovery-fingerprint` feature gates the test drivers in
`src/circuit/recovery/fingerprint.rs`, one for each capture. Each builds the Recovery key, which
fails unless the key has the digest in `src/circuit_data/circuit_description_ironwood_recovery`,
and reads the stored test case `src/circuit_data/circuit_proof_test_case_ironwood_recovery.bin`:
an anchor, the public inputs and an honest proof. It then calls a Halo 2 exporter on the proof.

| Capture | Driver | Proof |
| --- | --- | --- |
| `Recovery/Honest` | `recovery_fingerprint_capture` | The stored proof. |
| `Recovery/RejectedInstance` | `recovery_fingerprint_capture_rejected_instance` | The stored proof, on the stored public inputs with the first limb of the anchor set to `2^128`. |
| `Recovery/RejectedWork` | `recovery_fingerprint_capture_rejected_work` | The stored proof with byte 96, the first byte of the nonce, changed in its lowest bit. |
| `Recovery/RejectedPallasReduction` | `recovery_fingerprint_capture_rejected_pallas_reduction` | The stored proof with the first byte that the Pallas reduction reads changed in its lowest bit. |
| `Recovery/RejectedBitSumcheck` | `recovery_fingerprint_capture_rejected_bit_sumcheck` | The same for the bit sumcheck. |
| `Recovery/RejectedFp64Reduction` | `recovery_fingerprint_capture_rejected_fp64_reduction` | The same for the BitZ reduction. |
| `Recovery/RejectedRingSwitch` | `recovery_fingerprint_capture_rejected_ring_switch` | The same for the ring switch. |
| `Recovery/RejectedEncoding` | `recovery_fingerprint_capture_rejected_encoding` | The stored proof with the top bit set in the last byte of the Pallas reduction's first field element. |
| `Recovery/RejectedRange` | `recovery_fingerprint_capture_rejected_range` | The stored proof with the top bit set in the last byte of the bit sumcheck's first column. |
| `Recovery/RejectedTrace` | `recovery_fingerprint_capture_rejected_trace` | The stored proof with the top bit changed in the last byte of the first value of the ring switch's trace packing. The driver finds the value from the end of the ring switch's part. |
| `Recovery/RejectedEquation` | `recovery_fingerprint_capture_rejected_equation` | The stored proof with the first byte of the last element of BEEP's final message changed in its lowest bit. The driver finds the final message from the end of the proof, and checks that every hash check of the run passes. |
| `Recovery/RejectedOpening` | `recovery_fingerprint_capture_rejected_opening` | The stored proof with its last byte, which is in a salt, changed in its lowest bit. |

The drivers of the middle stages take their offsets from Halo 2's `HinokiProof::stage_offset`.
Each checks that its run stops in its stage: the four that change a first message at a proof of
work, and the three that change the top bit of a value with no hash check failed. One more
driver, `recovery_fingerprint_key`, writes the Recovery key itself, which is too large to commit.
See "The key" below.

The exporter decodes the proof, checks that it encodes back to the same bytes, runs the verifier
under a recording session, and renders what was recorded. It fails unless the run has the mode of
the exporter, accepted or rejected, and unless the `blake3` crate reproduces every recorded hash
from the recorded inputs.

## Why regeneration is exact

No driver proves anything. The verifier is a function of the key, the public inputs and the
proof, and it draws no randomness, so a capture is too. The stored proof is a file in orchard's
tree, the key is pinned by its digest, and the exporter emits its fields in a fixed order. A
difference between a regenerated capture and the committed one therefore means that the committed
file or a pin changed.

The exporter writes a plain Lean file, and the files of this package are modules. The script gives
each regenerated capture the header of a module before it compares or writes it: `module` after the
exporter's first line, a `public import` for each `import`, and an exposed public section around the
rest (`as_module` in the script). The rule does not look at the capture, so a committed capture is
the exporter's output with that header and no other change.

## Regenerating

```sh
scripts/regenerate-fingerprint-fixtures.sh              # regenerate and compare
scripts/regenerate-fingerprint-fixtures.sh --check-set  # only the repo-local checks
scripts/regenerate-fingerprint-fixtures.sh --update     # write the captures in place
scripts/regenerate-fingerprint-fixtures.sh --key .lake/recovery.key  # and write the key
```

Set `REGEN_WORK_DIR` to keep the orchard checkout and its build between runs, and `ORCHARD_SRC`
to clone orchard from a local checkout that has the pinned commit. The script builds into that
checkout's own target directory, and empties its output directory before each run, so a run
compares only what it built and wrote itself. A relative `--key` path is taken from the directory
that the script is run from, and `.gitignore` leaves out any `*.key` file.

To move a pin, change it in the script, run the script with `--update`, write the new digests and
commits into `MANIFEST.tsv` (`shasum -a 256`), update the table above, and build `FixtureCheck`.
A capture whose exporter output changed shape needs `PQZcash/Hinoki/Capture.lean` changed with it.

## The key

The key holds the compiled Recovery circuit, 292 MB, so the fixtures carry its two digests and
the key is generated, never committed. `--key PATH` writes it from the same pinned run, as halo2's
`HinokiKey::export_key` lays it out: what the key digest hashes, then what the circuit digest
hashes, each behind its length. The driver checks that the first hashes to the digest that orchard
pins, and halo2's exporter that each hashes to its digest.

`lake env lean --run PQZcash/Hinoki/Fixtures/KeyCheck.lean PATH` then loads it in Lean and checks
that it is the key of every fixture: the domain, the circuit digest, the grid and the frame are the
fixtures'. It reads the whole compiled circuit, derives the key's layouts, decodes every recorded
proof for the key, and compares the key with the fixtures and with the values that
`Recovery/PinnedKey.lean` gives: see `README.md`, "The key". CI runs both after regenerating the
fixtures. Lean checks the key digest of each fixture against the key that the fixture records
(`capture_keyDigest`). The key check hashes the compiled circuit in the file with the Lean
BLAKE3 and compares it with the circuit digest; the Rust side checks the same when it writes the
file.

`python3 scripts/check-layouts-against-halo2.py` compares the layouts that Lean derives for a key
with halo2's own functions. It fetches halo2 at the commit that the regeneration script pins, or
takes a checkout at that commit with `--halo2 DIR`, cuts the functions from
`halo2_proofs/src/plonk/hinoki/` by name, and compiles them unchanged but for their visibility.
It needs `git` and `cargo`. CI runs it after the key check.
