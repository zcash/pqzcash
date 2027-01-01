#!/usr/bin/env bash
# Regenerate every verifier-fingerprint fixture from pinned upstream commits, and compare the
# results with the committed files byte for byte.
#
# The fixtures under `PQZcash/Hinoki/Fixtures/` are captures of Hinoki's Rust verifier, exported
# by Orchard's `recovery-fingerprint` drivers through Halo 2's `unstable-hinoki-fingerprint`
# tooling. Both commits are fetched through the canonical zcash repositories, and Orchard's
# Cargo.lock entry for halo2_proofs is asserted to resolve exactly the pinned Halo 2 commit
# through the canonical URL. Every Cargo invocation runs --locked. CI runs this script
# (fixtures.yml).
#
# The exporter writes plain Lean files, and the files of this package are modules. Each
# regenerated capture is therefore given the header of a module (`as_module` below) before it is
# compared or written, so a committed capture is the exporter's output with that header and no
# other change.
#
# Sources are cloned from the canonical public repository; set ORCHARD_SRC to a local checkout
# that contains the pinned commit to clone Orchard from that instead. Set REGEN_WORK_DIR to
# keep and reuse the build tree across runs, which is much faster; it is reset hard to the
# pinned commit each run. Cargo builds into that checkout's own target directory, whatever
# CARGO_TARGET_DIR says, and each run starts from an empty output directory. See
# PQZcash/Hinoki/Fixtures/PROVENANCE.md.
#
# Every run first asserts that the committed captures are exactly the pinned list below, so a
# new or renamed capture cannot sit in the tree unregenerated, and that each opens with the
# exporter's header. `--check-set` runs only those repo-local assertions, with no clone and no
# cargo, which is what CI runs on every event, outside the regeneration's path filter.
#
# `--update` writes the regenerated captures over the committed ones instead of comparing. Use
# it after moving a pin, then update the digests in MANIFEST.tsv.
#
# `--key PATH` also writes the Recovery key to PATH, which is relative to the directory that the
# script is run from. The key is several hundred megabytes, so the fixtures carry its digests and
# the key itself is never committed: this run generates it, and
# `lake env lean --run PQZcash/Hinoki/Fixtures/KeyCheck.lean PATH` loads it in Lean.
#
# Run from anywhere; exits non-zero on any violation.
set -euo pipefail
invocation_dir=$PWD
cd "$(dirname "$0")/.."

# Exact reviewed commits. The branch names document where the commits are reviewed. The SHAs,
# not the movable branch heads, are the reproducibility pins: a pin that its branch has moved
# past is fetched by SHA (`prepare_orchard`).
ORCHARD_COMMIT=f2df96c35ab5dd72b5dcd371097825218b8e736b # zcash/orchard recovery-fingerprint-verifier
ORCHARD_BRANCH=recovery-fingerprint-verifier
ORCHARD_URL=${ORCHARD_SRC:-https://github.com/zcash/orchard.git}
HALO2_COMMIT=2c083931f40ab48c20822eb5be45ec69685f28e2 # zcash/halo2 hinoki-fingerprint-verifier
HALO2_VERSION=0.4.2
HALO2_URL=https://github.com/zcash/halo2.git

FIXTURES=PQZcash/Hinoki/Fixtures

# generated-file : committed-path : the variable that names the driver's output
pairs=(
  "Recovery.Honest.Fixture.lean:$FIXTURES/Recovery/Honest/Fixture.lean:ORCHARD_LEAN_RECOVERY_FIXTURE_OUT"
  "Recovery.RejectedInstance.Fixture.lean:$FIXTURES/Recovery/RejectedInstance/Fixture.lean:ORCHARD_LEAN_RECOVERY_REJECTED_INSTANCE_FIXTURE_OUT"
  "Recovery.RejectedWork.Fixture.lean:$FIXTURES/Recovery/RejectedWork/Fixture.lean:ORCHARD_LEAN_RECOVERY_REJECTED_WORK_FIXTURE_OUT"
  "Recovery.RejectedPallasReduction.Fixture.lean:$FIXTURES/Recovery/RejectedPallasReduction/Fixture.lean:ORCHARD_LEAN_RECOVERY_REJECTED_PALLAS_REDUCTION_FIXTURE_OUT"
  "Recovery.RejectedBitSumcheck.Fixture.lean:$FIXTURES/Recovery/RejectedBitSumcheck/Fixture.lean:ORCHARD_LEAN_RECOVERY_REJECTED_BIT_SUMCHECK_FIXTURE_OUT"
  "Recovery.RejectedFp64Reduction.Fixture.lean:$FIXTURES/Recovery/RejectedFp64Reduction/Fixture.lean:ORCHARD_LEAN_RECOVERY_REJECTED_FP64_REDUCTION_FIXTURE_OUT"
  "Recovery.RejectedRingSwitch.Fixture.lean:$FIXTURES/Recovery/RejectedRingSwitch/Fixture.lean:ORCHARD_LEAN_RECOVERY_REJECTED_RING_SWITCH_FIXTURE_OUT"
  "Recovery.RejectedEncoding.Fixture.lean:$FIXTURES/Recovery/RejectedEncoding/Fixture.lean:ORCHARD_LEAN_RECOVERY_REJECTED_ENCODING_FIXTURE_OUT"
  "Recovery.RejectedRange.Fixture.lean:$FIXTURES/Recovery/RejectedRange/Fixture.lean:ORCHARD_LEAN_RECOVERY_REJECTED_RANGE_FIXTURE_OUT"
  "Recovery.RejectedTrace.Fixture.lean:$FIXTURES/Recovery/RejectedTrace/Fixture.lean:ORCHARD_LEAN_RECOVERY_REJECTED_TRACE_FIXTURE_OUT"
  "Recovery.RejectedEquation.Fixture.lean:$FIXTURES/Recovery/RejectedEquation/Fixture.lean:ORCHARD_LEAN_RECOVERY_REJECTED_EQUATION_FIXTURE_OUT"
  "Recovery.RejectedOpening.Fixture.lean:$FIXTURES/Recovery/RejectedOpening/Fixture.lean:ORCHARD_LEAN_RECOVERY_REJECTED_OPENING_FIXTURE_OUT"
)

# The committed captures must be exactly the pinned list above. Without this, a new or renamed
# capture would compile under `FixtureCheck` while matching no fixtures.yml filter path and no
# entry here: carried in the tree as a "capture" that nothing regenerates. Every committed
# capture must also open with the exporter's header, so a hand-written file cannot pose as
# generated output. The check runs in both directions: files named `Fixture.lean` must equal
# the pinned list, and, because that name is only a convention, every `.lean` under the
# fixtures directory that carries the exporter's header must be in the pinned list, whatever
# it is named.
EXPORTER_HEADER_RE='^-- Auto-generated by halo2 `dump_hinoki_lean_fixture_(honest|rejected)`\. Do not edit by hand\.$'
check_artifact_set() {
  local committed expected f
  committed=$(find "$FIXTURES" -type f -name 'Fixture.lean' | LC_ALL=C sort)
  expected=$(printf '%s\n' "${pairs[@]}" | cut -d: -f2 | LC_ALL=C sort)
  if [[ "$committed" != "$expected" ]]; then
    echo "VIOLATION: committed captures do not match the pinned regeneration list:" >&2
    diff <(printf '%s\n' "$expected") <(printf '%s\n' "$committed") >&2 || true
    exit 1
  fi
  while IFS= read -r f; do
    if ! head -n 1 "$f" | grep -qE "$EXPORTER_HEADER_RE"; then
      echo "VIOLATION: $f lacks the exporter's header" >&2
      exit 1
    fi
  done <<< "$committed"
  while IFS= read -r f; do
    if head -n 1 "$f" | grep -qE "$EXPORTER_HEADER_RE"; then
      if ! grep -qxF "$f" <<< "$expected"; then
        echo "VIOLATION: $f carries the exporter's header but is not in the pinned regeneration list" >&2
        exit 1
      fi
    fi
  done < <(find "$FIXTURES" -type f -name '*.lean' | LC_ALL=C sort)
  echo "captures match the pinned regeneration list, with the exporter's header."
}

# The header of a module on a file that the exporter wrote, by a rule that knows nothing of the
# capture: the exporter's first line stays first, `module` follows it, every `import` becomes a
# `public import`, and what comes after the imports stands in an exposed public section. It
# fails on a file that does not open with the exporter's line, its imports and an empty line.
as_module() {
  awk '
    NR == 1 { print; print "module"; print ""; next }
    !body && /^import / { print "public " $0; imports = 1; next }
    !body {
      if ($0 != "" || !imports) exit 1
      print ""; print "@[expose] public section"; print ""; body = 1; next
    }
    { print }
    END { if (!body) exit 1 }
  ' "$1"
}

mode=check
key_out=
while [[ $# -gt 0 ]]; do
  case "$1" in
    --check-set)
      check_artifact_set
      exit 0
      ;;
    --update) mode=update ;;
    --key)
      key_out=${2:?--key needs a path}
      # The script works from the repository root, so a relative path is taken from where the
      # caller was, as they wrote it.
      [[ "$key_out" == /* ]] || key_out="$invocation_dir/$key_out"
      shift
      ;;
    *)
      echo "usage: $0 [--check-set | --update] [--key PATH]" >&2
      exit 2
      ;;
  esac
  shift
done

if [[ "$mode" == check ]]; then
  check_artifact_set
fi

if [[ -n "${REGEN_WORK_DIR:-}" ]]; then
  WORK_DIR=$REGEN_WORK_DIR
  mkdir -p "$WORK_DIR"
else
  WORK_DIR=$(mktemp -d)
  trap 'rm -rf "$WORK_DIR"' EXIT
fi

# Clone (or reuse) the Orchard source tree and force it to exactly the pinned commit.
# `git clean` keeps target/ so a reused REGEN_WORK_DIR stays warm.
prepare_orchard() {
  local dest="$WORK_DIR/orchard"
  # The checkout slot must be a directory that the work dir owns: a symlink here would aim the
  # hard reset and clean below at whatever it points to.
  if [[ -L "$dest" ]]; then
    echo "VIOLATION: $dest is a symlink; the work dir must own its checkout" >&2
    exit 1
  fi
  if [[ ! -d "$dest/.git" ]]; then
    echo "Cloning orchard from $ORCHARD_URL"
    git clone --quiet "$ORCHARD_URL" "$dest"
  fi
  if ! git -C "$dest" cat-file -e "${ORCHARD_COMMIT}^{commit}" 2>/dev/null; then
    git -C "$dest" fetch --quiet origin "refs/heads/$ORCHARD_BRANCH" || true
  fi
  if ! git -C "$dest" cat-file -e "${ORCHARD_COMMIT}^{commit}" 2>/dev/null; then
    # The branch is movable: a force-push leaves the pinned SHA unreachable from it. GitHub
    # serves any pushed commit by full SHA, so fetch the pin itself before giving up.
    git -C "$dest" fetch --quiet origin "$ORCHARD_COMMIT" || true
  fi
  if ! git -C "$dest" cat-file -e "${ORCHARD_COMMIT}^{commit}" 2>/dev/null; then
    echo "VIOLATION: pinned orchard commit $ORCHARD_COMMIT is neither on $ORCHARD_BRANCH nor fetchable by SHA from $ORCHARD_URL" >&2
    exit 1
  fi
  git -C "$dest" checkout --quiet --detach "$ORCHARD_COMMIT"
  git -C "$dest" reset --hard --quiet "$ORCHARD_COMMIT"
  git -C "$dest" clean -fdxq --exclude=target
  if [[ "$(git -C "$dest" rev-parse HEAD)" != "$ORCHARD_COMMIT" ]]; then
    echo "VIOLATION: orchard is not at pinned commit $ORCHARD_COMMIT" >&2
    exit 1
  fi
  if [[ -n "$(git -C "$dest" status --porcelain)" ]]; then
    echo "VIOLATION: orchard working tree is not clean at the pinned commit" >&2
    exit 1
  fi
  echo "orchard is at commit $ORCHARD_COMMIT."
}

prepare_orchard
orchard_dir="$WORK_DIR/orchard"

# Orchard pins its Halo 2 dependency through the canonical zcash/halo2 URL. Assert that its
# lockfile resolves exactly the commit pinned above, so that a refresh of either side stops
# this script instead of silently capturing against other verifier sources.
lock_entry=$(grep -A2 '^name = "halo2_proofs"$' "$orchard_dir/Cargo.lock")
expected_entry='name = "halo2_proofs"
version = "'"$HALO2_VERSION"'"
source = "git+'"$HALO2_URL"'?rev='"$HALO2_COMMIT"'#'"$HALO2_COMMIT"'"'
if [[ "$lock_entry" != "$expected_entry" ]]; then
  echo "VIOLATION: Orchard's lockfile does not resolve the pinned Halo 2 commit:" >&2
  echo "$lock_entry" >&2
  exit 1
fi
echo "Cargo.lock resolves zcash/halo2 commit $HALO2_COMMIT through the canonical URL."

# The fixtures are runs of the verifier on the key whose digest Orchard pins. Assert that
# `PinnedKey.lean` names that digest, which every fixture is proved to carry.
pinned_digest=$(od -An -v -tx1 "$orchard_dir/src/circuit_data/circuit_description_ironwood_recovery" | tr -d ' \n')
if ! grep -qF "def pinnedKeyDigest : String := \"$pinned_digest\"" "$FIXTURES/Recovery/PinnedKey.lean"; then
  echo "VIOLATION: $FIXTURES/Recovery/PinnedKey.lean does not name Orchard's pinned key digest $pinned_digest" >&2
  exit 1
fi
echo "PinnedKey.lean names Orchard's pinned Recovery key digest."

# Install Orchard's pinned toolchain (mirrors fixtures.yml), then run every driver in one pass:
# the ones that export a capture, the one that exports the key, and the check of the exporters'
# modes. The verifier runs on the stored proof, so no driver needs a prover or a seed.
if command -v rustup >/dev/null 2>&1; then
  (cd "$orchard_dir" && rustup show >/dev/null)
fi

# Start from an empty output directory. A reused REGEN_WORK_DIR still holds the files of its
# last run, and a driver that wrote nothing would otherwise be compared on those.
out_dir="$WORK_DIR/out"
if [[ -L "$out_dir" ]]; then
  echo "VIOLATION: $out_dir is a symlink; the work dir must own its outputs" >&2
  exit 1
fi
rm -rf "$out_dir"
mkdir -p "$out_dir"
outputs=()
for pair in "${pairs[@]}"; do
  outputs+=("${pair##*:}=$out_dir/${pair%%:*}")
done
outputs+=("ORCHARD_HINOKI_RECOVERY_KEY_OUT=$out_dir/recovery.key")

# Build into the checkout's own target directory. A directory shared with another Orchard
# checkout, through CARGO_TARGET_DIR or Cargo's configuration, can hold a test binary of that
# checkout which Cargo takes for this one, and the run would then not be of the pinned sources.
(
  cd "$orchard_dir" &&
    env "${outputs[@]}" \
      cargo test --release --locked --lib --features recovery-fingerprint \
      --target-dir "$orchard_dir/target" \
      circuit::recovery::fingerprint::recovery_fingerprint -- --nocapture
)

status=0
for pair in "${pairs[@]}"; do
  exported="$out_dir/${pair%%:*}"
  generated="$exported.module"
  rest=${pair#*:}
  committed=${rest%%:*}
  if [[ ! -f "$exported" ]]; then
    echo "VIOLATION: capture run did not produce $exported" >&2
    status=1
    continue
  fi
  if ! as_module "$exported" > "$generated"; then
    echo "VIOLATION: $exported does not open as the exporter's files do" >&2
    status=1
    continue
  fi
  if [[ "$mode" == update ]]; then
    mkdir -p "$(dirname "$committed")"
    cp "$generated" "$committed"
    echo "UPDATED: $committed"
  elif [[ ! -f "$committed" ]]; then
    echo "VIOLATION: committed fixture $committed is missing" >&2
    status=1
  elif cmp -s "$generated" "$committed"; then
    echo "OK: $committed matches the regenerated capture, as a module, byte for byte."
  else
    echo "VIOLATION: $committed differs from the regenerated capture ($generated)" >&2
    status=1
  fi
done

if [[ ! -f "$out_dir/recovery.key" ]]; then
  echo "VIOLATION: the run did not write the Recovery key" >&2
  status=1
elif [[ -n "$key_out" ]]; then
  mkdir -p "$(dirname "$key_out")"
  cp "$out_dir/recovery.key" "$key_out"
  echo "Recovery key: $key_out ($(wc -c < "$key_out" | tr -d ' ') bytes)."
fi

if [[ $status -eq 0 && "$mode" == update ]]; then
  check_artifact_set
  echo "fingerprint fixtures: updated. Update the digests in $FIXTURES/MANIFEST.tsv."
elif [[ $status -eq 0 ]]; then
  echo "fingerprint fixtures: all committed captures match."
fi
exit $status
