#!/usr/bin/env bash
# Compare against an exact revision of zakura-core/common. Set COMMON_SRC to
# a local Git checkout containing that revision to avoid a network fetch.
# Optional arguments are additional total oracle query limits in decimal.
set -euo pipefail
cd "$(dirname "$0")/.."
pin=a71b2fe4381f7d80ca62083b8b0bb8b1fc1c08a6
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir "$work/common" "$work/answers"
if [[ -n ${COMMON_SRC:-} ]]; then
  git -C "$COMMON_SRC" archive "$pin" | tar -x -C "$work/common"
else
  git -C "$work/common" init -q
  git -C "$work/common" fetch --depth 1 https://github.com/zakura-core/common.git "$pin"
  git -C "$work/common" checkout -q --detach "$pin"
fi

# The test module needs access to private circuit fields. Add it only to
# the disposable copy. The upstream tests still check the original pins.
src="$work/common/crates/hinoki/src"
tests="$src/proof/tests"
sed -i 's/^    columns: Vec<Vec<InstanceValue>>,/    pub(crate) columns: Vec<Vec<InstanceValue>>,/' \
  "$src/instance.rs"
sed -i 's/^    fn scheduled_gates(/    pub(crate) fn scheduled_gates(/' \
  "$src/circuit/binary_circuit/mod.rs"
cp scripts/hinoki-common.rs "$tests/pqzcash.rs"
printf '\n#[path = "pqzcash.rs"]\nmod pqzcash;\n' >> "$tests/known_answers.rs"
(
  cd "$work/common"
  unset HALO2_HINOKI_TEST_GENERATE_NEW_PROOFS
  HINOKI_OUT="$work/answers" cargo test --locked --release -p zakura-hinoki --lib \
    -- proof::tests::known_answers pcs::beep::fixed_mask::tests \
    pcs::beep::tests::a_fold_raise pcs::beep::tests::an_opening_verifies_only_with_the_raise_it_was_made_with
)
lake build --wfail --no-cache PQZcash.Hinoki.Fixtures.CommonCheck
lake env lean --run PQZcash/Hinoki/Fixtures/CommonCheck.lean "$work/answers" "$@"
