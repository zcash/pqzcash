-- This module is the root of the `PQZcash` library: its sole import root, so `lake build PQZcash`
-- is exactly this file's transitive closure. It is a build entry point, not a re-export surface.
-- Import here the modules that should be built as part of the library.
--
-- `PQZcash.TrustBoundary` is the library-wide census of what each pinned declaration trusts, so
-- the modules it imports in order to name their declarations are part of this closure too. The
-- census machinery's own regression tests, which forge declarations, are kept out of it in the
-- `MetaCheck` target, and `scripts/check_build_coverage.sh` asserts in CI that every module file
-- in the package is reachable from some default target.

import PQZcash.TrustBoundary
