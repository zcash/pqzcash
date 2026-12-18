import PQZcash.TrustBoundary
import PQZcash.Hinoki.Fixtures.Recovery.Honest.TrustBoundary
import PQZcash.Hinoki.Fixtures.Recovery.RejectedInstance.TrustBoundary
import PQZcash.Hinoki.Fixtures.Recovery.RejectedWork.TrustBoundary
import PQZcash.Hinoki.Fixtures.Recovery.RejectedPallasReduction.TrustBoundary
import PQZcash.Hinoki.Fixtures.Recovery.RejectedBitSumcheck.TrustBoundary
import PQZcash.Hinoki.Fixtures.Recovery.RejectedFp64Reduction.TrustBoundary
import PQZcash.Hinoki.Fixtures.Recovery.RejectedRingSwitch.TrustBoundary
import PQZcash.Hinoki.Fixtures.Recovery.RejectedEncoding.TrustBoundary
import PQZcash.Hinoki.Fixtures.Recovery.RejectedRange.TrustBoundary
import PQZcash.Hinoki.Fixtures.Recovery.RejectedTrace.TrustBoundary
import PQZcash.Hinoki.Fixtures.Recovery.RejectedEquation.TrustBoundary
import PQZcash.Hinoki.Fixtures.Recovery.RejectedOpening.TrustBoundary

/-!
# Endpoint-census completeness at the elaborated environment

This module imports every census file and runs `assert_endpoint_census`
(`PQZcash.Meta.EndpointCensus`): each endpoint-named declaration visible here must carry a direct
`assert_axioms`/`assert_computable` pin recorded by an elaborated census entry.  Discovery reads
the environment rather than source text, so a declaration produced by a custom command,
unconventional syntax, or metaprogramming is checked however it was written — the evasions
`scripts/check_endpoint_census.sh`'s line parser cannot see.  The script keeps the wider,
file-tree scope; this target closes the syntax gap inside the census files' import closure.

A new census file (a `TrustBoundary.lean` beside a fixture family, say) must be imported here.
-/

assert_endpoint_census
