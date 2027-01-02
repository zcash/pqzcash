# Hinoki trace coverage

The release quantifies over accepted decoded records. A successful native run
is an evaluation of that predicate. It does not create a kernel theorem about
the contents of a directory. The recorder is a separate Rust program with its
own provenance and synthetic inputs.

## Identities and geometry

The recorder is pinned to [Common `2e9acf38a`](https://github.com/zakura-core/common/commit/2e9acf38ad5385820af123b284ded865e596f3e2).
For synthetic case 1 and tape 1 the serial recorder produces a 58,164-byte
JS2 proof and a 54,502-byte KS authorization proof. Each matches the same
production recipe run with recording disabled.
The earlier verifier reader at `7dc1a629` uses different hashing. The new
[section derivation](../Spec/Keygen/Preprocess.lean) reconstructs the personalized
64 KiB chunks, section order, placement, instance shape, relation digest,
key digest and independent Orchard pin. It checks the six-byte frame separately.

| Quantity | JS2 | KS authorization |
| --- | ---: | ---: |
| Field bits | 3,792,238 | 357,139 |
| Rows log, grid log, binary start | 16, 22, 2,168,353 | 14, 20, 189,084 |
| Equation log, degree, gate rounds | 15, 5, 15 | 11, 2, 11 |
| Pallas factor groups | 2, 3, 4, 5, 3 | 2 |
| Column bits, folds, fold bits | 58, 74, 80 | 55, 32, 78 |
| Binary gate log, product log, temporary layers | 21, 21, 0 | 18, 17, 0 |
| Witness words, binary masks including trace packing | 30,049 + 838 | 2,941 + 724 |
| Active, commitment size, occupied | 30,887 / 65,536 / 34,048 | 3,665 / 8,192 / 6,784 |
| Occupied blocks of 128, payload start | 266 / 3,161 | 53 / 3,119 |
| Live draws, copy groups | 2,082 / 690 | 1,624 / 232 |
| Frame in decimal | 240 18 4 118 3 56 | 237 13 4 84 3 55 |
| Positions, queries, binding samples at level 0 | 262,144 / 32 / 2 | 8,192 / 54 / 2 |
| Positions, queries, binding samples at level 1 | 131,072 / 25 / 2 | 8,192 / 32 / 2 |
| DEEP counts by fold | 3 3 3 3 / 3 2 2 | 3 3 3 3 / 2 2 2 |
| Fold, batch, query bits | 15 13 18 / 15 9 18 | 13 10 13 / 12 9 13 |
| Disclosed words | 1,009 | 1,195 |

## What acceptance checks

[The composition proof](Internal/Bundle.lean) connects the key, witness, prover
and publication checks over one public instance and one grid. The release
theorem applies to any accepted decoded capture for either circuit.

| Stage | Checked evidence |
| --- | --- |
| Key | Compiled sections, binary expansion, dimensions, [fixed placement](../Spec/Keygen/FixedMask.lean), [capacity](Internal/Policy.lean) and Orchard pin |
| Witness | Assignment from selected advice, public instance, binary inputs and slot program, followed by field and binary constraints |
| Prover | Seed expansion, packed words, masked messages, private table reductions, BEEP commitments, openings and transcript replay |
| Publication | Full recorded rows, omitted lane on the wire, exact proof bytes and reported verifier status |

## Exact limits

* [Assembly](../Spec/Keygen/Assembly.lean) checks HAS1 syntax, dimensions, fixed
  dictionaries, lookups, permutations, delegated cells and binding candidates.
  Row specialization, alias resolution, advice elimination and reverse maps,
  inlining, product factoring, lookup conversion, assignment program generation,
  slot allocation, gate generation, separated placement synthesis and fallback
  recompilation have no compiler proof. Placement and expanded gates are
  validated as supplied inputs. [The allocation check](../Spec/Keygen/Intervals.lean)
  derives the union of the field views, the bound region, the word-addition extent,
  row rounding and the binary-only suffix. It reconciles the wire intervals in
  both binding lists. No high-level transaction semantics are claimed.
* The success predicate checks one attempt. It rejects malformed records and
  unsupported paths. It does not classify failed witness construction, fatal
  errors or exhausted callers. The production recipes do not retry. [Capacity](Internal/Policy.lean)
  reserves 16 words at key construction. Each first-level BEEP fold rejects a
  zero challenge. The second level has no such guard. Circuit work uses u64 nonces.
  Only JS2 encodes the BitZ and ring-switch work nonces in two bytes. Concrete prime
  rejection and fp64 rejection sampling are checked. Controlled tests exercise
  coordinate redraws, exhaustion, the zero guard, omitted lanes and the first
  valid nonce rule. Scripted failure captures are open.
* The recorder supplies the verifier result. File loading, recording and
  native execution remain trusted. The checks establish no relation between
  the distribution of seeded runs and a zero-knowledge game. Transport
  hashes support reproducibility only.
