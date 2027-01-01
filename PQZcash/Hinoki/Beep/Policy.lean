module

public import PQZcash.Hinoki.Layout
public import PQZcash.Hinoki.Merkle
public import PQZcash.Hinoki.Proof

@[expose] public section

/-!
# The parameters of the BEEP opening

BEEP opens the witness commitment in two levels of folds. A key fixes its parameters, and the
parameters fix how many field elements, nonces and Merkle hashes the opening sends. So they fix
the lengths of the opening stream that a verifier takes (`PQZcash/Hinoki/Proof.lean`).

`Policy` is those parameters, as `Policy` in `halo2_proofs/src/plonk/hinoki/pcs/beep/mod.rs`
holds them. `Policy.new?` is key generation's `Policy::new`, which refuses parameters outside
its ranges, and `Policy.openingLengths` is `accepts_proof_len`.

## The frame

A key carries the parameters as a frame of 6 bytes, which the transcripts absorb
(`writeups/PIOP.md`, "Witness commitment"): "The opening frame holds the packed message logarithm
with its two top bits set, the query work bits, and the fold logarithm and inverse-rate logarithm
of each BEEP level. For an explicit Johnson slack `2^-p`, the high nibble of the rate byte is
`p - 7`." `Policy.frame` writes it, and `Policy.ofFrame?` reads a policy back from a frame and the
number of words that hold the witness and its masks, which the frame does not carry.

## The numbers

The specification gives two of the numbers: at a level with `b` positions outside the agreement
threshold and a list bound of `L`, a fold challenge carries `⌈log₂ (b + 1 + 2 L)⌉` bits of work
and a batching challenge `⌈log₂ L⌉` ("BEEP opening"). Of the others it says that they "are
derived from the profile in integer arithmetic". So the thresholds, the list bounds and the
numbers of queries and of samples follow the Rust alone: `default_johnson`, `johnson`,
`independent_queries`, `distinct_queries` and `Policy::security`, and `sibling_bounds` in
`halo2_proofs/src/plonk/hinoki/pcs/commitment.rs`.

## What is checked

Nothing here is proved about these numbers: that they give the opening its soundness is not
stated. They are compared with the Rust, in three ways.

* `scripts/check-layouts-against-halo2.py` has halo2's own functions, cut from the pinned source,
  recompute what `Policy.new?` gives on a grid of parameters
  (`PQZcash/Hinoki/Fixtures/LayoutCases.lean`): whether there is a policy, its frame, its
  numbers, and the lengths that it takes. CI runs it.
* `§ The tests of the Rust` has the cases of the Rust's unit tests, which the kernel checks. One
  of them is the frame of the Recovery key. It ends with one case of the grid, which fixes two
  numbers that the Rust's tests leave free.
* `§ The siblings of small trees` compares `siblingBounds` with what the Merkle check of
  `PQZcash/Hinoki/Merkle.lean` takes from a proof, for every set of leaves of a tree of 2, 4
  or 8.
-/

namespace PQZcash.Hinoki.Beep

/-- The least integer whose square is at least `x`. -/
def ceilSqrt (x : ℕ) : ℕ := if x.sqrt * x.sqrt = x then x.sqrt else x.sqrt + 1

/-! ## Thresholds and queries -/

/-- An interleaved code (`Code`): a message of `2 ^ messageLog` words in rows of `2 ^ lanesLog`
lanes, each lane encoded at the rate `2 ^ -logInvRate`. -/
structure Code where
  /-- The base-two logarithm of the number of words of the message. -/
  messageLog : ℕ
  /-- The base-two logarithm of the number of lanes of a row. -/
  lanesLog : ℕ
  /-- The base-two logarithm of the inverse of the rate. -/
  logInvRate : ℕ
  deriving DecidableEq

/-- The number of positions of a codeword, which are the leaves of its Merkle tree. -/
def Code.positions (c : Code) : ℕ := 2 ^ (c.messageLog - c.lanesLog + c.logInvRate)

/-- The number of lanes of a row. -/
def Code.lanes (c : Code) : ℕ := 2 ^ c.lanesLog

/-- An agreement threshold of a code, by what it leaves: the positions outside it, and the bound
on the list of codewords within it. -/
structure Threshold where
  /-- The number of positions outside the agreement threshold. -/
  outside : ℕ
  /-- The bound on the number of codewords that agree with a word at the threshold. -/
  list : ℕ
  deriving DecidableEq

/-- The default threshold, for the rate `r = 2 ^ -logInvRate` and the slack `s = 2 ^ -8`
(`default_johnson`). The agreement fraction is `√r + s`. The positions outside it are
`⌊(1 - √r - s) positions⌋`, and the list bound is `⌈1 / ((√r + s) ^ 2 - r)⌉`. Both are computed
in integers: everything is scaled by `2 ^ 8`, so that one square root is the only part that is
not rational. -/
def defaultJohnson (positions logInvRate : ℕ) : Threshold where
  outside := (255 * positions - ceilSqrt ((positions * positions) <<< (16 - logInvRate))) >>> 8
  list := divCeil (ceilSqrt (1 <<< (50 - logInvRate)) - 1 <<< 16) (1 <<< (18 - logInvRate) - 1)

/-- The threshold for an explicit slack of `2 ^ -slackLog` (`johnson`). The agreement count is
`⌈√(positions * dimension)⌉ + ⌈positions / 2 ^ slackLog⌉`, and the other positions are outside
it. Two codewords agree at fewer than `dimension` rows, which bounds the number of codewords that
each agree with a word at `agreement` rows. -/
def johnsonAt (code : Code) (dimension slackLog : ℕ) : Threshold :=
  let positions := code.positions
  let agreement := ceilSqrt (positions * dimension) + divCeil positions (2 ^ slackLog)
  let overlap := dimension - 1
  { outside := positions - agreement
    list := positions * (agreement - overlap) / (agreement * agreement - positions * overlap) }

/-- The original profile uses the whole message for the degree bound. -/
def johnson (code : Code) : ℕ → Threshold :=
  johnsonAt code (code.positions >>> code.logInvRate)

/-- The least number of independent queries that all land among `agreement` of the `positions`
with probability at most `2 ^ -bits` (`independent_queries`): the least `q` from 1 on with
`agreement ^ q ≤ positions ^ q / 2 ^ bits`. The number of positions is a power of two.

The Rust compares the length in bits of `agreement ^ q` with `q * log₂ positions - bits`, and
looks at whether `agreement` is a power of two when the two lengths are one apart. That is this
comparison. The Rust's loop has no bound. With fewer than all the positions in agreement it ends
within `bits * positions` steps, which is the fuel here. -/
def independentQueries (positions agreement bits : ℕ) : ℕ :=
  go (bits * positions) 1 agreement
where
  /-- The search from `queries` on, with `power = agreement ^ queries`. -/
  go : ℕ → ℕ → ℕ → ℕ
    | 0, queries, _ => queries
    | fuel + 1, queries, power =>
      if bits ≤ queries * positions.log2 ∧ power ≤ 2 ^ (queries * positions.log2 - bits) then
        queries
      else go fuel (queries + 1) (power * agreement)

/-- The least number of distinct queries for which the chance that all land among `agreement` of
the `positions` is bounded by `2 ^ -requiredBits` (`distinct_queries`). The chance is the product
of `(agreement - i) / (positions - i)`. The bound on it is kept as `mantissa / 2 ^ (64 +
exponent)`, with the mantissa rounded up at each step and then shifted back to 65 bits. If the
agreeing positions run out first, the number is one more than there are. -/
def distinctQueries (positions agreement requiredBits : ℕ) : ℕ :=
  go agreement 0 (2 ^ 64) 0
where
  /-- The search from the query `i`, with the bound on the chance of the queries before it. -/
  go : ℕ → ℕ → ℕ → ℕ → ℕ
    | 0, _, _, _ => agreement + 1
    | fuel + 1, i, mantissa, exponent =>
      let scaled := divCeil (mantissa * (agreement - i)) (positions - i)
      let shift := 64 - scaled.log2
      let mantissa := scaled <<< shift
      let exponent := exponent + shift
      if requiredBits < exponent ∨ (exponent = requiredBits ∧ mantissa = 2 ^ 64) then i + 1
      else go fuel (i + 1) mantissa exponent

/-- The least and the greatest numbers of siblings of a Merkle multiproof. -/
structure SiblingBounds where
  /-- The least number of siblings. -/
  least : ℕ
  /-- The greatest number of siblings. -/
  greatest : ℕ
  deriving DecidableEq

/-- The bounds on the number of siblings of a Merkle multiproof of `queries` distinct leaves among
`leaves`, before the positions are known (`sibling_bounds`). If `a i` nodes at height `i` cover
the queries, the multiproof has `2 * a (i + 1) - a i` siblings at that height, and so
`2 + a 1 + … - queries` in all. A node at height `i` covers at most `2 ^ i` queries, so `a i` is
at least `⌈queries / 2 ^ i⌉`, and it is at most the queries and at most the nodes of the height. -/
def siblingBounds (queries leaves : ℕ) : SiblingBounds :=
  let heights := (List.range (leaves.log2 - 1)).map (· + 1)
  { least := 2 + (heights.map fun i => divCeil queries (2 ^ i)).sum - queries
    greatest := 2 + (heights.map fun i => min queries (leaves >>> i)).sum - queries }

/-- What a level of the opening takes from its code (`Security`). -/
structure Security where
  /-- The number of positions of a codeword. -/
  positions : ℕ
  /-- The bound on the list of codewords within the agreement threshold. -/
  list : ℕ
  /-- The bits of work of a fold challenge. -/
  foldWork : ℕ
  /-- The bits of work of a batching challenge. -/
  batchWork : ℕ
  /-- The number of queries. -/
  queries : ℕ
  /-- The bits that the samples of a fold have to carry together. -/
  foldSampleBits : ℕ
  deriving DecidableEq

namespace Security

/-- The number of samples of a fold to a message of `2 ^ halfLog` words (`fold_samples`): a
sample carries `128 - halfLog` bits. -/
def foldSamples (s : Security) (halfLog : ℕ) : ℕ := divCeil s.foldSampleBits (128 - halfLog)

/-- The number of samples that bind a message of `2 ^ log` words (`binding_samples`). -/
def bindingSamples (s : Security) (log : ℕ) : ℕ := divCeil (128 + 2 * arity s.list) (128 - log)

end Security

/-- **The numbers of a level** (`Policy::security`), for its code, its explicit Johnson slack if
the key gives one, and the bits of work of a query challenge.

With an explicit slack the threshold is `johnson`'s, the queries are counted as distinct, each of
the two levels having half of the error of `2 ^ -128`, and the samples of a fold cover the bound
on the error of a fold where it asks for more than the default (Bloemen–Garreta,
[BEEP: IOPPs from List Decoding with Better Elimination of
Pretenders](https://eprint.iacr.org/2026/2930), Theorem 4.6). Without one the threshold is the
default, and the queries are counted as independent, with one more.

The work of a fold challenge and of a batching challenge are the specification's:
`⌈log₂ (b + 1 + 2 L)⌉` and `⌈log₂ L⌉`. -/
def securityAt (code : Code) (dimension : ℕ) (slackLog : Option ℕ) (queryWork : ℕ) : Security :=
  let positions := code.positions
  let default := defaultJohnson positions code.logInvRate
  let threshold := (slackLog.map (johnsonAt code dimension)).getD default
  let agreement := positions - threshold.outside
  let defaultSampleBits := 128 + 3 * (128 + arity default.list) + 2 * arity (default.outside + 1)
  { positions := positions
    list := threshold.list
    foldWork := arity (threshold.outside + 1 + 2 * threshold.list)
    batchWork := arity threshold.list
    queries :=
      if slackLog.isSome then distinctQueries positions agreement (129 - queryWork)
      else independentQueries positions agreement (128 - queryWork) + 1
    foldSampleBits :=
      if slackLog.isSome then
        max defaultSampleBits
          (128 + 3 * (128 + arity threshold.list) - 2 * (threshold.outside + 1).log2)
      else defaultSampleBits }

/-- The original profile takes the full code dimension at both levels. -/
def security (code : Code) : Option ℕ → ℕ → Security :=
  securityAt code (code.positions >>> code.logInvRate)

/-! ## The policy -/

/-- A level of folds (`Level`). -/
structure Level where
  /-- The base-two logarithm of the number of lanes of a row, which is the number of folds. -/
  lanesLog : ℕ
  /-- The base-two logarithm of the inverse of the rate. -/
  inverseRateLog : ℕ
  deriving DecidableEq

/-- The code of a level over a message of `2 ^ log` words (`params`). -/
def Level.code (level : Level) (log : ℕ) : Code where
  messageLog := log
  lanesLog := level.lanesLog
  logInvRate := level.inverseRateLog

end Beep

/-- The explicit Johnson slacks of the two levels of an opening, each as `p` for `2 ^ -p`. -/
structure Beep.Slacks where
  /-- The slack of the first level. -/
  first : ℕ
  /-- The slack of the second level. -/
  second : ℕ
  deriving DecidableEq

/-- The parameters of the BEEP opening (`Policy`). -/
structure Beep.Policy where
  /-- The base-two logarithm of the number of words of the committed message. -/
  packedLog : ℕ
  /-- The first level, of 4 folds. -/
  first : Beep.Level
  /-- The second level. -/
  second : Beep.Level
  /-- The bits of work of a query challenge. -/
  queryWork : ℕ
  /-- The explicit Johnson slacks of the two levels, if the key gives them. -/
  slackLogs : Option Slacks
  /-- The number of words that hold the witness and its masks. -/
  dataWords : ℕ
  deriving DecidableEq

namespace Beep.Policy

/-- The base-two logarithm of the number of words of the message after the first level's
folds. -/
def secondLog (p : Policy) : ℕ := p.packedLog - p.first.lanesLog

/-- The base-two logarithm of the number of words of the final message (`final_log`). -/
def finalLog (p : Policy) : ℕ := p.packedLog - (p.first.lanesLog + p.second.lanesLog)

/-- The numbers of the first level, over the committed message. -/
def firstSecurity (p : Policy) : Security :=
  security (p.first.code p.packedLog) (p.slackLogs.map (·.first)) p.queryWork

/-- The numbers of the second level, over the message that the first level folds to. -/
def secondSecurity (p : Policy) : Security :=
  security (p.second.code p.secondLog) (p.slackLogs.map (·.second)) p.queryWork

/-- The field elements that the folds of a level send, from a message of `2 ^ log` words: for
each fold, two for each of its samples and two more. -/
def foldViews (s : Security) (log lanesLog : ℕ) : ℕ :=
  ((List.range lanesLog).map fun i => 2 * s.foldSamples (log - 1 - i) + 2).sum

/-- **The number of field elements that the opening discloses** (`view_count`): the 2 binding
samples of the proof's header, and what the opening stream holds. Each level sends the field
elements of its folds and the rows that it queries. The first then sends the samples that bind
the message it folded to. The second leaves out one lane of each row, and sends the final
message. -/
def viewCount (p : Policy) : ℕ :=
  let first := p.firstSecurity
  let second := p.secondSecurity
  2 + foldViews first p.packedLog p.first.lanesLog + first.queries * 2 ^ p.first.lanesLog
    + second.bindingSamples p.secondLog
    + foldViews second p.secondLog p.second.lanesLog
    + second.queries * (2 ^ p.second.lanesLog - 1) + 2 ^ p.finalLog

/-- **The lengths of the opening stream that the key takes** (`accepts_proof_len`), for a stream
that holds `before` bytes before BEEP's part. BEEP's part has the field elements of `viewCount`
but the 2 of the proof's header, of 16 bytes each, two nonces of 8 bytes for each fold and for
each level, and the root of the second level. Its hashes are a salt for each queried row and the
siblings of the two multiproofs, whose number is within `siblingBounds`. -/
def openingLengths (p : Policy) (before : ℕ) : OpeningLengths :=
  let first := p.firstSecurity
  let second := p.secondSecurity
  let firstSiblings := siblingBounds first.queries first.positions
  let secondSiblings := siblingBounds second.queries second.positions
  { fixed := before + (p.viewCount - 2) * 16
      + 2 * (p.first.lanesLog + p.second.lanesLog + 2) * 8 + 32
    minHashes := first.queries + firstSiblings.least + second.queries + secondSiblings.least
    maxHashes :=
      first.queries + firstSiblings.greatest + second.queries + secondSiblings.greatest }

/-- **The frame of the parameters**, which the transcripts absorb (`frame`): the logarithm of the
committed message with its two top bits set, the bits of work of a query, and for each level its
number of folds and the logarithm of its inverse rate. With explicit slacks of `2 ^ -p`, the high
nibble of a rate's byte is `p - 7`. -/
def frame (p : Policy) : Vector UInt8 6 :=
  let nibble (slack : Option ℕ) : ℕ := (slack.map fun log => (log - 7) <<< 4).getD 0
  #v[UInt8.ofNat (p.packedLog ||| 0xc0), UInt8.ofNat p.queryWork,
    UInt8.ofNat p.first.lanesLog,
    UInt8.ofNat (p.first.inverseRateLog ||| nibble (p.slackLogs.map (·.first))),
    UInt8.ofNat p.second.lanesLog,
    UInt8.ofNat (p.second.inverseRateLog ||| nibble (p.slackLogs.map (·.second)))]

/-- **The policy that key generation builds** (`Policy::new`), from the logarithm of the number of
words of the witness grid, the logarithm of the inverse rate of each of the two levels, the bits
of work of a query, the number of folds of the second level, the number of words that hold the
witness and its masks, and the explicit slacks if there are any.

The committed message is the grid's words, or more if the witness and its masks need more with
the 2048 words of the compact mask's pads. Parameters outside their ranges are refused. So are
parameters with which the 2 binding samples of the proof's header are too few, with which a level
has more queries than positions, or with which the opening discloses more than the pads cover:
more field elements than there are pads, or more words in a lane of the final message than the
pads of the other lanes. -/
def new? (logWords firstRate secondRate queryWork secondFoldLog dataWords : ℕ)
    (slackLogs : Option Slacks) : Option Policy :=
  let policy : Policy := {
    packedLog := max logWords (arity (dataWords + 2048))
    first := { lanesLog := 4, inverseRateLog := firstRate }
    second := { lanesLog := secondFoldLog, inverseRateLog := secondRate }
    queryWork := queryWork
    slackLogs := slackLogs
    dataWords := dataWords }
  let inRange (low high n : ℕ) : Bool := low ≤ n && n ≤ high
  let finalLanes := 2 ^ (policy.packedLog - policy.finalLog)
  if inRange 10 18 policy.packedLog && inRange 4 7 firstRate && inRange 5 8 secondRate
      && inRange 3 4 secondFoldLog && queryWork ≤ 24
      && (slackLogs.map fun logs =>
        inRange 8 14 logs.first && inRange 8 14 logs.second).getD true
      && policy.firstSecurity.bindingSamples policy.packedLog ≤ 2
      && policy.firstSecurity.queries ≤ policy.firstSecurity.positions
      && policy.secondSecurity.queries ≤ policy.secondSecurity.positions
      && divCeil dataWords finalLanes ≤ 2048 - divCeil 2048 finalLanes
      && policy.viewCount ≤ 2048 then
    some policy
  else none

/-- **The policy of a key**, from the frame that the key carries, the logarithm of the number of
words of its witness grid, and the number of words that hold its witness and its masks. It is the
policy that key generation builds from what the frame spells, if the frame of that policy is the
key's. So a frame that key generation does not write gives no policy. -/
def ofFrame? (logWords dataWords : ℕ) (frame : Vector UInt8 6) : Option Policy :=
  let rate (byte : UInt8) : ℕ := byte.toNat % 16
  let slack (byte : UInt8) : ℕ := byte.toNat / 16
  let slackLogs : Option Slacks :=
    if slack frame[3] = 0 ∧ slack frame[5] = 0 then none
    else some { first := slack frame[3] + 7, second := slack frame[5] + 7 }
  (new? logWords (rate frame[3]) (rate frame[5]) frame[1].toNat frame[4].toNat dataWords
    slackLogs).filter (·.frame = frame)

end Beep.Policy

namespace Beep

/-! ## The tests of the Rust

The cases of the unit tests of `halo2_proofs/src/plonk/hinoki/pcs/beep/mod.rs`, which the kernel
checks: `compact_recovery_geometry_matches_the_size_model`,
`smaller_compact_profile_counts_distinct_queries_and_mask_views`,
`default_threshold_and_query_count_are_exact` and
`distinct_query_bound_handles_exact_thresholds_and_exhaustion`. -/

/-- `√(1/64) + 1/256` is `33/256` of the positions. -/
example : defaultJohnson (2 ^ 17) 6 = { outside := 2 ^ 17 - 33 * 2 ^ 9, list := 1009 } := by
  decide +kernel

/-- A square root that is not rational rounds the agreement count up. -/
example : defaultJohnson (2 ^ 12) 5 = { outside := 3355, list := 717 } := by decide +kernel

/-- A fraction that is a power of two meets the target with equality. -/
example : independentQueries 16 8 5 = 5 ∧ independentQueries 16 4 5 = 3 := by decide +kernel

/-- 111 bits, divided by the bits of a query, is 44.99993. -/
example : independentQueries (2 ^ 12) (2 ^ 12 - 3355) 111 = 45 := by decide +kernel

/-- Distinct queries, at a threshold that is met exactly, past it, and when the agreeing positions
run out. -/
example :
    distinctQueries 16 8 1 = 1 ∧ distinctQueries 16 8 2 = 2 ∧ distinctQueries 16 1 10 = 2 := by
  decide +kernel

/-- A policy with the default slack, over a message of `2 ^ 16` words. -/
def testDefaultPolicy : Option Policy := Policy.new? 16 6 7 18 4 33427 none

/-- It has a final message of `2 ^ 8` words, 39 and 34 queries, and 1,496 disclosed field
elements. -/
example :
    testDefaultPolicy.map (fun p =>
      (p.packedLog, p.finalLog, p.firstSecurity.queries, p.secondSecurity.queries, p.viewCount))
      = some (16, 8, 39, 34, 1496) := by
  decide +kernel

/-- The policy of the Recovery key but for its number of words: explicit slacks of `2 ^ -14` and
`2 ^ -10`, over a message of `2 ^ 15` words. -/
def testPolicy : Option Policy :=
  Policy.new? 15 6 8 18 3 30100 (some { first := 14, second := 10 })

/-- Its frame is the frame of the Recovery key, and the same policy with the default slack has
the frame without the high nibbles. -/
example :
    testPolicy.map (·.frame) = some #v[0xcf, 18, 4, 0x76, 3, 0x38]
      ∧ (Policy.new? 15 6 8 18 3 30000 none).map (·.frame)
        = some #v[0xcf, 18, 4, 6, 3, 8] := by
  decide +kernel

/-- The two disclose 1,136 and 1,182 field elements. -/
example :
    testPolicy.map (·.viewCount) = some 1136
      ∧ (Policy.new? 15 6 8 18 3 30000 none).map (·.viewCount) = some 1182 := by
  decide +kernel

/-- The numbers of its two levels: codewords of `2 ^ 17` and `2 ^ 16` positions, 37 and 28
queries, list bounds of 4,780 and 430, 17 and 16 bits of work for a fold, and 13 and 9 for a
batch. -/
example :
    testPolicy.map (fun p =>
      [p.firstSecurity, p.secondSecurity].map fun s =>
        [s.positions, s.queries, s.list, s.foldWork, s.batchWork])
      = some [[2 ^ 17, 37, 4780, 17, 13], [2 ^ 16, 28, 430, 16, 9]] := by
  decide +kernel

/-- The samples of its folds: 6, 6, 5 and 5 at the first level, and 5 at each fold of the
second. -/
example :
    testPolicy.map (fun p =>
      ([14, 13, 12, 11].map p.firstSecurity.foldSamples,
        [10, 9, 8].map p.secondSecurity.foldSamples)) = some ([6, 6, 5, 5], [5, 5, 5]) := by
  decide +kernel

/-- The lengths that it takes. The opening carries 1,134 field elements, 18 nonces and one root,
then 65 salts, and the two trees need from 15 to 434 and from 12 to 312 siblings. -/
example :
    testPolicy.map (·.openingLengths 0) = some
      { fixed := 1134 * 16 + 18 * 8 + 32, minHashes := 65 + 15 + 12,
        maxHashes := 65 + 434 + 312 } := by
  decide +kernel

/-- It takes the shortest and the longest of them, and nothing a hash or a byte away. -/
example :
    let fixed := 1134 * 16 + 18 * 8 + (1 + 65) * 32
    let least := fixed + (15 + 12) * 32
    let greatest := fixed + (434 + 312) * 32
    testPolicy.map (fun p =>
      ([least, greatest].map (p.openingLengths 0).takes,
        [least - 32, least + 1, greatest - 1, greatest + 32].map (p.openingLengths 0).takes))
      = some ([true, true], [false, false, false, false]) := by
  decide +kernel

/-- A slack of `2 ^ -15` is outside the range, and has no policy. -/
example : Policy.new? 15 6 8 18 3 30000 (some { first := 15, second := 10 }) = none := by
  decide +kernel

/-- A case that is not one of the Rust's tests: the parameters of the Recovery key with no work
for a query and with the two slacks exchanged. It is a case of the grid that
`scripts/check-layouts-against-halo2.py` has halo2 recompute, and halo2 gives these numbers.

The Rust's tests leave two numbers free, and this case fixes them. With the distinct queries
counted for `128 - queryWork` bits, and not `129 - queryWork`, there are 43 and 32 of them. And
with the work of a fold from the positions outside the threshold alone, without the list bound,
the second level has 16 bits of it. -/
example :
    (Policy.new? 15 6 8 0 3 30231 (some { first := 10, second := 14 })).map (fun p =>
      (p.viewCount, [p.firstSecurity, p.secondSecurity].map fun s =>
        [s.queries, s.list, s.foldWork, s.batchWork]))
      = some (1283, [[44, 436, 17, 9], [33, 2562, 17, 12]]) := by
  decide +kernel

/-! ## The siblings of small trees

The Rust's `sibling_bounds_match_all_small_multiproofs`, in
`halo2_proofs/src/plonk/hinoki/pcs/commitment.rs`, against the Merkle check of
`PQZcash/Hinoki/Merkle.lean`: for a tree of 2, 4 or 8 leaves and each number of queries,
`siblingBounds` gives the least and the greatest numbers of digests that the check takes from a
proof, over all sets of that many leaves. -/

/-- The number of digests that `Merkle.climb` takes from a proof, for nodes at `positions` and
over `height` heights: what `Merkle.pairUp` takes at each. A node needs one digest at most, so
as many as there are nodes are enough to give it. -/
def testSiblingCount : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | height + 1, positions =>
    let digest : Digest := Vector.replicate 32 0
    match Merkle.pairUp (positions.map (⟨·, digest⟩)) (List.replicate positions.length digest) with
    | some (parents, rest) =>
      positions.length - rest.length + testSiblingCount height (parents.map (·.position))
    | none => 0

/-- The bounds are the least and the greatest counts, for every tree and number of queries. -/
example :
    [1, 2, 3].all (fun height =>
      (List.range (2 ^ height)).all fun k =>
        let counts := ((List.range (2 ^ height)).sublists.filter (·.length = k + 1)).map
          (testSiblingCount height)
        siblingBounds (k + 1) (2 ^ height)
          = { least := counts.foldl min (counts.headD 0), greatest := counts.foldl max 0 })
      = true := by
  decide +kernel

/-! ## The frame of the Recovery key

The frame of the Recovery key spells the policy of the test above, with the key's number of
words. -/

/-- A policy is read back from its frame. -/
example :
    Policy.ofFrame? 15 30231 #v[0xcf, 18, 4, 0x76, 3, 0x38]
      = Policy.new? 15 6 8 18 3 30231 (some { first := 14, second := 10 })
      ∧ (Policy.new? 15 6 8 18 3 30231 (some { first := 14, second := 10 })).isSome = true := by
  decide +kernel

/-- A frame with one slack only, or with another number of folds at the first level than 4, or
without its two top bits, spells no policy. -/
example :
    [#v[0xcf, 18, 4, 0x76, 3, 0x08], #v[0xcf, 18, 5, 0x76, 3, 0x38],
        #v[0x4f, 18, 4, 0x76, 3, 0x38]].map (Policy.ofFrame? 15 30231)
      = [none, none, none] := by
  decide +kernel

end Beep

end PQZcash.Hinoki
