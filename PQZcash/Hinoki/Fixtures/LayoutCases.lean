module

public import PQZcash.Hinoki.Beep.Policy
-- `lean --run` interprets `main`, which takes the compiled code of what it calls from these.
meta import PQZcash.Hinoki.Beep.Policy

@[expose] public section

/-!
# Cases of the layouts, for halo2 to recompute

`PQZcash/Hinoki/Layout.lean` and `PQZcash/Hinoki/Beep/Policy.lean` follow halo2's key generation
by reading it, and the specification has no formula to check them against. This program prints
what they give on a grid of parameters, one case to a line:

```text
lake env lean --run PQZcash/Hinoki/Fixtures/LayoutCases.lean
```

`scripts/check-layouts-against-halo2.py` gives the lines to halo2's own functions, compiled from
the pinned source, which recompute each case. CI runs it (`.github/workflows/fixtures.yml`).

A line is a kind, the parameters, a bar, and what Lean computes, which is `none` where key
generation refuses the parameters:

* `layout`: the logarithms of the rows and of the columns of the first grid, the witness bits,
  the messages, the products and the gate rounds of the masked Pallas reduction, the bits of a
  column of the bridge, the bits of the arithmetic witness, the rounds of the binary circuit's
  sumcheck, its gates, and whether the proofs of work are compact. A number that is absent is
  `-1`. After the bar: the logarithm of the columns of the grid that the layout widens to, the
  columns that the folds are over, the words of the witness and its pads, the words of the
  witness and its masks, the lengths of the BitZ reduction stream and of the opening stream
  before BEEP's part, and the length and the masks of the Pallas stream.
* `policy`: the logarithm of the words of the grid, the logarithms of the two inverse rates, the
  folds of the second level, the bits of work of a query, the two explicit slacks, which are 0
  for the default, and the words of the witness and its masks. After the bar: the logarithm of
  the committed message, the 6 bytes of the frame, the field elements disclosed, and for the two
  levels the queries, the list bounds, and the bits of work of a fold and of a batch, and then
  the least and the greatest lengths of BEEP's part of a proof.

The grids go past the ranges that key generation takes on each side, so that the refusals are
compared as well.
-/

open PQZcash.Hinoki PQZcash.Hinoki.Beep

/-- A number that may be absent, as a case spells it. -/
def caseNumber : Option ℕ → String
  | some n => toString n
  | none => "-1"

/-- The case of the layouts at one point of the grid. -/
def layoutCase (logRows logColumns witnessBits : ℕ) (pallas : PallasLayout) (columnBits : ℕ)
    (arithmeticBits binaryArity : Option ℕ) (gates : ℕ) (compact : Bool) : String :=
  let grid : Grid := { logRows := logRows, logColumns := logColumns }
  let layout :=
    if grid.valid then BitzLayout.new? grid witnessBits pallas columnBits arithmeticBits
    else none
  let result :=
    match layout with
    | none => "none"
    | some l =>
      let masks := BinaryMasks.ofLayout l binaryArity
      let lengths := masks.proofLengths l gates compact
      s!"{l.grid.logColumns} {l.activeColumns} {l.endWord} {masks.committedWords} \
        {lengths.reduction} {lengths.openingPrefix} {pallas.proofLength} {pallas.words}"
  s!"layout {logRows} {logColumns} {witnessBits} {pallas.messages} {pallas.products} \
    {pallas.gateRounds} {columnBits} {caseNumber arithmeticBits} {caseNumber binaryArity} \
    {gates} {if compact then 1 else 0} | {result}"

/-- The case of the opening's policy at one point of the grid. -/
def policyCase (logWords first second fold work firstSlack secondSlack dataWords : ℕ) : String :=
  let slacks : Option Slacks :=
    if firstSlack == 0 && secondSlack == 0 then none
    else some { first := firstSlack, second := secondSlack }
  let result :=
    match Policy.new? logWords first second work fold dataWords slacks with
    | none => "none"
    | some p =>
      let lengths := p.openingLengths 0
      let a := p.firstSecurity
      let b := p.secondSecurity
      let frame := String.intercalate " " (p.frame.toList.map fun (byte : UInt8) =>
        toString byte.toNat)
      s!"{p.packedLog} {frame} {p.viewCount} {a.queries} {b.queries} {a.list} {b.list} \
        {a.foldWork} {b.foldWork} {a.batchWork} {b.batchWork} \
        {lengths.fixed + 32 * lengths.minHashes} {lengths.fixed + 32 * lengths.maxHashes}"
  s!"policy {logWords} {first} {second} {fold} {work} {firstSlack} {secondSlack} {dataWords} | \
    {result}"

/-- Print the cases of both grids. -/
def main : IO Unit := do
  let out ← IO.getStdout
  for logRows in [6, 7, 12, 16, 18] do
    for logColumns in [0, 3, 6, 9] do
      for witnessBits in [1, 100000, 3702958, 30000000] do
        for (messages, products, gateRounds) in
            [(5, 1, 2), (20, 3, 4), (93, 12, 15), (200, 40, 20)] do
          for columnBits in [0, 1, 58, 63, 64] do
            for arithmeticBits in [none, some 0, some 1, some 2883584, some 9999999] do
              for binaryArity in [none, some 0, some 20] do
                for gates in [0, 1, 1049872] do
                  for compact in [false, true] do
                    out.putStrLn <| layoutCase logRows logColumns witnessBits
                      { messages := messages, products := products, gateRounds := gateRounds }
                      columnBits arithmeticBits binaryArity gates compact
  for logWords in [9, 10, 12, 15, 16, 18, 19] do
    for first in [3, 4, 5, 6, 7, 8] do
      for second in [4, 5, 6, 7, 8, 9] do
        for fold in [2, 3, 4, 5] do
          for work in [0, 18, 24, 25] do
            for (firstSlack, secondSlack) in
                [(0, 0), (8, 8), (14, 10), (10, 14), (14, 14), (11, 9), (15, 10)] do
              for dataWords in [1, 30231, 33427, 200000] do
                out.putStrLn <|
                  policyCase logWords first second fold work firstSlack secondSlack dataWords
