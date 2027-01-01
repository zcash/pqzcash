import PQZcash.Hinoki.TraceRefinement.Release
import PQZcash.Hinoki.Spec.Keygen.RelationEval
import PQZcash.Hinoki.TraceRefinement.Check.Layout
import PQZcash.Hinoki.Spec.Keygen.RelationGateRows
import PQZcash.Hinoki.Spec.Keygen.RelationGateEval
import PQZcash.Hinoki.Spec.Keygen.RelationKey

/-! # Checking a capture from disk

The command reads the stock capture directory into the Lean trace records.
It selects the circuit profile from the key domain. Key mode checks
preprocessing, while bundle mode also reads the prover run and checks it
against that key. Relation mode reads the relation of a key as a record. Holds
mode evaluates that record on the grid and the instance of a run, next to the
satisfaction check of the specification. Tables mode compares the tables of the
field sumcheck that the prover of the specification builds on a run with the
tables of the gate of the model. Tie mode runs the key check and the reading of the record
on one key bundle, part by part, as a test of the open proposition `Spec.RelationOfKey`.
-/

open PQZcash.Hinoki.Spec PQZcash.Hinoki.TraceRefinement

private def loadKey (dir : System.FilePath) : IO KeyTrace := do
  let read := fun (name : String) => IO.FS.readBinFile (dir / name)
  let domain ← read "key/domain"
  let some c := [Circuit.js2, .ks].find? (fun c => domain == (profile c).domain.toUTF8)
    | throw (IO.userError "unsupported key domain")
  let grid ← read "key/grid"
  let sections : Sections := ⟨← read "compile/fields", ← read "compile/binary",
    ← read "compile/placement", ← read "compile/optional", readLE grid 16 8⟩
  let key : KeyImage := ⟨domain, ← read "key/shape", grid, ← read "key/frame",
    ← read "key/policy", ← read "key/groups", ← read "key/relation", ← read "key/digest"⟩
  let readPart := fun (name : String) => read ("compile/" ++ name)
  let shapes ← if c == .js2 then readPart "shapes" else pure .empty
  let e : Expansion := ⟨← readPart "counts", ← readPart "inputs", ← readPart "derived",
    ← readPart "gates", ← readPart "additions", ← readPart "address-blocks", shapes⟩
  return ⟨c, ← read "compile/assembled", sections, key, e, ← readPart "program"⟩

private def loadRun (dir : System.FilePath) : IO Run := do
  let read := fun (name : String) => IO.FS.readBinFile (dir / "run" / name)
  let e : Evidence := ⟨← read "pallas-weights",
    ← read "bridge", ← read "forest", ← read "ring-terminal", ← read "ring-masks", ← read "ring-weights",
    ← read "tape", ← read "seeds", ← read "reads", ← read "data",
    ← read "masked", ← read "weights", ← read "physical", ← read "events"⟩
  return ⟨e, ← read "key", ← read "instance", ← read "inputs", ← read "grid",
    ← read "values", ← read "advice",
    ← read "wire", ← read "result", ← read "status"⟩

/-- Compares the events of a run with a shape file of the zero-knowledge model
(`Layout.report`) and prints the report. The key only names the circuit, which must be that of
the shape. It fails on a file that it cannot read, on a run that does not have the
`2 * c + 1` transcripts of a shape of `c` chains, and on a domain label of the run that is
not the label of the model for that chain (`Layout.labelDifferences`), never on a difference
of kinds and lengths: the model is known to differ from the Rust transcript there, and this
mode is not a check of the capture. -/
private def layout (keyDir runDir shape : System.FilePath) : IO UInt32 := do
  let domain ← IO.FS.readBinFile (keyDir / "key" / "domain")
  let name := if domain == (profile .ks).domain.toUTF8 then "ks"
    else if domain == (profile .js2).domain.toUTF8 then "js2" else "unsupported"
  let text ← IO.FS.readFile shape
  unless (text.splitOn "\n").contains s!"circuit {name}" do
    IO.eprintln s!"layout: the key is {name} and the shape is for another circuit"
    return 1
  match Layout.report text (← IO.FS.readBinFile (runDir / "run" / "events")) with
  | .error msg =>
    IO.eprintln s!"layout: {msg}"
    return 1
  | .ok lines =>
    lines.forM IO.println
    match Layout.labelDifferences text (← IO.FS.readBinFile (runDir / "run" / "events")) with
    | .error msg =>
      IO.eprintln s!"layout: {msg}"
      return 1
    | .ok #[] => return 0
    | .ok bad =>
      bad.forM fun line => IO.eprintln s!"layout: label differs, {line}"
      return 1

/-- Checks that a key bundle is the preprocessed pinned key: `checkKey`, which is
`Preprocesses` for its sections and expansion (`Internal.key_iff`) and so compares the digest
of the sections with the pin of the profile. With `pinned = false` nothing is checked, and
the output says so; that is for runs on altered sections. -/
private def pinnedKey (t : KeyTrace) (pinned : Bool) : IO Bool := do
  if !pinned then
    IO.println "The key bundle was NOT compared with the pinned digest (--unpinned)."
    return true
  match checkKey t with
  | .error msg =>
    IO.eprintln s!"rejected {repr t.circuit}: the bundle is not the pinned key: {msg}"
    return false
  | .ok () =>
    IO.println s!"key {repr t.circuit}: the sections have the pinned digest, and the \
      expansion has the expected dimensions (Preprocesses)"
    return true

/-- Reads the relation of a key as data and tests its bounds and dimensions, after checking
that the bundle is the pinned key (`pinnedKey`). It then lists the groups of rows of the gate
of the model (`Relation.gateShape`) and rejects if they are not the counts of the record and
the dimensions of the profile, or if the test `Relation.bitRowsOk` fails. That rejection is a
consistency check of the compiled code against proved statements, not a further filter: once
`checkRelation` accepts at the JS2 or the KS profile it cannot fire (the shape is the counts
of the record by `RelationModel.gateShape_eq`, the dimensions are those `checkRelation`
compared, and `bitRowsOk` follows from a first group of degree 2,
`RelationModel.bitRowsOk_of_groups`). It prints the tests `Relation.extraBits`,
`Relation.subsetsOk` and `Relation.unitOk` and does not reject on them: no bound uses them. -/
private def relation (dir : System.FilePath) (pinned : Bool) : IO UInt32 := do
  let t ← loadKey dir
  unless ← pinnedKey t pinned do return 1
  match checkRelation t.circuit t.sections t.expansion with
  | .error msg =>
    IO.eprintln s!"rejected {repr t.circuit}: {msg}"
    return 1
  | .ok r =>
    IO.println s!"accepted relation {repr t.circuit}: {r.slots.size} slots, {r.limbCount} limbs"
    IO.println s!"  {r.equations.size} equations, {r.products.size} products, \
      {r.publics.size} public cells, {r.bitProducts.size} bit products, \
      {r.selections.size} selections, optional section empty: {r.plain}"
    IO.println s!"  {r.address.size} wires, {r.derived.size} derived, {r.gates.size} gates, \
      {r.productCount} gate products, {r.bindings.size} bindings, {r.additions.size} additions"
    IO.println s!"  {repr r.dimensions}"
    -- The rows of the field sumcheck as the gate of the model lists them, against the counts
    -- of the record and the dimensions of the profile.
    let shape := r.gateShape
    let rounds := shape.foldl (fun m g => max m (ceilLg g.2)) 0
    let degree := (shape.map (·.1)).foldl max 0
    let d := expectedDimensions t.circuit
    let bitRows := r.bitRuns.length
    let selRows := (r.selections.toList.map fun s => 64 * s.rows.size).sum
    let rowsOk := shape == r.groupRows && shape.map (·.1) == d.groups && rounds == d.rounds &&
      degree == d.degree && (shape.map (·.2)).sum == r.products.size + bitRows + selRows
    IO.println s!"  gate groups (degree, rows): {shape}; rounds {rounds}, degree {degree}; \
      equal to the counts of the record and the dimensions of the profile: {rowsOk}"
    IO.println s!"  {r.products.size} rows of products, {bitRows} rows of bit products \
      (runs of one right operand), {selRows} rows of selections; bit products have a first \
      group of degree 2 (bitRowsOk): {r.bitRowsOk}"
    IO.println s!"  every slot of the optional section has width 1 (extraBits): {r.extraBits}"
    IO.println s!"  every entry of a selection side at a mask of several bits is defined by a \
      bit product of two entries of smaller masks (subsetsOk): {r.subsetsOk}"
    IO.println s!"  entry 0 of every selection side is fixed to one by an equation (unitOk): \
      {r.unitOk}"
    unless rowsOk && r.bitRowsOk do
      IO.eprintln s!"rejected {repr t.circuit}: the rows of the gate differ from the record"
      return 1
    IO.println "The record is read by trusted code. Agreement with preprocessing is not proved."
    return 0

/-- Evaluates the relation record of a key on the grid and the instance of a run
(`Relation.evalField`, `Relation.evalFieldExtra`, `Relation.evalBinary`), and the
satisfaction check of the specification on the same run. It accepts when the specification
accepts the run, the gates and the bindings of the record hold, and its equations hold. For a
record with bit products or selections (join-split) the equations are evaluated with those
terms, by `evalFieldExtra`, which decides `RelationModel.PallasHoldsExtra` and accepts what
the field check of the specification accepts.
Before that it checks that the bundle is the pinned key (`pinnedKey`) and that the run names
the digest of that key; with `pinned = false` it checks neither. -/
private def holds (keyDir runDir : System.FilePath) (pinned : Bool) : IO UInt32 := do
  let t ← loadKey keyDir
  let r ← loadRun runDir
  unless ← pinnedKey t pinned do return 1
  if pinned && r.keyDigest != t.key.digest then
    IO.eprintln s!"rejected {repr t.circuit}: the run names another key digest"
    return 1
  let s := t.sections
  let p := profile t.circuit
  match checkRelation t.circuit s t.expansion with
  | .error msg =>
    IO.eprintln s!"rejected {repr t.circuit}: {msg}"
    return 1
  | .ok rel =>
    let spec : Except String Unit := do
      checkField s.fields s.optional p.shapeBytes r.x r.grid r.values
      let offset ← expansionOffset t.circuit s t.expansion
      Binary.evaluate p s t.expansion r.grid r.inputs offset
    let specOk ← match spec with
      | .ok () => pure true
      | .error msg => do
        IO.eprintln s!"the specification rejects the run: {msg}"
        pure false
    let binary := rel.evalBinary r.grid
    IO.println s!"relation {repr t.circuit}: specification accepts the run: {specOk}"
    IO.println s!"  {rel.gates.size} gates and {rel.bindings.size} bindings hold on the grid: \
      {binary}"
    let field ← if rel.plain then do
        let field := rel.evalField (rel.publicCells p.shapeBytes r.x) r.grid
        IO.println s!"  {rel.equations.size} equations hold on the grid, with \
          {rel.publics.size} public cells: {field}"
        pure field
      else do
        let field := rel.evalFieldExtra (rel.publicCells p.shapeBytes r.x) r.grid
        IO.println s!"  {rel.equations.size} equations hold on the grid, with \
          {rel.publics.size} public cells, {rel.bitProducts.size} bit products and \
          {rel.selections.size} selections: {field}"
        pure field
    unless field do
      IO.println s!"  first equation that does not hold in the evaluator: \
        {rel.extraFailure (rel.publicCells p.shapeBytes r.x) r.grid}"
    if specOk && binary && field then
      if rel.plain then
        IO.println "Both halves were evaluated; together they are proved equivalent to \
          RelationModel.Holds. That the specification's checks imply both halves is proved \
          for the record of the sections (RelationModel.holds_of_satisfies); this run is one \
          evaluation, and it is not a proof about the key."
      else
        IO.println "The binary half is proved equivalent to RelationModel.BinaryHolds, and \
          implied by the specification's binary check \
          (RelationModel.binaryHolds_of_satisfies). The equations were evaluated with the \
          bit products and the selections (Relation.evalFieldExtra), which is proved to \
          decide RelationModel.PallasHoldsExtra and to accept what the specification's field \
          check accepts (RelationModel.pallasHoldsExtra_of_parse). RelationModel.Holds \
          leaves those terms out; RelationModel.HoldsExtra has them, and with the test of \
          the record it gives the circuit fact hrel for the gate RelationModel.gateExtra, \
          which the join-split bounds of ComposedSatisfiesJs2 use. This run is one \
          evaluation, and it is not a proof about the key."
      return 0
    if binary && field then
      IO.eprintln s!"rejected {repr t.circuit}: the specification rejects a run on which the \
        evaluator accepts the record"
    else if specOk then
      IO.eprintln s!"rejected {repr t.circuit}: the specification accepts a run on which the \
        record does not hold"
    else
      IO.eprintln s!"rejected {repr t.circuit}: the specification rejects the run, and the \
        record does not hold on it"
    return 1

/-- A fixed sequence of `n` field elements from a seed, by repeated squaring and adding a
constant. The tables mode takes its weights from it. They are not random and they are not the
challenges of a transcript. -/
private def fixedElements (seed n : Nat) : Array Nat := Id.run do
  let mut x := seed % FieldRelation.modulus
  let mut out := #[]
  for _ in [:n] do
    x := (x * x + 0x9E3779B97F4A7C15F39CC0605CEDC835) % FieldRelation.modulus
    out := out.push x
  return out

/-- Compares, on the grid and the instance of a run, the tables of the field sumcheck that
the prover of the specification builds (`PallasRun.readGates`, then `PallasRun.readExtra`)
with the factors of the rows of the gate of the model (`Relation.tableDiff`, whose factors
`Relation.rowValue` are the entries of `Gate.table` of `RelationModel.gateOfExtra` by
`RelationModel.table_gateOfExtra_rowValue`). It does so at two choices of the weights that
the checker fixes: the equality weights of a fixed point with its first coordinate as the
mix, which is the form the gate `gateExtra` has, and weights and a mix of no such form. It
accepts when the field check of the specification accepts the run and no factor differs.

This evaluates the conclusion of the open proposition `RelationModel.ExtraTablesFromSpec` on
one run; it is not a proof of it. The weights are not those of the transcript of the run.
Before that it checks that the bundle is the pinned key (`pinnedKey`) and that the run names
the digest of that key; with `pinned = false` it checks neither. -/
private def tables (keyDir runDir : System.FilePath) (pinned : Bool) : IO UInt32 := do
  let t ← loadKey keyDir
  let r ← loadRun runDir
  unless ← pinnedKey t pinned do return 1
  if pinned && r.keyDigest != t.key.digest then
    IO.eprintln s!"rejected {repr t.circuit}: the run names another key digest"
    return 1
  let s := t.sections
  let p := profile t.circuit
  match checkRelation t.circuit s t.expansion with
  | .error msg =>
    IO.eprintln s!"rejected {repr t.circuit}: {msg}"
    return 1
  | .ok rel =>
    let specOk ← match checkField s.fields s.optional p.shapeBytes r.x r.grid r.values with
      | .ok () => pure true
      | .error msg => do
        IO.eprintln s!"the field check of the specification rejects the run: {msg}"
        pure false
    IO.println s!"tables {repr t.circuit}: the field check of the specification accepts the \
      run: {specOk}"
    IO.println s!"  tests of the record: bitRowsOk {rel.bitRowsOk}, extraBits \
      {rel.extraBits}, subsetsOk {rel.subsetsOk}, unitOk {rel.unitOk}"
    let vals := (rel.slotValues r.grid).map (· % FieldRelation.modulus)
    let nEq := rel.equations.size
    let point := fixedElements 1 (ceilLg nEq)
    let choices := [
      ("equality weights of a fixed point, mix its first coordinate",
        (PallasRun.equality point).extract 0 nEq, point.getD 0 0),
      ("fixed weights that are not equality weights, and a fixed mix",
        fixedElements 2 nEq, (fixedElements 3 1).getD 0 0)]
    let mut agree := true
    for (name, ws, mix) in choices do
      let batch : Except String PallasRun.Batch := do
        let bat ← FieldRelation.exact "Pallas gate tables" s.fields
          (PallasRun.readGates p.shapeBytes r.x r.grid r.values ws)
        FieldRelation.exact "Pallas lookup tables" s.optional (PallasRun.readExtra bat ws mix)
      match batch with
      | .error msg =>
        IO.println s!"  {name}: NO TABLES: the prover of the specification builds none: {msg}"
        agree := false
      | .ok bat =>
        match rel.tableDiff ws mix vals bat.groups with
        | .ok n =>
          IO.println s!"  {name}: the {n} factors of the tables of the prover of the \
            specification are those of the gate of the model"
        | .error msg =>
          IO.println s!"  {name}: DIFFERENCE: {msg}"
          agree := false
    if specOk && agree then
      IO.println "The conclusion of RelationModel.ExtraTablesFromSpec was evaluated on this \
        run at two choices of weights fixed by the checker, not those of its transcript. \
        This is an evaluation, and it is not a proof of that proposition."
      unless rel.bitRowsOk && rel.extraBits && rel.subsetsOk && rel.unitOk do
        IO.println "A test of the record fails, so the premises of that proposition do not \
          hold for this key; the tables agree on this run all the same."
      return 0
    if agree then
      IO.eprintln s!"rejected {repr t.circuit}: the field check of the specification rejects \
        the run, so the comparison says nothing about accepted runs"
    else if specOk then
      IO.eprintln s!"rejected {repr t.circuit}: the field check of the specification accepts \
        a run on which the tables of its prover are not those of the gate of the model"
    else
      IO.eprintln s!"rejected {repr t.circuit}: the tables differ or were not built, on a run \
        that the field check of the specification rejects"
    return 1

/-- Tests the open proposition `Spec.RelationOfKey` on one key bundle, pinned or altered. It
evaluates, separately: the digest part of the key check (`checkImage`), the header test
`Admissible`, `measure` against the expected dimensions, the test `emptySlotsInColumns`, and
`checkRelation`. The bundle is a counterexample when `Admissible` holds, `measure` returns the
expected dimensions, the slots of width zero are inside the arithmetic columns, and
`checkRelation` rejects; the digest is not asked for, so this tests more than the proposition
says. It returns 1 on a counterexample and 0 otherwise, also when a hypothesis fails and
nothing is claimed. It is an evaluation on one bundle and proves nothing. -/
private def tie (dir : System.FilePath) : IO UInt32 := do
  let t ← loadKey dir
  let c := t.circuit
  let s := t.sections
  let e := t.expansion
  let image := match checkImage t with
    | .ok () => "the sections have the pinned digest"
    | .error msg => s!"NOT the pinned key ({msg})"
  IO.println s!"tie {repr c}: {image}"
  let admissible := decide (Admissible (profile c) s)
  IO.println s!"  header test (Admissible): {admissible}"
  let measured ← match measure c s e with
    | .ok d =>
      let same := d == expectedDimensions c
      IO.println s!"  measure: returns dimensions, the expected ones: {same}"
      unless same do IO.println s!"    {repr d}"
      pure same
    | .error msg =>
      IO.println s!"  measure: rejects ({msg})"
      pure false
  let empty := measured && emptySlotsInColumns c s
  if measured then
    IO.println s!"  slots of width zero inside the arithmetic columns \
      (emptySlotsInColumns): {empty}"
  let accepted ← match checkRelation c s e with
    | .ok r =>
      IO.println s!"  checkRelation: accepts; optional section of {s.optional.size} bytes, \
        {r.bitProducts.size} bit products, {r.selections.size} selections, plain: {r.plain}"
      pure true
    | .error msg =>
      IO.println s!"  checkRelation: rejects ({msg})"
      pure false
  if admissible && measured && !accepted then
    if empty then
      IO.eprintln s!"COUNTEREXAMPLE {repr c}: the header test, the measured dimensions and \
        the test of the slots of width zero hold, and checkRelation rejects"
      return 1
    IO.println "  The header test and the measured dimensions hold and checkRelation rejects: \
      the statement without the test of the slots of width zero fails on this bundle."
    return 0
  if admissible && measured then
    IO.println "  The hypotheses hold and checkRelation accepts."
  else
    IO.println "  A hypothesis fails: nothing is claimed of this bundle."
  return 0

/-- Runs a mode that was called with `--unpinned` and ends its output with a line saying that
the key bundle was not compared with the pin, whatever the mode returned, so that the result
cannot be read as one about the pinned key. -/
private def unpinned (mode : IO UInt32) : IO UInt32 := do
  let code ← mode
  IO.println "NOT A RESULT ABOUT THE PINNED KEY: the key bundle was not compared with the \
    pinned digest (--unpinned)."
  return code

/-- Dispatches key, bundle, relation, holds, tables, tie and layout checks and reports the
first rejection. -/
def main (args : List String) : IO UInt32 := do
  if let ["layout","--key",k,"--run",r,"--shape",s] := args then return ← layout k r s
  if let ["relation","--key",k] := args then return ← relation k true
  if let ["relation","--key",k,"--unpinned"] := args then return ← unpinned (relation k false)
  if let ["holds","--key",k,"--run",r] := args then return ← holds k r true
  if let ["holds","--key",k,"--run",r,"--unpinned"] := args then
    return ← unpinned (holds k r false)
  if let ["tables","--key",k,"--run",r] := args then return ← tables k r true
  if let ["tables","--key",k,"--run",r,"--unpinned"] := args then
    return ← unpinned (tables k r false)
  if let ["tie","--key",k] := args then return ← tie k
  let (key,run) ← match args with
    | ["key","--key",k] => pure (k,none)
    | ["bundle","--key",k,"--run",r] => pure (k,some r)
    | _ => throw (IO.userError
        "usage: hinoki-check key --key DIR | bundle --key DIR --run DIR \
          | relation --key DIR [--unpinned] | holds --key DIR --run DIR [--unpinned] \
          | tables --key DIR --run DIR [--unpinned] | tie --key DIR \
          | layout --key DIR --run DIR --shape FILE")
  let t ← loadKey key
  let result ← match run with
    | some path => do pure (checkCapture t (← loadRun path))
    | none => pure (checkKey t)
  match result with
  | .error msg =>
    IO.eprintln s!"rejected {repr t.circuit}: {msg}"
    return 1
  | .ok () =>
    let l := layoutFor t.circuit t.sections
    let scope := if run.isSome then "partial capture" else "preprocessed key"
    IO.println s!"accepted {scope} {repr t.circuit}, {l.active} active, {messageEnd l.active 128} occupied, {pads l.active 128} live pads"
    IO.println "Compiler equivalence and Rust refinement remain open."
    return 0
