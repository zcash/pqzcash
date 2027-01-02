import PQZcash.Hinoki.TraceRefinement.Release

/-! # Checking a capture from disk

The command reads the stock capture directory into the Lean trace records.
It selects the circuit profile from the key domain. Key mode checks
preprocessing, while bundle mode also reads the prover run and checks it
against that key.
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

/-- Dispatches key and bundle checks and reports the first rejection. -/
def main (args : List String) : IO UInt32 := do
  let (key,run) ← match args with
    | ["key","--key",k] => pure (k,none)
    | ["bundle","--key",k,"--run",r] => pure (k,some r)
    | _ => throw (IO.userError "usage: hinoki-check key --key DIR | bundle --key DIR --run DIR")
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
