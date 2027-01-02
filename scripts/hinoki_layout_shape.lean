import PQZcash.Hinoki.ZK.LayoutReplayContext
import PQZcash.Hinoki.ZK.PointKeys

/-! Prints the shape of the transcript layout of the zero-knowledge model for a circuit and an
instance, for `hinoki-check layout`. Run it after
`lake build PQZcash.Hinoki.ZK.LayoutReplayContext`:

    lake env lean --run scripts/hinoki_layout_shape.lean ks pinned > ks-pinned.shape

The circuit is `ks` or `js2`. The instance is `pinned`, `first`, `upper` or `first-upper`
(`PQZcash.Hinoki.ZK.LayoutReplay.shape`), or `rust`: the order of the Rust with the strings of the
Rust by their lengths and the first opening in its framing before #1511
(`PQZcash.Hinoki.ZK.LayoutReplay.rustShape`), or `rust-opening`: `first-upper` with the first
opening in the framing of the Rust before #1511 and places elsewhere (`rustOpeningShape`), or
`rust-context`:
`rust` with the context sample of the ring switch
(`PQZcash.Hinoki.ZK.LayoutReplay.rustContextShape`), or `first-upper-point`: `first-upper` at the
profile with the layers of the product trees checked at one point (`Recovery.Profile.atPoint`),
or `first-upper-point-rows`: `first-upper-point` with the first opening absorbing its rows alone,
one string, as the Rust does after upstream #1511 (`PQZcash.Hinoki.ZK.rustRowsOpeningEntries`),
or `first-upper-point-rows-digest`: `first-upper-point-rows` with a digest round at the end of
the reduction chain (`PQZcash.Hinoki.ZK.Recovery.Site.digest`), the sites of
`PQZcash.Hinoki.ZK.Recovery.keySwitchKeyPointDigestSites` without the context sample. The
recorder writes no event for a digest (`Transcript::digest` feeds and records nothing), so the
sample line of that round has no event of a run. The comparison does not report it as a token
of the model alone: it weighs a change of length below an event of the run alone, so it pairs
the line with a sample of the run of another length and shifts the samples of prime sampling
before it (`notes/layout-replay.md`, the last section).
At `js2` that profile is a hybrid: its Pallas products keep their product sumcheck. -/

open PQZcash.Hinoki.ZK PQZcash.Hinoki.ZK.Recovery PQZcash.Hinoki.ZK.LayoutReplay

/-- The sites of an instance with a digest round at the end of the reduction chain. -/
def digestSites (I : Instance) : StepSites where
  circuit := I.stepSites.circuit
  reduction := I.stepSites.reduction ++ [.digest]
  ringSwitch := I.stepSites.ringSwitch

/-- The layout of an instance in the order of the Rust at the sites `digestSites`:
`Instance.layout` with those sites. -/
def digestLayout (I : Instance) : WorkChainLayout :=
  (keyWorkChains I.G I.K₀ I.K₁ (digestSites I) 128 I.bb 0 [[]] [[]] (fun _ _ _ => [[]])
    (fun _ _ => [[]]) (fun _ _ => [[]]) fun a => [a]).atFirst oneString oneString oneString

/-- The notes of the steps of the first stage at the sites `digestSites`: `Instance.notes₁`
with the note of the digest round between the reduction and the ring switch. -/
def digestNotes₁ (I : Instance) : List String :=
  plainNotes "binding point" (headerSitesOf I.G.pins 0) ++
    (pallasSteps I.p ++ bridgeSteps I.p).flatMap (labelNotes I.p I.cnt I.sites) ++
    (reductionSteps I.p).flatMap (labelNotes I.p I.cnt I.sites) ++
    plainNotes "digest handed to the ring switch" [.digest] ++
    (ringSwitchSteps I.p).flatMap (labelNotes I.p I.cnt I.sites) ++
    plainNotes "opening" (openSites₁ I.G I.K₀ I.K₁)

/-- The text of the shape file of an instance with the first opening absorbing its rows alone,
at a layout `L` and the notes `notes₁` of its first stage: `Instance.renderRust` with
`rustRowsOpeningEntries` in place of `rustOpeningEntries`, one line for the string of the rows
and none for the siblings. -/
def renderRows (I : Instance) (L : WorkChainLayout) (notes₁ : List String)
    (circuit name : String) : String :=
  let first := (firstChains L notes₁).foldl
    (fun acc c => Instance.itemLines (acc ++ "chain " ++ c.label ++ "\n") c.items)
    ("hinoki-layout-shape 2\ncircuit " ++ circuit ++ "\ninstance " ++ name ++ "\n")
  let head := Instance.itemLines (first ++ "chain " ++ labelOf L.last ++ "\n")
    (lastHead L notes₁ (plainNotes "opening" (openSites₂ I.G I.K₀))
      ((openSites₂ I.G I.K₀).length - I.K₀) (tape L.st₁.steps) (tape L.st₂.steps))
  let mid := (PQZcash.Hinoki.ZK.rustRowsOpeningEntries ⟨[⟨0, [0]⟩], [zero]⟩).foldl
    (fun a e => a ++ stringLine e "first opening, one string of one or more elements" ++ "\n")
    head
  Instance.itemLines mid (lastTail L (plainNotes "opening" (openSites₃ I.G I.K₀ I.K₁))
    ((openSites₃ I.G I.K₀ I.K₁).length - I.K₁) (tape L.st₃.steps))

/-- The instance `first-upper` at the profile with the flag `Recovery.Profile.pointwise`, with
the first opening absorbing its rows alone when `rows` is set, and with a digest round at the
end of the reduction chain when `digest` is set too. -/
def pointShape (circuit : String) (rows : Bool := false) (digest : Bool := false) :
    Except String String := do
  let I ← match circuit with
    | "ks" => pure { PQZcash.Hinoki.ZK.LayoutReplay.ks true true with
        p := (PQZcash.Hinoki.ZK.Recovery.Profile.keySwitchKey 0).atPoint }
    | "js2" => pure { PQZcash.Hinoki.ZK.LayoutReplay.js2 true true with
        p := (PQZcash.Hinoki.ZK.Recovery.Profile.joinSplit2 0).atPoint }
    | _ => throw ("unknown circuit " ++ circuit ++ ": ks or js2")
  unless I.complete do throw "a schedule is not complete on its tape"
  if digest then
    let L := digestLayout I
    unless PQZcash.Hinoki.ZK.LayoutReplay.complete L.st₁.steps do
      throw "the schedule with the digest round is not complete on its tape"
    return renderRows I L (digestNotes₁ I) circuit "first-upper-point-rows-digest"
  return if rows then renderRows I I.layout I.notes₁ circuit "first-upper-point-rows"
    else I.render circuit "first-upper-point"

def main (args : List String) : IO UInt32 := do
  match args with
  | [circuit, name] =>
    let text := if name == "rust" then PQZcash.Hinoki.ZK.LayoutReplay.rustShape circuit
      else if name == "rust-opening" then
        PQZcash.Hinoki.ZK.LayoutReplay.rustOpeningShape circuit
      else if name == "rust-context" then
        PQZcash.Hinoki.ZK.LayoutReplay.rustContextShape circuit
      else if name == "first-upper-point" then pointShape circuit
      else if name == "first-upper-point-rows" then pointShape circuit true
      else if name == "first-upper-point-rows-digest" then pointShape circuit true true
      else PQZcash.Hinoki.ZK.LayoutReplay.shape circuit name
    match text with
    | .ok text =>
      IO.print text
      return 0
    | .error msg =>
      IO.eprintln msg
      return 1
  | _ =>
    IO.eprintln
      "usage: hinoki_layout_shape.lean (ks|js2) \
        (pinned|first|upper|first-upper|rust|rust-opening|rust-context|first-upper-point|\
        first-upper-point-rows|first-upper-point-rows-digest)"
    return 1
