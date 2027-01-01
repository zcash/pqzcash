module
public import PQZcash.Hinoki.Spec.Prover.TranscriptReplay

/-! # Comparing the events of a run with a transcript shape

A shape is a list of tokens for each transcript: an absorbed string of some length, a sample
of some length, or a place where any list of absorbed strings may stand. The zero-knowledge
model writes the shape of its transcript layout as a text file
(`PQZcash/Hinoki/ZK/LayoutReplay.lean`). This file reads such a file and the events of a
captured run, aligns each transcript of the run with the tokens of the shape, and reports
where they agree and where they differ.

The alignment is the one with the least weighted number of differences, so a reported
difference cannot be removed by assigning the events to the tokens in another way. It compares
kinds and lengths in order. It does not read the bytes of an event, so agreement is not
equality of transcripts, and a place accepts strings that the model may have no way to compute.

The report is not a check of the capture: `hinoki-check bundle` does not call it, and the
model is known to differ from the Rust transcript.
-/

@[expose] public section
namespace PQZcash.Hinoki.TraceRefinement
namespace Layout
open Spec TranscriptReplay

/-! ## Shapes -/

/-- A token of a shape. -/
structure Token where
  /-- `0` for an absorbed string, `1` for a sample, `2` for a place where any list of absorbed
  strings may stand. -/
  kind : Nat
  /-- The number of bytes of the string or of the sample. -/
  size : Nat
  /-- `0` if the token occurs once, `1` if it may be absent, `2` if it occurs any number of
  times. -/
  mode : Nat
  /-- Where the token comes from in the model. -/
  note : String
  deriving Inhabited

/-- The tokens of one transcript of the model, with the label of its domain. -/
structure ModelChain where
  label : String
  tokens : Array Token
  deriving Inhabited

/-- A shape file: the circuit, the name of the instance of the model, and its transcripts. -/
structure Shape where
  circuit : String
  inst : String
  chains : Array ModelChain
  deriving Inhabited

/-- One token line: the kind `A`, `S` or `W`, the size, the mode `1`, `?` or `+`, and the
note. -/
def parseToken (line : String) : Except String Token := do
  match line.splitOn " " with
  | k :: n :: m :: note =>
    let kind ← match k with
      | "A" => pure 0
      | "S" => pure 1
      | "W" => pure 2
      | _ => throw s!"unknown token kind in: {line}"
    let some size := n.toNat? | throw s!"bad size in: {line}"
    let mode ← match m with
      | "1" => pure 0
      | "?" => pure 1
      | "+" => pure 2
      | _ => throw s!"unknown mode in: {line}"
    return ⟨kind, size, mode, " ".intercalate note⟩
  | _ => throw s!"short line: {line}"

/-- The text after the first word of a line. -/
def afterWord (line : String) : String := " ".intercalate ((line.splitOn " ").drop 1)

/-- Read a shape file. -/
def parseShape (text : String) : Except String Shape := do
  match (text.splitOn "\n").filter (· ≠ "") with
  | "hinoki-layout-shape 1" :: c :: i :: rest =>
    unless c.startsWith "circuit " && i.startsWith "instance " do
      throw "the shape file has no circuit or no instance"
    let mut chains : Array ModelChain := #[]
    for line in rest do
      if line.startsWith "chain " then
        chains := chains.push ⟨afterWord line, #[]⟩
      else
        let t ← parseToken line
        if chains.isEmpty then throw "a token comes before the first chain"
        chains := chains.modify (chains.size - 1) fun ch => { ch with tokens := ch.tokens.push t }
    return ⟨afterWord c, afterWord i, chains⟩
  | _ => throw "not a shape file of format 1"

/-! ## The transcripts of a run -/

/-- An absorb (`kind = 0`) or a sample (`kind = 1`) of a run, with the number of its event in
the recording and the offsets of its bytes: `lo` is the first and `hi` is one past the last. -/
structure Event where
  kind : Nat
  size : Nat
  index : Nat
  lo : Nat
  hi : Nat
  deriving Inhabited

/-- The events of one transcript of a run, with the label of its domain and the number of the
event that starts it. -/
structure RunChain where
  label : String
  start : Nat
  events : Array Event
  deriving Inhabited

/-- Split the recording into its transcripts. A domain event starts a transcript and suspends
the one before it, and the resume marker of the recorder returns to the suspended one: this is
how the recording holds the replay of the witness binding inside the opening. The capture
events of the recorder are outside every transcript and are dropped. -/
def runChains (input : ByteArray) : Except String (Array RunChain) := do
  let frames ← readFrames input 0 input.size
  let mut chains : Array RunChain := #[]
  let mut cur := 0
  let mut stack : List Nat := []
  let mut k := 0
  for f in frames do
    if f.tag == domainTag then
      unless chains.isEmpty do stack := cur :: stack
      cur := chains.size
      let label := (String.fromUTF8? (input.extract f.payload f.stop)).getD "(not UTF-8)"
      chains := chains.push ⟨label, k, #[]⟩
    else if f.tag == resumeTag then
      match stack with
      | p :: rest =>
        cur := p
        stack := rest
      | [] => throw s!"resume marker without a suspended transcript at event {k}"
    else if f.tag == captureTag then
      pure ()
    else
      if chains.isEmpty then throw "an event comes before the first domain"
      chains := chains.modify cur fun c =>
        { c with events := c.events.push ⟨f.tag.toNat, f.size, k, f.payload, f.stop⟩ }
    k := k + 1
  return chains

/-! ## The alignment -/

/-- One step of an alignment of the tokens `i` with the events `j`. -/
inductive Op where
  /-- The event is the token: same kind and length. -/
  | same (i j : Nat)
  /-- The event is an absorbed string in a place. -/
  | param (i j : Nat)
  /-- The event is one occurrence of a repeated token. -/
  | elem (i j : Nat)
  /-- A place, an absent optional token or a repeated token is passed. -/
  | skip (i : Nat)
  /-- A sample of the run has another length than the sample of the model. -/
  | resize (i j : Nat)
  /-- The run has an event that the model does not have. -/
  | runOnly (j : Nat)
  /-- The model has a token that the run does not have. -/
  | modelOnly (i : Nat)
  deriving Inhabited

/-- The weight of an absorbed string that the model does not have. -/
def runOnlyCost : Nat := 2

/-- The weight of a sample that the model does not have. It is above `runOnlyCost`, so that a
sample of the model is matched to a sample of the run where one is there. -/
def runSampleCost : Nat := 40

/-- The weight of a fixed token that the run does not have. It is far above `runOnlyCost`, so
that a place after a fixed string does not take the string: a nonce of the model is matched to
the nonce of the run, and what the run absorbs before it is reported. -/
def modelOnlyCost : Nat := 100

/-- The weight of a sample of another length. -/
def resizeCost : Nat := 3

/-- The weight of an event that the model does not have. -/
def Event.cost (e : Event) : Nat := if e.kind == 1 then runSampleCost else runOnlyCost

/-- The token is a place where any list of absorbed strings may stand. -/
def Token.wild (t : Token) : Bool := t.kind == 2

/-- The token takes the event and stays: a place takes an absorbed string, and a repeated
token an event of its kind and length. -/
def Token.takes (t : Token) (e : Event) : Bool :=
  (t.kind == 2 && e.kind == 0) || (t.mode == 2 && t.kind == e.kind && t.size == e.size)

/-- The weight of matching a token that occurs at most once to an event: `0` for the same kind
and length, `resizeCost` for two samples of different lengths, and no match otherwise. Two
absorbed strings of different lengths are not matched. -/
def Token.pair (t : Token) (e : Event) : Option Nat :=
  if t.kind == 2 || t.mode == 2 || t.kind != e.kind then none
  else if t.size == e.size then some 0
  else if t.kind == 1 then some resizeCost
  else none

/-- The steps that an alignment may take from the tokens `i` and the events `j` on, each with
its weight and the state after it. Optional tokens are the steps of a loop that the model may
leave early, so a run has a prefix of them. The state `c` says where the loop is: `0` open;
`1` left, and then every optional token up to the next token that is not optional is passed;
`2` open with a string taken by an optional place, which is allowed only if the optional
token after the place is matched. -/
def moves (ts : Array Token) (es : Array Event) (c i j : Nat) : List (Op × Nat × Nat × Nat × Nat) :=
  let m := ts.size
  let n := es.size
  let t := ts[i]!
  let e := es[j]!
  let run := if j < n then [(Op.runOnly j, e.cost, c, i, j + 1)] else []
  let tok :=
    if i < m then
      if t.mode == 1 then
        if c == 1 then [(Op.skip i, 0, 1, i + 1, j)]
        else if t.wild then
          (Op.skip i, 0, c, i + 1, j) ::
            (if j < n && e.kind == 0 then [(Op.param i j, 0, 2, i, j + 1)] else [])
        else
          (match if j < n then t.pair e else none with
            | some 0 => [(Op.same i j, 0, 0, i + 1, j + 1)]
            | some w => [(Op.resize i j, w, 0, i + 1, j + 1)]
            | none => []) ++
          (if c == 0 then [(Op.skip i, 0, 1, i + 1, j)] else [])
      else if c == 2 then []
      else
        (match if j < n then t.pair e else none with
          | some 0 => [(Op.same i j, 0, 0, i + 1, j + 1)]
          | some w => [(Op.resize i j, w, 0, i + 1, j + 1)]
          | none => []) ++
        (if t.wild || t.mode == 2 then [(Op.skip i, 0, 0, i + 1, j)] else []) ++
        (if j < n && t.takes e then
          [(if t.wild then Op.param i j else Op.elem i j, 0, 0, i, j + 1)] else []) ++
        (if t.wild || t.mode == 2 then [] else [(Op.modelOnly i, modelOnlyCost, 0, i + 1, j)])
    else []
  tok ++ run

/-- The index of the state `c`, the tokens from `i` and the events from `j` in the table of
weights, for `m` tokens and `n` events. -/
def cell (m n c i j : Nat) : Nat := (c * (m + 1) + i) * (n + 1) + j

/-- The least weights: the entry `cell m n c i j` is the least weight of an alignment of the
tokens from `i` on with the events from `j` on, in the state `c`. A state from which no
alignment exists has a weight above every alignment. -/
def costs (ts : Array Token) (es : Array Event) : Array Nat := Id.run do
  let m := ts.size
  let n := es.size
  let top := (modelOnlyCost + runSampleCost) * (m + n + 1)
  let mut E : Array Nat := Array.replicate (3 * (m + 1) * (n + 1)) top
  for a in [:m + 1] do
    let i := m - a
    for b in [:n + 1] do
      let j := n - b
      for c in [:3] do
        if i == m && j == n then
          if c != 2 then E := E.set! (cell m n c i j) 0
        else
          let mut best := top
          for (_, w, c', i', j') in moves ts es c i j do
            best := min best (E[cell m n c' i' j']! + w)
          E := E.set! (cell m n c i j) best
  return E

/-- An alignment of least weight, from the first token and the first event on. Among the
steps of least weight it takes the first in the order of `moves`: an event that is the token,
passing a place, an event in a place, and then the differences. So a fixed token is matched to
the first event that it can be matched to. -/
def align (ts : Array Token) (es : Array Event) : Array Op := Id.run do
  let m := ts.size
  let n := es.size
  let E := costs ts es
  let mut ops : Array Op := #[]
  let mut c := 0
  let mut i := 0
  let mut j := 0
  for _ in [:m + n + 1] do
    if i == m && j == n then break
    let here := E[cell m n c i j]!
    match (moves ts es c i j).find? fun (_, w, c', i', j') => E[cell m n c' i' j']! + w == here with
    | some (op, _, c', i', j') =>
      ops := ops.push op
      c := c'
      i := i'
      j := j'
    | none => break
  return ops

/-! ## The report -/

/-- A token as text. -/
def Token.text (t : Token) : String :=
  if t.kind == 2 then "W" else (if t.kind == 0 then "A " else "S ") ++ toString t.size

/-- An event as text. -/
def Event.text (e : Event) : String := (if e.kind == 0 then "A " else "S ") ++ toString e.size

/-- A note with its digits replaced, so that the same difference at two steps of a loop has
one description. -/
def blur (s : String) : String :=
  String.ofList <| s.toList.foldr
    (fun c acc =>
      if c.isDigit then (if acc.head? == some '#' then acc else '#' :: acc) else c :: acc)
    []

/-- A list of words with equal neighbours written once, with their number. -/
def squeeze (xs : Array String) : String := Id.run do
  let mut out : Array String := #[]
  let mut last := ""
  let mut count := 0
  for x in xs do
    if count != 0 && x == last then
      count := count + 1
    else
      if count != 0 then out := out.push (if count == 1 then last else s!"{last} x{count}")
      last := x
      count := 1
  if count != 0 then out := out.push (if count == 1 then last else s!"{last} x{count}")
  return ", ".intercalate out.toList

/-- The numbers of one aligned transcript. -/
structure Tally where
  /-- Events that are a fixed token of the model. -/
  same : Nat := 0
  /-- Events in places of the model. -/
  param : Nat := 0
  /-- Events that are occurrences of repeated tokens. -/
  elem : Nat := 0
  /-- Samples of another length. -/
  resize : Nat := 0
  /-- Events of the run alone. -/
  runOnly : Nat := 0
  /-- Tokens of the model alone, and repeated tokens without an occurrence. -/
  modelOnly : Nat := 0
  /-- Stretches of differences. -/
  stretches : Nat := 0
  /-- Optional tokens that are not places: those that an event of the run is, and all. -/
  optional : Nat × Nat := (0, 0)
  /-- The number of the first event at a difference, if there is one. -/
  first : Option Nat := none
  /-- The events before the first difference. -/
  lead : Nat := 0
  /-- The longest stretch of events without a difference: its first event and its length. -/
  longest : Nat × Nat := (0, 0)
  deriving Inhabited

/-- The sums of the counts of two transcripts. The first difference and the stretches of
agreement are those of the first. -/
def Tally.add (a b : Tally) : Tally :=
  ⟨a.same + b.same, a.param + b.param, a.elem + b.elem, a.resize + b.resize,
    a.runOnly + b.runOnly, a.modelOnly + b.modelOnly, a.stretches + b.stretches,
    (a.optional.1 + b.optional.1, a.optional.2 + b.optional.2), a.first, a.lead, a.longest⟩

/-- A kind of difference, with the number of stretches that have it and the first of them. -/
structure Group where
  text : String
  count : Nat
  event : Nat
  detail : String
  deriving Inhabited

/-- Add a stretch of differences to the groups. -/
def addGroup (gs : Array Group) (text : String) (event : Nat) (detail : String) : Array Group :=
  match gs.findIdx? (·.text == text) with
  | some k => gs.modify k fun g => { g with count := g.count + 1 }
  | none => gs.push ⟨text, 1, event, detail⟩

/-- The numbers of an alignment, the groups of its differences, and the groups of what its
places took. A stretch of differences is a maximal run of steps that are not agreements; a
repeated token that takes no event is a difference. The description of a stretch has the token
of the model that follows it. What a place took is the list of the strings that the alignment
put in it; two places with the same lengths in the same order are one group. -/
def analyse (ts : Array Token) (es : Array Event) (ops : Array Op) :
    Tally × Array Group × Array Group := Id.run do
  let mut tally : Tally :=
    { optional := (0, (ts.filter fun t => t.mode == 1 && !t.wild).size) }
  let mut groups : Array Group := #[]
  -- The place that is taking strings: its token, its first event and the strings.
  let mut places : Array Group := #[]
  let mut place : Option (Nat × Nat) := none
  let mut held : Array String := #[]
  -- The words of the inside stretch: blurred for its group, and as they are for its first case.
  let mut words : Array String := #[]
  let mut plain : Array String := #[]
  let mut began : Nat := 0
  let mut inside := false
  -- The current stretch of agreement.
  let mut runStart : Option Nat := none
  let mut runLen := 0
  let mut taken := 0
  let mut next := if es.isEmpty then 0 else es[0]!.index
  for op in ops do
    let agree := match op with
      | .same .. | .param .. | .elem .. => true
      | _ => false
    -- A place ends at the first step that is not a string in it.
    let stays := match op, place with
      | .param i _, some (i', _) => i == i'
      | _, _ => false
    if !stays then
      if let some (i, e) := place then
        places := addGroup places (squeeze held) e ts[i]!.note
      place := none
      held := #[]
    if let .param i j := op then
      if place.isNone then place := some (i, es[j]!.index)
      held := held.push es[j]!.text
    let differ : Option (String × String) := match op with
      | .resize i j =>
        let t := ts[i]!
        let e := es[j]!
        some (s!"length: model {t.text}, run {e.text} [{blur t.note}]",
          s!"length: model {t.text}, run {e.text} [{t.note}]")
      | .runOnly j => some (s!"run only: {es[j]!.text}", s!"run only: {es[j]!.text}")
      | .modelOnly i =>
        let t := ts[i]!
        some (s!"model only: {t.text} [{blur t.note}]", s!"model only: {t.text} [{t.note}]")
      | .skip i =>
        let t := ts[i]!
        if t.mode == 2 && taken == 0 then
          some (s!"model only: {t.text} repeated [{blur t.note}]",
            s!"model only: {t.text} repeated [{t.note}]")
        else none
      | _ => none
    -- The token that follows the stretch: the first step after it that has one.
    let here : Option Token := match op with
      | .same i _ | .param i _ | .elem i _ => some ts[i]!
      | _ => none
    if agree then
      if inside then
        let tail := match here with
          | some t => s!" | then {t.text} [{blur t.note}]"
          | none => ""
        groups := addGroup groups (squeeze words ++ tail) began (squeeze plain)
        words := #[]
        plain := #[]
        inside := false
      if runStart.isNone then runStart := some next
      runLen := runLen + 1
      if tally.first.isNone then tally := { tally with lead := tally.lead + 1 }
    else if let some (b, p) := differ then
      unless inside do
        tally := { tally with stretches := tally.stretches + 1 }
        began := next
        inside := true
      if tally.first.isNone then tally := { tally with first := some next }
      words := words.push b
      plain := plain.push p
      if runLen > tally.longest.2 then tally := { tally with longest := (runStart.getD 0, runLen) }
      runStart := none
      runLen := 0
    match op with
    | .same i j =>
      tally := { tally with same := tally.same + 1 }
      if ts[i]!.mode == 1 then
        tally := { tally with optional := (tally.optional.1 + 1, tally.optional.2) }
      next := if j + 1 < es.size then es[j + 1]!.index else next + 1
      taken := 0
    | .param _ j =>
      tally := { tally with param := tally.param + 1 }
      next := if j + 1 < es.size then es[j + 1]!.index else next + 1
      taken := taken + 1
    | .elem _ j =>
      tally := { tally with elem := tally.elem + 1 }
      next := if j + 1 < es.size then es[j + 1]!.index else next + 1
      taken := taken + 1
    | .resize i j =>
      tally := { tally with resize := tally.resize + 1 }
      if ts[i]!.mode == 1 then
        tally := { tally with optional := (tally.optional.1 + 1, tally.optional.2) }
      next := if j + 1 < es.size then es[j + 1]!.index else next + 1
      taken := 0
    | .runOnly j =>
      tally := { tally with runOnly := tally.runOnly + 1 }
      next := if j + 1 < es.size then es[j + 1]!.index else next + 1
    | .modelOnly _ =>
      tally := { tally with modelOnly := tally.modelOnly + 1 }
      taken := 0
    | .skip i =>
      if ts[i]!.mode == 2 && taken == 0 then
        tally := { tally with modelOnly := tally.modelOnly + 1 }
      taken := 0
  if let some (i, e) := place then places := addGroup places (squeeze held) e ts[i]!.note
  if inside then
    groups := addGroup groups (squeeze words ++ " | then the end") began (squeeze plain)
  if runLen > tally.longest.2 then tally := { tally with longest := (runStart.getD 0, runLen) }
  return (tally, groups, places)

/-- The lines of the report of one transcript. -/
def chainLines (name : String) (mc : ModelChain) (rc : RunChain)
    (a : Tally × Array Group × Array Group) : Array String := Id.run do
  let (t, gs, ps) := a
  let labels := if mc.label == rc.label then "labels equal" else "labels differ"
  let mut out : Array String := #[
    s!"{name}: model \"{mc.label}\", run \"{rc.label}\" at event {rc.start} ({labels})",
    s!"  {rc.events.size} events of the run, {mc.tokens.size} tokens of the model",
    s!"  agree: {t.same} events are fixed tokens, {t.param} are strings in places, \
      {t.elem} are elements of the opening",
    s!"  differ: {t.runOnly} events of the run alone, {t.modelOnly} tokens of the model alone, \
      {t.resize} samples of another length, in {t.stretches} stretches",
    s!"  optional tokens of the model that the run has: {t.optional.1} of {t.optional.2}"]
  match t.first with
  | some e => out := out.push s!"  first difference at event {e}, after {t.lead} events that agree"
  | none => out := out.push "  no difference"
  out := out.push s!"  longest agreement: {t.longest.2} events from event {t.longest.1}"
  for g in gs do
    out := out.push s!"  {g.count} x {g.text}"
    out := out.push s!"      first at event {g.event}: {g.detail}"
  for g in ps do
    out := out.push s!"  {g.count} x place took: {g.text}"
    out := out.push s!"      first at event {g.event}, in the place of [{g.detail}]"
  return out

/-- Two transcripts of a run have the same events: kinds and lengths in order. -/
def sameEvents (a b : RunChain) : Bool :=
  a.events.size == b.events.size &&
    (List.range a.events.size).all fun k =>
      a.events[k]!.kind == b.events[k]!.kind && a.events[k]!.size == b.events[k]!.size

/-- Two transcripts of a recording have the same label and the same events with the same
bytes: the absorbed strings and the sampled bytes, in order. -/
def sameBytes (input : ByteArray) (a b : RunChain) : Bool :=
  a.label == b.label && sameEvents a b &&
    (List.range a.events.size).all fun k =>
      input.extract a.events[k]!.lo a.events[k]!.hi ==
        input.extract b.events[k]!.lo b.events[k]!.hi

/-- **The report of a run against a shape.** The first transcripts of the run are those of the
prover, in the order of the chains of the shape. The transcript after them is the replay of
the witness binding inside the opening, and is compared with the first chain of the shape.
The transcripts after it are those of the verifier, and are compared with those of the prover.
The last line has the totals over the chains of the prover as `key=value` words. -/
def report (text : String) (input : ByteArray) : Except String (Array String) := do
  let shape ← parseShape text
  let run ← runChains input
  let c := shape.chains.size
  if c == 0 then throw "the shape has no chain"
  if run.size < c then throw s!"the run has {run.size} transcripts and the shape {c}"
  let mut out : Array String := #[
    s!"layout of {shape.circuit}: instance {shape.inst} of the model against the run",
    "A report of kinds and lengths in order. It is not a check of the capture."]
  let mut total : Tally := {}
  let mut labels := 0
  let mut first : Option Nat := none
  let mut events := 0
  for k in [:c] do
    let mc := shape.chains[k]!
    let rc := run[k]!
    let a := analyse mc.tokens rc.events (align mc.tokens rc.events)
    let t := a.1
    out := out ++ chainLines s!"chain {k + 1}" mc rc a
    total := total.add t
    events := events + rc.events.size
    if mc.label != rc.label then labels := labels + 1
    if first.isNone then first := t.first
  -- The replay of the first chain inside the last one.
  let mut replay := "none"
  let mut replayBytes := "none"
  if c < run.size then
    let rc := run[c]!
    let mc := shape.chains[0]!
    out := out ++ chainLines "replay of chain 1 inside the last chain" mc rc
      (analyse mc.tokens rc.events (align mc.tokens rc.events))
    replay := if sameEvents run[0]! rc then "same" else "differs"
    replayBytes := if sameBytes input run[0]! rc then "same" else "differs"
    out := out.push s!"  its events are those of chain 1 of the run: {replay}; \
      label and bytes: {replayBytes}"
  -- The recording of the verifier.
  let mut verifier := "none"
  let mut verifierBytes := "none"
  if 2 * c < run.size + 1 && c + 1 < run.size then
    let same := (List.range (run.size - c - 1)).all fun k =>
      k + 1 < run.size && c + 1 + k < run.size && sameEvents run[k + 1]! run[c + 1 + k]!
    let bytes := (List.range (run.size - c - 1)).all fun k =>
      k + 1 < run.size && c + 1 + k < run.size && sameBytes input run[k + 1]! run[c + 1 + k]!
    verifier := if same then "same" else "differs"
    verifierBytes := if bytes then "same" else "differs"
    out := out.push s!"verifier: {run.size - c - 1} transcripts after the prover's, \
      events as the prover's from chain 2 on: {verifier}; labels and bytes: {verifierBytes}"
  let firstText := match first with
    | some e => toString e
    | none => "none"
  out := out.push s!"LAYOUT circuit={shape.circuit} instance={shape.inst} chains={c} \
    events={events} fixed={total.same} in_places={total.param} elements={total.elem} \
    run_only={total.runOnly} model_only={total.modelOnly} lengths={total.resize} \
    stretches={total.stretches} labels_differ={labels} first_difference={firstText} \
    optional={total.optional.1}/{total.optional.2} replay={replay} \
    replay_bytes={replayBytes} verifier={verifier} verifier_bytes={verifierBytes}"
  return out

end Layout
end PQZcash.Hinoki.TraceRefinement
