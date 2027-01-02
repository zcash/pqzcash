module

public import PQZcash.Hinoki.ZK.Blake2sTable
public import PQZcash.Hinoki.ZK.TranscriptScript
public import PQZcash.Hinoki.Spec.Prover.OpeningWork
public import PQZcash.Hinoki.TraceRefinement.Check.Layout

/-! # Replaying the transcripts of a run through the oracle transcript at BLAKE2s

The zero-knowledge development models the transcript of the Rust as `ZK.Transcript`, whose
operations ask an oracle table, and it reads them as those of `transcript/mod.rs`. This file
tests that reading on a captured run: it replays each of the five transcripts of the prover
(the witness binding, the circuit proof, the reduction, the ring switch and the opening)
through the operations of `ZK.Script` run at `ZK.blake2sTable`, and compares what they
compute with what the Rust recorded.

* A transcript starts as `Transcript.new` at the context whose label is the recorded domain
  label (`with_domain`, `suite::domain`).
* An absorbed string is `Script.absorb` of the recorded bytes.
* A sample is `Script.sample` of the recorded length. Its output is compared with the
  recorded bytes.
* A search of the circuit proof, a sample of 32 bytes followed by an absorbed nonce of 8
  bytes in the circuit transcript, is `Script.circuitWork` with the cap `nonce + 1`: it
  samples the 32 bytes, which are compared, and returns the first nonce that passes the test
  of `Transcript.checkCircuitWork`, which is compared with the recorded nonce.
* A search of the reduction, the ring switch or the opening is `Script.work` with the bits
  of its site and the cap `nonce + 1`, and its nonce is compared. The sites and their bits
  are those that `Spec.checkWork` locates, by `Spec.OpeningWork.bitzSites`, `ringSites`
  and `beepSites`.
* The digest of the reduction transcript after its last event is `Script.digest`; the ring
  switch absorbs it (`pcs/mod.rs`), so it is looked for among the strings that the ring
  switch absorbs.

The replay goes on from the state that `ZK.Transcript` computed, never from recorded
samples, so after a first difference every later sample of that transcript would differ too.

The transcripts are split by `Layout.runChains`. The verifier's transcripts and the replay of
the witness binding inside the opening are not replayed: `Spec.checkEvents` checks that the
verifier's recording is the prover's byte for byte, and that the nested binding is the first
transcript.

This is a test on the captured runs that are given to it, not a proof: it says nothing about
a run that was not replayed, and nothing about the leaves, nodes and salts of the table.
-/

@[expose] public section
namespace PQZcash.Hinoki.TraceRefinement
namespace TranscriptCheck
open Spec TranscriptReplay OpeningWork ZK

/-- The contexts of the five transcripts of the prover, in the order of the run. -/
def chainContexts : List ZK.Context :=
  [.witnessBinding, .circuitProof, .fp64Reduction, .ringSwitch, .opening]

/-- A difference between the replay and the recording: the number of the event in the
recording, what was compared, and the recorded and the computed bytes. -/
structure Mismatch where
  event : Nat
  kind : String
  expected : List UInt8
  got : List UInt8
  deriving Inhabited

/-- What the replay of one transcript did: its label, the numbers of events, absorbed
strings, samples compared (those of the searches of the circuit proof included), searches
and differences, and the first difference. -/
structure Result where
  label : String
  events : Nat := 0
  absorbs : Nat := 0
  samples : Nat := 0
  searches : Nat := 0
  mismatches : Nat := 0
  first : Option Mismatch := none
  deriving Inhabited

/-- Count a difference, and keep it if it is the first. -/
def Result.miss (r : Result) (m : Mismatch) : Result :=
  { r with mismatches := r.mismatches + 1, first := r.first <|> some m }

/-- The sums of two results, with the first difference of the first that has one. -/
def Result.add (a b : Result) : Result :=
  { label := a.label, events := a.events + b.events, absorbs := a.absorbs + b.absorbs,
    samples := a.samples + b.samples, searches := a.searches + b.searches,
    mismatches := a.mismatches + b.mismatches, first := a.first <|> b.first }

/-- Compare computed bytes with recorded ones. -/
def Result.compare (r : Result) (event : Nat) (kind : String) (expected got : List UInt8) :
    Result :=
  if expected == got then r else r.miss ⟨event, kind, expected, got⟩

/-- The work sites of the reduction, the ring switch and the opening, with their bits, as
`Spec.checkWork` locates them: the same calls on the same frames. -/
def workSites (events : ByteArray) : Except String (Array Site) := do
  let (suffix, wire) ← checkedOpening events
  let openingFrames := suffix.extract 0 wire.finalQuery.rowsIndex
  let (start, active, _) ← readBinding events
  let (circuit, packedLog) ←
    match active with
    | 30887 => pure (Circuit.js2, 16)
    | 3665 => pure (Circuit.ks, 13)
    | _ => throw "unsupported transcript work profile"
  let p := profile circuit
  let compact := p.rowLog == 16
  let midpoint := start + (events.size - start) / 2
  let frames ← readFrames events start midpoint
  let domains := frames.filter (·.tag == domainTag)
  let bitz ← readFrames events domains[1]!.stop domains[2]!.offset
  let ring ← readFrames events domains[2]!.stop domains[3]!.offset
  return (← bitzSites events bitz p compact) ++ (← ringSites events ring p compact (ringGateLog p))
    ++ (← beepSites openingFrames p active packedLog)

/-- The work sites at which no absorbed string of the reduction, the ring switch or the opening
(transcripts `2` to `4` of `chains`) starts. `replayChain` runs a search exactly at the
absorbed strings that start at a site, so each site returned here is a search that the replay
did not run. -/
def unmatchedSites (chains : Array Layout.RunChain) (sites : Array Site) : Array Site :=
  let starts := (chains.extract 2 5).flatMap fun rc =>
    (rc.events.filter (·.kind == 0)).map (·.lo)
  sites.filter fun s => !starts.contains (s.offset + headerBytes)

/-- The bytes of the sample before the last entry of a transcript: after a search of the
circuit proof, the 32 bytes that it sampled before it absorbed its nonce. -/
def sampledBefore (t : ZK.Transcript) : List UInt8 :=
  match t.history.dropLast.getLast? with
  | some (.sampled s) => s
  | _ => []

/-- **Replay one transcript** of a run at the table `O`, from the state `t₀`. `sites` are
the work sites of the run; `circuit` says that the transcript is that of the circuit proof,
whose searches are in the format of `Transcript.circuitGrind`. Returns the result and the
final state. -/
def replayChain (O : blake2s.Tables) (input : ByteArray) (rc : Layout.RunChain)
    (t₀ : ZK.Transcript) (sites : Array Site) (circuit : Bool) : Result × ZK.Transcript :=
  Id.run do
  let ev := rc.events
  let mut t := t₀
  let mut r : Result := { label := rc.label, events := ev.size }
  let mut i := 0
  for _ in [:ev.size] do
    if i ≥ ev.size then break
    let e := ev[i]!
    let bytes := (input.extract e.lo e.hi).data.toList
    if e.kind == 1 then
      match ev[i + 1]? with
      | some n =>
        if circuit && e.size == 32 && n.kind == 0 && n.size == 8 then
          -- A search of the circuit proof: its sample of 32 bytes, then its nonce.
          let nonce := readLE input n.lo 8
          let nonceBytes := (input.extract n.lo n.hi).data.toList
          match (Script.circuitWork (nonce + 1)).runAt O t with
          | some (found, t') =>
            r := r.compare e.index "sample of a circuit search" bytes (sampledBefore t')
            r := r.compare n.index "nonce of a circuit search" nonceBytes
              (CompPoly.DelimitedCodec.encodeU64 found)
            t := t'
          | none =>
            r := r.miss ⟨n.index, "circuit search: no nonce up to the recorded one passes",
              nonceBytes, []⟩
            let (out, t') := (t.sample 32).runTables O
            r := r.compare e.index "sample of a circuit search" bytes out
            t := t'.absorb nonceBytes
          r := { r with samples := r.samples + 1, searches := r.searches + 1 }
          i := i + 2
          continue
      | none => pure ()
      match (Script.sample e.size).runAt O t with
      | some (out, t') =>
        r := r.compare e.index s!"sample of {e.size} bytes" bytes out
        t := t'
      | none => r := r.miss ⟨e.index, "sample returned nothing", bytes, []⟩
      r := { r with samples := r.samples + 1 }
    else
      match sites.find? (·.offset + headerBytes == e.lo) with
      | some s =>
        let nonce := readLE input e.lo 8
        match (Script.work s.bits (nonce + 1)).runAt O t with
        | some (found, t') =>
          r := r.compare e.index s!"nonce of a search of {s.bits} bits" bytes
            (CompPoly.DelimitedCodec.encodeU64 found)
          t := t'
        | none =>
          r := r.miss ⟨e.index, s!"search of {s.bits} bits: no nonce up to the recorded one \
            passes", bytes, []⟩
          t := t.absorb bytes
        r := { r with searches := r.searches + 1 }
      | none =>
        t := t.absorb bytes
        r := { r with absorbs := r.absorbs + 1 }
    i := i + 1
  return (r, t)

/-- The digest of a transcript at the table `O` (`Script.digest`). -/
def digestAt (O : blake2s.Tables) (t : ZK.Transcript) : List UInt8 :=
  match Script.digest.runAt O t with
  | some (d, _) => d.toList
  | none => []

/-- The number of the first event of a transcript that absorbs the string `s`. -/
def absorbedAt (input : ByteArray) (rc : Layout.RunChain) (s : List UInt8) : Option Nat :=
  (rc.events.find? fun e => e.kind == 0 && (input.extract e.lo e.hi).data.toList == s).map
    (·.index)

/-- The first `n` bytes in hexadecimal. -/
def hexPrefix (n : Nat) (l : List UInt8) : String :=
  String.join ((l.take n).map fun b =>
    let s := String.ofList (Nat.toDigits 16 b.toNat)
    if s.length < 2 then "0" ++ s else s) ++ (if l.length > n then "…" else "")

/-- One line for the result of a transcript. -/
def Result.text (r : Result) : String :=
  let first := match r.first with
    | none => "none"
    | some m => s!"event {m.event}, {m.kind}: recorded {hexPrefix 16 m.expected} \
        ({m.expected.length} bytes), computed {hexPrefix 16 m.got} ({m.got.length} bytes)"
  s!"{r.label}: {r.events} events, {r.absorbs} absorbed strings, {r.samples} samples \
    compared, {r.searches} searches replayed, {r.mismatches} differences; first difference: \
    {first}"

end TranscriptCheck
end PQZcash.Hinoki.TraceRefinement
