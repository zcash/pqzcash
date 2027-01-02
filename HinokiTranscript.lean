import PQZcash.Hinoki.TraceRefinement.Release
import PQZcash.Hinoki.TraceRefinement.Check.Transcript

/-! # Replaying the transcripts of a capture through the oracle transcript

`hinoki-transcript --key DIR --run DIR` replays the five transcripts of the prover of a
captured run through `ZK.Transcript` at the table of the concrete BLAKE2s
(`TranscriptCheck.replayChain` at `ZK.blake2sTable`) and compares every sample and every
search with the recording, as a test of the reading of `ZK.Transcript` as the transcript of the
Rust. It is an executable of its own, built with `lake build hinoki-transcript` and not by CI,
so that `hinoki-check` does not import the zero-knowledge development. It reads the key bundle
as `hinoki-check` does and checks that it is the pinned key (`checkKey`) and that the run names
its digest.
-/

open PQZcash.Hinoki PQZcash.Hinoki.Spec PQZcash.Hinoki.TraceRefinement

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

/-- Replays the five transcripts of the prover of a run through `ZK.Transcript` at the table
of the concrete BLAKE2s (`TranscriptCheck.replayChain` at `ZK.blake2sTable`) and compares
every sample and every search with the recording, and the digest of the reduction
transcript with the string that the ring switch absorbs. It prints a line for each
transcript with the time it took, and accepts when nothing differs and every work site of the
reduction, the ring switch and the opening was one replayed search. Before that it checks
that the bundle is the pinned key and that the run names its digest. It is a test on one
run, not a proof. -/
private def transcript (keyDir runDir : System.FilePath) : IO UInt32 := do
  let t ← loadKey keyDir
  match checkKey t with
  | .error msg =>
    IO.eprintln s!"rejected {repr t.circuit}: the bundle is not the pinned key: {msg}"
    return 1
  | .ok () =>
    IO.println s!"key {repr t.circuit}: the sections have the pinned digest, and the \
      expansion has the expected dimensions (Preprocesses)"
  let keyDigest ← IO.FS.readBinFile (runDir / "run" / "key")
  if keyDigest != t.key.digest then
    IO.eprintln s!"rejected {repr t.circuit}: the run names another key digest"
    return 1
  let events ← IO.FS.readBinFile (runDir / "run" / "events")
  let split := do pure (← Layout.runChains events, ← TranscriptCheck.workSites events)
  let (chains, sites) ← match split with
    | .ok v => pure v
    | .error msg =>
      IO.eprintln s!"rejected {repr t.circuit}: {msg}"
      return 1
  unless chains.size ≥ 5 do
    IO.eprintln s!"rejected {repr t.circuit}: the run has {chains.size} transcripts"
    return 1
  IO.println s!"transcript {repr t.circuit}: the five transcripts of the prover through \
    ZK.Transcript at the table of BLAKE2s, {sites.size} work sites of the reduction, the ring \
    switch and the opening"
  let mut total : TranscriptCheck.Result := { label := "all" }
  let mut digest : List UInt8 := []
  let mut digestOk := false
  let mut ms := 0
  let mut siteSearches := 0
  for k in [:5] do
    let rc := chains[k]!
    let some ctx := TranscriptCheck.chainContexts[k]?
      | IO.eprintln s!"rejected {repr t.circuit}: no context for transcript {k + 1}"
        return 1
    if ctx.label != some rc.label then
      IO.eprintln s!"rejected {repr t.circuit}: transcript {k + 1} has the label {rc.label}"
      return 1
    (← IO.getStdout).flush
    let t0 ← IO.monoMsNow
    let (res, st) ← IO.lazyPure fun _ =>
      TranscriptCheck.replayChain ZK.blake2sTable events rc (ZK.Transcript.new ctx) sites (k == 1)
    if k == 2 then
      digest ← IO.lazyPure fun _ => TranscriptCheck.digestAt ZK.blake2sTable st
    let t1 ← IO.monoMsNow
    IO.println s!"  {res.text}; {t1 - t0} ms"
    if k == 3 then
      match TranscriptCheck.absorbedAt events rc digest with
      | some e =>
        digestOk := true
        IO.println s!"  the digest of the reduction transcript at the table \
          ({TranscriptCheck.hexPrefix 8 digest}) is absorbed by the ring switch at event {e}"
      | none => IO.println s!"  DIFFERENCE: the digest of the reduction transcript at the \
          table ({TranscriptCheck.hexPrefix 8 digest}) is not absorbed by the ring switch"
    ms := ms + (t1 - t0)
    if k ≥ 2 then siteSearches := siteSearches + res.searches
    total := total.add res
  let unmatched := TranscriptCheck.unmatchedSites chains sites
  let sitesOk := unmatched.isEmpty && siteSearches == sites.size
  IO.println s!"  {sites.size} work sites of the reduction, the ring switch and the opening, \
    {siteSearches} searches replayed there, {unmatched.size} sites at no absorbed string"
  for s in unmatched do
    IO.println s!"  DIFFERENCE: no absorbed string starts at the work site at byte {s.offset} \
      ({s.bits} bits)"
  let digestWord := if digestOk then "same" else "differs"
  let sitesWord := if sitesOk then "all" else "differ"
  IO.println s!"TRANSCRIPT circuit={repr t.circuit} chains=5 events={total.events} \
    absorbs={total.absorbs} samples={total.samples} searches={total.searches} \
    sites={sitesWord} digest={digestWord} mismatches={total.mismatches} ms={ms}"
  unless sitesOk do
    IO.eprintln s!"rejected {repr t.circuit}: the searches replayed in the reduction, the ring \
      switch and the opening are not the {sites.size} work sites, one each"
    return 1
  if total.mismatches == 0 && digestOk then
    IO.println "Every sample, search and the digest of this run agree with ZK.Transcript at \
      the table of BLAKE2s. This is a test on one run, not a proof."
    return 0
  IO.eprintln s!"rejected {repr t.circuit}: the replay differs from the recording"
  return 1

def main (args : List String) : IO UInt32 := do
  if let ["--key",k,"--run",r] := args then return ← transcript k r
  IO.eprintln "usage: hinoki-transcript --key DIR --run DIR"
  return 2
