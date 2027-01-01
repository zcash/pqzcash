module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.PallasReads
public import PQZcash.Hinoki.Soundness.Composition.Verifier.PallasStartReplay
public import PQZcash.Hinoki.Soundness.Composition.Verifier.PointTest

@[expose] public section

/-!
# The datum of a state of the masked Pallas exchange, by the replay

`PallasAt key step k s d` says that some run (some oracles, public inputs and proof) of the start,
the batch of the equations and the part `step` of the exchange leaves the state `s`, with `k`
more entries, and the datum `d`. `pallasAt?` decides it, and finds the datum: for each start of
the history that reads back as the start of the verifier (`pointCandidates`), it runs the start,
the batch and the step against the oracles of `s`'s history (`canon`), with the Pallas stream
rebuilt from the absorbed entries after the batch (`absorbedBytes`), and keeps a run that leaves
`s`.

* `pallasAt?_sound`: what it finds is a datum of the state.
* `pallasAt?_complete`: a datum of the state is what it finds, for a part that replays
  (`PallasReplays`) and absorbs what it reads (`ReadsAbsorbed`).
-/

namespace PQZcash.Hinoki.Composition

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec CompElliptic.Fields.Pasta
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open Pallas (Exchange)

variable {α : Type}

/-- The proof with another Pallas stream. -/
def proofWithPallas (p : Proof) (bytes : List UInt8) : Proof := { p with pallas := bytes }

/-- The Pallas stream that a history gives after the batch of the equations, whose transcript is
`batched`: the absorbed bytes of the entries after it and the tag of the reduction. -/
def streamAfter (hist : List Transcript.Entry) (batched : Transcript) : List UInt8 :=
  absorbedBytes (hist.drop (batched.history.length + 1))

/-- **The run of the stage from a candidate start**, against the oracles of `s`'s history: the
start of the verifier, the batch of the equations, and the part `step`, from the Pallas stream of
the entries after the batch; its datum, if it leaves `s` with `k` more entries. -/
def pallasRun? (key : Key) (step : Pallas.Batch → Pallas.Step α) (k : ℕ) (s : Transcript)
    (d0 : PointData) : Option (PallasData α) :=
  match (Verifier.start key.header d0.publicInputs d0.proof).runTables (canon s.history) with
  | none => none
  | some start =>
    match (step ((key.relation.batch d0.publicInputs start).runTables (canon s.history)).1).result
        (canon s.history) (Pallas.startOf key (proofWithPallas d0.proof (streamAfter s.history
          ((key.relation.batch d0.publicInputs start).runTables (canon s.history)).2))
          ((key.relation.batch d0.publicInputs start).runTables (canon s.history)).2) with
    | .ok (a, mid) =>
      if mid.transcript.history ++ s.history.drop mid.transcript.history.length = s.history
          ∧ s.history.length = mid.transcript.history.length + k
          ∧ s.context = mid.transcript.context then
        some { batch := ((key.relation.batch d0.publicInputs start).runTables (canon s.history)).1
               result := a
               checks := mid.checks }
      else none
    | .error _ => none

/-- The candidate starts of a state: the data of each start of its history that reads back as
the state of an accepted start of the verifier. -/
def pallasStarts (key : Key) (s : Transcript) : List PointData :=
  (List.range (s.history.length + 1)).flatMap fun j =>
    pointCandidates key 0 ⟨.circuitProof, s.history.take j⟩

/-- **The datum of a state of the masked Pallas exchange, by the replay**: the first candidate
start from which the run against the oracles of the state's history leaves the state. -/
def pallasAt? (key : Key) (step : Pallas.Batch → Pallas.Step α) (k : ℕ) (s : Transcript) :
    Option (PallasData α) :=
  (pallasStarts key s).findSome? (pallasRun? key step k s)

/-- The start of the verifier reads only the header and the nonce of the proof. -/
theorem start_withPallas (key : Verifier.KeyHeader) (publicInputs : List (List Fp)) (p : Proof)
    (bytes : List UInt8) :
    Verifier.start key publicInputs (proofWithPallas p bytes) = Verifier.start key publicInputs p :=
  rfl

/-- **What the replay finds is a datum of the state.** -/
theorem pallasRun?_sound {key : Key} {step : Pallas.Batch → Pallas.Step α} {k : ℕ}
    {s : Transcript} {d0 : PointData} {d : PallasData α} (h : pallasRun? key step k s d0 = some d) :
    PallasAt key step k s d := by
  unfold pallasRun? at h
  split at h
  · exact absurd h (by simp)
  · rename_i start hstart
    split at h
    · rename_i a mid hrun
      split at h
      · rename_i hcond
        obtain ⟨hhist, hlen, hctx⟩ := hcond
        rw [Option.some.injEq] at h
        subst h
        refine ⟨canon s.history, d0.publicInputs, proofWithPallas d0.proof (streamAfter s.history
          ((key.relation.batch d0.publicInputs start).runTables (canon s.history)).2), start, mid,
          s.history.drop mid.transcript.history.length, ?_, hrun, ?_, ?_, rfl, rfl⟩
        · rw [start_withPallas]
          exact hstart
        · simp only [List.length_drop]
          omega
        · cases s
          simp only at hhist hctx ⊢
          rw [hhist, hctx]
      · exact absurd h (by simp)
    · exact absurd h (by simp)

/-- What `pallasAt?` finds is a datum of the state. -/
theorem pallasAt?_sound {key : Key} {step : Pallas.Batch → Pallas.Step α} {k : ℕ}
    {s : Transcript} {d : PallasData α} (h : pallasAt? key step k s = some d) :
    PallasAt key step k s d := by
  obtain ⟨d0, -, hd0⟩ := List.exists_of_findSome?_eq_some h
  exact pallasRun?_sound hd0


/-- **Two proofs whose starts leave the same state start alike**: their headers and their nonces
are the same, so the start of the verifier is the same computation. -/
theorem start_eq_of_startState {key : Verifier.KeyHeader} {publicInputs : List (List Fp)}
    {p q : Proof} {seed seed' : Vector UInt8 32}
    (h : startState key publicInputs p seed = startState key publicInputs q seed') :
    Verifier.start key publicInputs p = Verifier.start key publicInputs q := by
  have hh := congrArg Transcript.history h
  simp only [startState] at hh
  obtain ⟨hheader, htail⟩ := List.append_inj hh (by simp [length_header key publicInputs p q])
  have hheader' : Verifier.header key publicInputs p = Verifier.header key publicInputs q :=
    List.map_injective_iff.mpr (fun a b hab => by injection hab) hheader
  have hnonce : encodeU64 p.nonce.toNat = encodeU64 q.nonce.toNat := by
    simp only [List.cons.injEq, Transcript.Entry.absorbed.injEq, and_true] at htail
    exact htail.2
  have hnonce' : p.nonce = q.nonce := by
    have := congrArg ofListLE hnonce
    rw [encodeU64, encodeU64, ofListLE_toListLE, ofListLE_toListLE,
      Nat.mod_eq_of_lt (by have := p.nonce.toNat_lt; norm_num at this ⊢; omega),
      Nat.mod_eq_of_lt (by have := q.nonce.toNat_lt; norm_num at this ⊢; omega)] at this
    exact UInt64.toNat_inj.mp this
  unfold Verifier.start Verifier.circuitTranscript
  rw [hheader', hnonce']

/-- **A datum of the state is what the replay finds**, for a part of the exchange that replays
and absorbs what it reads. -/
theorem pallasAt?_complete {key : Key} {step : Pallas.Batch → Pallas.Step α} {k : ℕ}
    {s : Transcript} {d : PallasData α} (hrep : ∀ b, PallasReplays (step b))
    (hreads : ∀ b, ReadsAbsorbed (step b)) (h : PallasAt key step k s d) :
    pallasAt? key step k s = some d := by
  have h' := h
  obtain ⟨O, pubs, proof, start, mid, entries, hstart, hrun, hlen, hs, -, -⟩ := h'
  set B := (key.relation.batch pubs start).runTables O with hB
  have hsh : s.history = mid.transcript.history ++ entries := by rw [hs]
  obtain ⟨-, hgrow⟩ := (hrep B.1).recorded.grows O _ _ mid hrun
  obtain ⟨em, hem, hpallas⟩ := hreads B.1 O _ _ mid hrun
  have hstartOf : (Pallas.startOf key proof B.2).transcript.history
      = B.2.history ++ [.absorbed "masked Pallas circuit reduction v2".toUTF8.toList] := rfl
  obtain ⟨seed, hseed⟩ := start_eq_startState hstart
  have hbatchP : start.history <+: B.2.history := by
    rw [hB, transcript_batch, history_afterChallenges]
    exact List.prefix_append _ _
  have hmidS : mid.transcript.history <+: s.history := by
    rw [hsh]
    exact List.prefix_append _ _
  have hBS : B.2.history <+: s.history := by
    refine List.IsPrefix.trans ?_ (hgrow.trans hmidS)
    show B.2.history <+: (Pallas.startOf key proof B.2).transcript.history
    rw [hstartOf]
    exact List.prefix_append _ _
  have hstartS : start.history <+: s.history := hbatchP.trans hBS
  -- the candidate start
  let d1 : PointData := { publicInputs := pubs, proof := proof, seed := seed, blocks := [] }
  obtain ⟨d0, hd0, hpubs, hblocks⟩ := exists_pointCandidates key d1
  have hd1 : d1.state key = start := by
    rw [hseed]
    rfl
  have hd1' : d1.state key = ⟨.circuitProof, s.history.take start.history.length⟩ := by
    rw [hd1]
    obtain ⟨rest, hrest⟩ := hstartS
    have hctx : start.context = .circuitProof := by rw [hseed]; rfl
    cases start
    simp only at hctx hrest ⊢
    rw [hctx, ← hrest, List.take_left']
    rfl
  have hmem : d0 ∈ pallasStarts key s := by
    unfold pallasStarts
    refine List.mem_flatMap.mpr ⟨start.history.length, List.mem_range.mpr ?_, ?_⟩
    · exact Nat.lt_succ_of_le hstartS.length_le
    · rw [← hd1']
      exact hd0
  -- its run against the oracles of the history
  have hctxStart : OrdinaryContext start.context := by
    rw [hseed]
    show OrdinaryContext Context.circuitProof
    exact ⟨by decide, by decide⟩
  have hsame : Verifier.start key.header d0.publicInputs d0.proof
      = Verifier.start key.header pubs proof := by
    have hstate := (of_mem_pointCandidates hd0).2
    have hb0 : d0.blocks = [] := hblocks
    unfold PointData.state at hstate
    rw [hb0, hpubs] at hstate
    rw [hpubs]
    exact start_eq_of_startState hstate
  have hstart0 : (Verifier.start key.header d0.publicInputs d0.proof).runTables (canon s.history)
      = some start := by
    rw [hsame]
    exact runTables_start_canon hstart hstartS
  have hbatch0 : (key.relation.batch d0.publicInputs start).runTables (canon s.history) = B := by
    rw [hpubs]
    exact runTables_batch_canon O _ _ start hctxStart s.history hBS
  have hdrop : s.history.drop (B.2.history.length + 1) = em ++ entries := by
    rw [hsh, hem, hstartOf]
    simp
  obtain ⟨read, hread, hcons⟩ := (hrep B.1).consumes O _ _ mid hrun
  have hreadEq : read = absorbedBytes em := by
    have : read ++ mid.bytes = absorbedBytes em ++ mid.bytes := hread.symm.trans hpallas
    exact List.append_cancel_right this
  have hrunO := hcons (absorbedBytes entries)
  have hstate0 : Pallas.startOf key (proofWithPallas d0.proof (streamAfter s.history B.2)) B.2
      = pallasStream.withBytes (Pallas.startOf key proof B.2) (read ++ absorbedBytes entries) := by
    rw [streamAfter, hdrop, absorbedBytes_append, hreadEq]
    rfl
  have hctxB : B.2.context = start.context := by
    rw [hB, transcript_batch, context_afterChallenges]
  have hrunC := (hrep B.1).replays O _ _ _ (by
      show OrdinaryContext (B.2.absorb _).context
      rw [Transcript.absorb]
      dsimp only
      rw [hctxB]
      exact hctxStart) hrunO s.history hmidS
  have hrun0 : pallasRun? key step k s d0
      = some { batch := B.1, result := d.result, checks := mid.checks } := by
    unfold pallasRun?
    rw [hstart0]
    dsimp only
    rw [hbatch0, hstate0, hrunC]
    dsimp only
    have hcond : mid.transcript.history ++ s.history.drop mid.transcript.history.length = s.history
        ∧ s.history.length = mid.transcript.history.length + k
        ∧ s.context = mid.transcript.context := by
      refine ⟨?_, ?_, ?_⟩
      · rw [hsh]
        simp
      · rw [hsh, List.length_append, hlen]
      · rw [hs]
    split
    · rfl
    · rename_i hnot
      exact absurd hcond hnot
  -- the first that it finds is the datum
  obtain ⟨d', hd'⟩ : ∃ d', pallasAt? key step k s = some d' := by
    unfold pallasAt?
    rw [← Option.isSome_iff_exists, List.findSome?_isSome_iff]
    exact ⟨d0, hmem, by rw [hrun0]; rfl⟩
  rw [hd', PallasAt.unique (fun b => (hrep b).recorded) (pallasAt?_sound hd') h]

/-- **The replay decides the datum of a state**, for a part of the exchange that replays and
absorbs what it reads: `pallasAt?` finds `d` exactly if `d` is a datum of the state. -/
theorem pallasAt?_eq_some_iff {key : Key} {step : Pallas.Batch → Pallas.Step α} {k : ℕ}
    {s : Transcript} {d : PallasData α} (hrep : ∀ b, PallasReplays (step b))
    (hreads : ∀ b, ReadsAbsorbed (step b)) :
    pallasAt? key step k s = some d ↔ PallasAt key step k s d :=
  ⟨pallasAt?_sound, pallasAt?_complete hrep hreads⟩

end PQZcash.Hinoki.Composition
