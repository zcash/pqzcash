module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.PallasAtReplay
public import PQZcash.Hinoki.Soundness.Composition.Verifier.BitAbsorbs
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Bitz.Inputs

@[expose] public section

/-!
# What the third and the fourth stage left, from the circuit transcript, by the replay

`Leaves key c claim terminal bits` says that some run of the start, the masked Pallas reduction
and the bit sumcheck leaves the circuit transcript `c`, with the claim, the terminal and the bit
sumcheck's part of the proof. `leaves?` finds them: for each place `p` of `c`'s history where the
Pallas stage may end, and each start of the history before it, it runs the start, the reduction
(with the Pallas stream rebuilt from the absorbed reads) and the bit sumcheck (with its part of
the proof read back from the absorbed messages after `p`, `bitsOf?`) against the oracles of `c`'s
history, and keeps a run that leaves `c`.

* `leaves?_eq_some_iff`: `leaves? key c` is the claim, the terminal and the bits exactly if
  `Leaves key c claim terminal bits`.
-/

namespace PQZcash.Hinoki.Composition

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec CompElliptic.Fields.Pasta
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open BitSumcheck (exchange)
open BitzTie (Leaves)

/-- What the masked Pallas reduction leaves, from what its exchange leaves. -/
theorem runTables_pallasReduction_of_reduce {O : blake3.Tables} {key : Key}
    {publicInputs : List (List Fp)} {proof : Proof} {t : Transcript}
    {claim : Pallas.Claim} {batch : Pallas.Batch} {last : Pallas.Exchange}
    (h : (Pallas.reduce key.relation ((key.relation.batch publicInputs t).runTables O).1).result O
        (Pallas.startOf key proof ((key.relation.batch publicInputs t).runTables O).2)
      = .ok ((claim, batch), last)) (hlast : last.bytes = []) :
    (key.pallasReduction publicInputs proof t).runTables O
      = .ok { claim := claim, batch := batch, transcript := last.transcript } := by
  unfold Key.pallasReduction
  rw [runTables_bind]
  dsimp only
  rw [runTables_bind]
  have h' : (((Pallas.reduce key.relation ((key.relation.batch publicInputs t).runTables O).1).run
      (Pallas.startOf key proof ((key.relation.batch publicInputs t).runTables O).2)).run).runTables
      O = .ok ((claim, batch), last) := h
  simp only [Pallas.startOf] at h'
  rw [h']
  simp [runTables_pure, hlast]

/-- The proof with another part for the bit sumcheck. -/
def proofWithBits (p : Proof) (bits : BitSumcheckProof) : Proof := { p with bits := bits }

/-- **A run of the Pallas stage that the replay finds**: the public inputs, the proof with the
Pallas stream rebuilt, and what the stage leaves. -/
structure PallasRunData where
  /-- The public inputs of the run. -/
  publicInputs : List (List Fp)
  /-- The proof, with the Pallas stream rebuilt from the absorbed reads. -/
  proof : Proof
  /-- What the Pallas stage leaves. -/
  pallas : Pallas.Output

/-- **What the third and the fourth stage left at a circuit transcript**: the claim of the
Pallas stage, the terminal of the bit sumcheck, and the bit sumcheck's part of the proof. -/
structure LeavesData where
  /-- The claim of the Pallas stage. -/
  claim : Pallas.Claim
  /-- The terminal of the bit sumcheck. -/
  terminal : BitSumcheck.Terminal
  /-- The bit sumcheck's part of the proof. -/
  bits : BitSumcheckProof

/-- **The runs of the Pallas stage that end at place `p`** of a history, against its oracles:
for each candidate start before it, the public inputs, the proof with the Pallas stream rebuilt,
the start's transcript and what the stage leaves, if it leaves the history up to `p`. -/
def pallasOutputs (key : Key) (hist : List Transcript.Entry) (p : ℕ) : List PallasRunData :=
  (pallasStarts key ⟨.circuitProof, hist.take p⟩).filterMap fun d0 =>
    match (Verifier.start key.header d0.publicInputs d0.proof).runTables (canon hist) with
    | none => none
    | some start =>
      match (key.pallasReduction d0.publicInputs (proofWithPallas d0.proof (streamAfter
          (hist.take p) ((key.relation.batch d0.publicInputs start).runTables (canon hist)).2))
          start).runTables (canon hist) with
      | .ok pallas =>
        if pallas.transcript = ⟨.circuitProof, hist.take p⟩ then
          some
            { publicInputs := d0.publicInputs,
              proof := proofWithPallas d0.proof (streamAfter (hist.take p)
                ((key.relation.batch d0.publicInputs start).runTables (canon hist)).2),
              pallas := pallas }
        else none
      | .error _ => none

/-- **What the two stages left at the circuit transcript `c`, by the replay**: the claim of the
Pallas stage, the terminal of the bit sumcheck, and the bit sumcheck's part of the proof, of the
first run that the search finds. -/
def leaves? (key : Key) (c : Transcript) : Option LeavesData :=
  (List.range (c.history.length + 1)).findSome? fun p =>
    (pallasOutputs key c.history p).findSome? fun run =>
      match bitsOf? ((c.history.drop p).filterMap absorbed?) with
      | none => none
      | some bits =>
        match (key.bitSumcheck run.pallas.batch.words (proofWithBits run.proof bits)
            run.pallas.transcript).runTables (canon c.history) with
        | .ok out =>
          if out.transcript = c then
            some { claim := run.pallas.claim, terminal := out.terminal, bits := bits }
          else none
        | .error _ => none

/-- **What the replay finds was left by a run.** -/
theorem leaves?_sound {key : Key} {c : Transcript} {claim : Pallas.Claim}
    {terminal : BitSumcheck.Terminal} {bits : BitSumcheckProof}
    (h : leaves? key c = some { claim := claim, terminal := terminal, bits := bits }) :
    Leaves key c claim terminal bits := by
  obtain ⟨p, -, hp⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨⟨pubs, proof, pallas⟩, hmem, hrun⟩ := List.exists_of_findSome?_eq_some hp
  unfold pallasOutputs at hmem
  obtain ⟨d0, -, hd0⟩ := List.mem_filterMap.mp hmem
  split at hd0
  · exact absurd hd0 (by simp)
  · rename_i start hstart
    split at hd0
    · rename_i pallas' hpallas
      split at hd0
      · rw [Option.some.injEq, PallasRunData.mk.injEq] at hd0
        obtain ⟨rfl, rfl, rfl⟩ := hd0
        dsimp only at hrun
        split at hrun
        · exact absurd hrun (by simp)
        · rename_i bits' hbits
          split at hrun
          · rename_i out hout
            split at hrun
            · rename_i hc
              rw [Option.some.injEq, LeavesData.mk.injEq] at hrun
              obtain ⟨rfl, rfl, rfl⟩ := hrun
              exact ⟨canon c.history, d0.publicInputs, proofWithBits (proofWithPallas d0.proof
                (streamAfter (c.history.take p) ((key.relation.batch d0.publicInputs
                  start).runTables (canon c.history)).2)) bits', start, pallas', out, hstart,
                hpallas, hout, hc, rfl, rfl, rfl⟩
            · exact absurd hrun (by simp)
          · exact absurd hrun (by simp)
      · exact absurd hd0 (by simp)
    · exact absurd hd0 (by simp)


/-- **The start of a run is among the candidate starts** of a state of the circuit transcript
after it, with the same public inputs and the same start of the verifier. -/
theorem exists_pallasStart {key : Key} {O : blake3.Tables} {pubs : List (List Fp)} {proof : Proof}
    {start : Transcript} (hstart : (Verifier.start key.header pubs proof).runTables O = some start)
    {hist : List Transcript.Entry} (hprefix : start.history <+: hist) :
    ∃ d0 ∈ pallasStarts key ⟨.circuitProof, hist⟩, d0.publicInputs = pubs
      ∧ Verifier.start key.header d0.publicInputs d0.proof
        = Verifier.start key.header pubs proof := by
  obtain ⟨seed, hseed⟩ := start_eq_startState hstart
  let d1 : PointData := { publicInputs := pubs, proof := proof, seed := seed, blocks := [] }
  obtain ⟨d0, hd0, hpubs, hblocks⟩ := exists_pointCandidates key d1
  have hd1 : d1.state key = start := by
    rw [hseed]
    rfl
  have hd1' : d1.state key = ⟨.circuitProof, hist.take start.history.length⟩ := by
    rw [hd1]
    obtain ⟨rest, hrest⟩ := hprefix
    have hctx : start.context = .circuitProof := by rw [hseed]; rfl
    cases start
    simp only at hctx hrest ⊢
    rw [hctx, ← hrest, List.take_left' rfl]
  refine ⟨d0, ?_, hpubs, ?_⟩
  · unfold pallasStarts
    refine List.mem_flatMap.mpr ⟨start.history.length, List.mem_range.mpr ?_, ?_⟩
    · exact Nat.lt_succ_of_le hprefix.length_le
    · rw [← hd1']
      exact hd0
  · have hstate := (of_mem_pointCandidates hd0).2
    have hb0 : d0.blocks = [] := hblocks
    unfold PointData.state at hstate
    rw [hb0, hpubs] at hstate
    rw [hpubs]
    exact start_eq_of_startState hstate

/-- **What a run left is what the replay finds.** -/
theorem leaves?_complete {key : Key} {c : Transcript} {claim : Pallas.Claim}
    {terminal : BitSumcheck.Terminal} {bits : BitSumcheckProof}
    (h : Leaves key c claim terminal bits) :
    leaves? key c = some { claim := claim, terminal := terminal, bits := bits } := by
  have h' := h
  obtain ⟨O, pubs, proof, start, pallas, out, hstart, hpallas, hbits, hc, hclaim, hterm,
    hbitsEq⟩ := h'
  obtain ⟨last, hred, hlastBytes, hpt⟩ := Pallas.reduce_of_pallasReduction hpallas
  set B := (key.relation.batch pubs start).runTables O with hB
  obtain ⟨ch, hex, hterminal⟩ := Key.exchange_of_bitSumcheckWithin hbits
  obtain ⟨hctxLast, hgrow⟩ := (pallasReplays_reduce key.relation B.1).recorded.grows O _ _ last hred
  obtain ⟨em, hem, hpallasBytes⟩ := readsAbsorbed_reduce key.relation B.1 O _ _ last hred
  rw [hlastBytes, List.append_nil] at hpallasBytes
  obtain ⟨entries, hentries, hmsgs⟩ := absorbsMsgs_exchange _ _ _ proof.bits O _ _ _ hex
  have hstartOf : (Pallas.startOf key proof B.2).transcript.history
      = B.2.history ++ [.absorbed "masked Pallas circuit reduction v2".toUTF8.toList] := rfl
  have hch : c.history = last.transcript.history ++ entries := by
    rw [← hc, hentries, hpt]
  have hlastC : last.transcript.history <+: c.history := by
    rw [hch]
    exact List.prefix_append _ _
  have hBlast : B.2.history <+: last.transcript.history := by
    refine List.IsPrefix.trans ?_ hgrow
    show B.2.history <+: (Pallas.startOf key proof B.2).transcript.history
    rw [hstartOf]
    exact List.prefix_append _ _
  have hstartB : start.history <+: B.2.history := by
    rw [hB, transcript_batch, history_afterChallenges]
    exact List.prefix_append _ _
  obtain ⟨seed, hseed⟩ := start_eq_startState hstart
  have hctxStart : start.context = .circuitProof := by rw [hseed]; rfl
  have hctxB : B.2.context = start.context := by
    rw [hB, transcript_batch, context_afterChallenges]
  have hctxL : last.transcript.context = .circuitProof := by
    have : last.transcript.context = (Pallas.startOf key proof B.2).transcript.context := hctxLast
    rw [this]
    show (B.2.absorb _).context = _
    rw [Transcript.absorb]
    dsimp only
    rw [hctxB, hctxStart]
  set p := last.transcript.history.length with hp
  have htake : c.history.take p = last.transcript.history := by
    rw [hch, List.take_left' hp.symm]
  have hdrop : c.history.drop p = entries := by
    rw [hch, List.drop_left' hp.symm]
  have hcp : (⟨.circuitProof, c.history.take p⟩ : Transcript) = last.transcript := by
    rw [htake, ← hctxL]
  -- the candidate start
  obtain ⟨d0, hd0, hpubs, hsame⟩ := exists_pallasStart hstart
    (hist := c.history.take p) (by rw [htake]; exact hstartB.trans hBlast)
  have hstart0 : (Verifier.start key.header d0.publicInputs d0.proof).runTables (canon c.history)
      = some start := by
    rw [hsame]
    exact runTables_start_canon hstart (hstartB.trans (hBlast.trans hlastC))
  have hbatch0 : (key.relation.batch d0.publicInputs start).runTables (canon c.history) = B := by
    rw [hpubs]
    exact runTables_batch_canon O _ _ start (by rw [hctxStart]; exact ⟨by decide, by decide⟩)
      c.history (hBlast.trans hlastC)
  have hstream : streamAfter (c.history.take p) B.2 = proof.pallas := by
    have hpb : proof.pallas = absorbedBytes em := hpallasBytes
    rw [streamAfter, htake, hem, hstartOf, hpb]
    simp
  have hred0 : (Pallas.reduce key.relation B.1).result (canon c.history)
      (Pallas.startOf key (proofWithPallas d0.proof proof.pallas) B.2) = .ok ((pallas.claim,
        pallas.batch), last) :=
    (pallasReplays_reduce key.relation B.1).replays O _ _ last (by
      show OrdinaryContext (B.2.absorb _).context
      rw [Transcript.absorb]
      dsimp only
      rw [hctxB, hctxStart]
      exact ⟨by decide, by decide⟩) hred c.history hlastC
  have hpallas0 : (key.pallasReduction d0.publicInputs (proofWithPallas d0.proof
      (streamAfter (c.history.take p) B.2)) start).runTables (canon c.history) = .ok pallas := by
    rw [hstream]
    have := runTables_pallasReduction_of_reduce (O := canon c.history) (key := key)
      (publicInputs := d0.publicInputs) (proof := proofWithPallas d0.proof proof.pallas)
      (t := start) (by rw [hbatch0]; exact hred0) hlastBytes
    rw [this, ← hpt]
  have hmem :
      ({ publicInputs := d0.publicInputs,
         proof := proofWithPallas d0.proof (streamAfter (c.history.take p) B.2),
         pallas := pallas } : PallasRunData) ∈ pallasOutputs key c.history p := by
    unfold pallasOutputs
    refine List.mem_filterMap.mpr ⟨d0, hd0, ?_⟩
    rw [hstart0]
    dsimp only
    rw [hbatch0, hpallas0]
    dsimp only
    simp only [show pallas.transcript = ⟨.circuitProof, c.history.take p⟩ by rw [hcp, hpt],
      ↓reduceIte]
  have hbitsOf : bitsOf? ((c.history.drop p).filterMap absorbed?) = some proof.bits := by
    rw [hdrop, hmsgs]
    exact bitsOf?_messages proof.bits
  have hex0 := (bitReplays_exchange BitSumcheck.sampleAttempts key.relation.columnBits key.logBits
    proof.bits).replays O _ _ _ (by
      show OrdinaryContext pallas.transcript.context
      rw [hpt, hctxL]
      exact ⟨by decide, by decide⟩) hex c.history (by rw [← hc]; exact List.prefix_refl _)
  have hbits0 : (key.bitSumcheck pallas.batch.words (proofWithBits (proofWithPallas d0.proof
      (streamAfter (c.history.take p) B.2)) proof.bits) pallas.transcript).runTables
      (canon c.history) = .ok out := by
    have hex0' : (exchange BitSumcheck.sampleAttempts key.relation.columnBits key.logBits
        (proofWithBits (proofWithPallas d0.proof (streamAfter (c.history.take p) B.2))
          proof.bits).bits).result (canon c.history) pallas.transcript
        = .ok (ch, out.transcript) := hex0
    have hsame : (key.bitSumcheck pallas.batch.words (proofWithBits (proofWithPallas d0.proof
        (streamAfter (c.history.take p) B.2)) proof.bits) pallas.transcript).runTables
        (canon c.history) = (key.bitSumcheck pallas.batch.words proof pallas.transcript).runTables
        O := by
      unfold Key.bitSumcheck
      rw [Key.runTables_bitSumcheckWithin, Key.runTables_bitSumcheckWithin, hex0', hex]
      rfl
    rw [hsame]
    exact hbits
  obtain ⟨x, hx⟩ : ∃ x, leaves? key c = some x := by
    unfold leaves?
    rw [← Option.isSome_iff_exists, List.findSome?_isSome_iff]
    refine ⟨p, List.mem_range.mpr (Nat.lt_succ_of_le ?_), ?_⟩
    · rw [hch]
      simp [hp]
    · rw [List.findSome?_isSome_iff]
      refine ⟨_, hmem, ?_⟩
      dsimp only
      rw [hbitsOf]
      dsimp only
      rw [hbits0]
      dsimp only
      simp only [hc, ↓reduceIte]
      rfl
  obtain ⟨claim', terminal', bits'⟩ := x
  obtain ⟨rfl, rfl, rfl⟩ := (leaves?_sound hx).unique h
  exact hx

/-- **The replay decides what the two stages left at a circuit transcript.** -/
theorem leaves?_eq_some_iff {key : Key} {c : Transcript} {claim : Pallas.Claim}
    {terminal : BitSumcheck.Terminal} {bits : BitSumcheckProof} :
    leaves? key c = some { claim := claim, terminal := terminal, bits := bits }
      ↔ Leaves key c claim terminal bits :=
  ⟨leaves?_sound, leaves?_complete⟩

end PQZcash.Hinoki.Composition
