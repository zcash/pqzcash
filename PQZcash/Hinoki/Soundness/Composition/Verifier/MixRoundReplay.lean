module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.LeavesReplay
public import PQZcash.Hinoki.Soundness.Composition.Verifier.BitSumcheck

@[expose] public section

/-!
# The data of the bit sumcheck's mixes and rounds, by the replay

`MixAt key j s d` and `RoundAt key i s d` say that some run of the start, the masked Pallas
reduction and the part of the bit sumcheck before mix `j` (before the challenge of round `i`)
leaves the state `s`, up to samples that were no element, with the datum `d`. `mixAt?` and
`roundAt?` find the datum: for each place `p` where the Pallas stage may end and each run of it
there (`pallasOutputs`), they read the bit sumcheck's part of the proof back from the absorbed
entries after `p` (`bitsOf?`), run the part against the oracles of `s`'s history, and keep a run
that leaves `s`.

* `mixAt?_eq_some_iff`, `roundAt?_eq_some_iff`.
-/

namespace PQZcash.Hinoki.Composition

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec CompElliptic.Fields.Pasta
open PQZcash.Fields PQZcash.Fields.Fp64
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open BitSumcheck (exchange)

/-- **A run of the Pallas stage is among the runs that the replay finds** at the place where it
ends, for a history that its transcript is a start of: with the same public inputs, a proof with
the same Pallas stream, and the same output. -/
theorem exists_mem_pallasOutputs {key : Key} {O : blake3.Tables} {pubs : List (List Fp)}
    {proof : Proof} {start : Transcript} {pallas : Pallas.Output}
    (hstart : (Verifier.start key.header pubs proof).runTables O = some start)
    (hpallas : (key.pallasReduction pubs proof start).runTables O = .ok pallas)
    {hist : List Transcript.Entry} (hprefix : pallas.transcript.history <+: hist) :
    ∃ proof', ({ publicInputs := pubs, proof := proof', pallas := pallas } : PallasRunData)
        ∈ pallasOutputs key hist pallas.transcript.history.length
      ∧ pallas.transcript.context = .circuitProof := by
  obtain ⟨last, hred, hlastBytes, hpt⟩ := Pallas.reduce_of_pallasReduction hpallas
  set B := (key.relation.batch pubs start).runTables O with hB
  obtain ⟨hctxLast, hgrow⟩ := (pallasReplays_reduce key.relation B.1).recorded.grows O _ _ last hred
  obtain ⟨em, hem, hpallasBytes⟩ := readsAbsorbed_reduce key.relation B.1 O _ _ last hred
  rw [hlastBytes, List.append_nil] at hpallasBytes
  have hstartOf : (Pallas.startOf key proof B.2).transcript.history
      = B.2.history ++ [.absorbed "masked Pallas circuit reduction v2".toUTF8.toList] := rfl
  have hlastC : last.transcript.history <+: hist := by rw [← hpt]; exact hprefix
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
  obtain ⟨rest, hrest⟩ := hlastC
  have htake : hist.take pallas.transcript.history.length = last.transcript.history := by
    rw [hpt, ← hrest, List.take_left' rfl]
  have hcp : (⟨.circuitProof, hist.take pallas.transcript.history.length⟩ : Transcript)
      = pallas.transcript := by
    rw [htake, hpt, ← hctxL]
  obtain ⟨d0, hd0, hpubs, hsame⟩ := exists_pallasStart hstart
    (hist := hist.take pallas.transcript.history.length)
    (by rw [htake]; exact hstartB.trans hBlast)
  have hlastH : last.transcript.history <+: hist := by rw [← hrest]; exact List.prefix_append _ _
  have hstart0 : (Verifier.start key.header d0.publicInputs d0.proof).runTables (canon hist)
      = some start := by
    rw [hsame]
    exact runTables_start_canon hstart (hstartB.trans (hBlast.trans hlastH))
  have hbatch0 : (key.relation.batch d0.publicInputs start).runTables (canon hist) = B := by
    rw [hpubs]
    exact runTables_batch_canon O _ _ start (by rw [hctxStart]; exact ⟨by decide, by decide⟩)
      hist (hBlast.trans hlastH)
  have hstream : streamAfter (hist.take pallas.transcript.history.length) B.2 = proof.pallas := by
    have hpb : proof.pallas = absorbedBytes em := hpallasBytes
    rw [streamAfter, htake, hem, hstartOf, hpb]
    simp
  have hred0 : (Pallas.reduce key.relation B.1).result (canon hist)
      (Pallas.startOf key (proofWithPallas d0.proof proof.pallas) B.2) = .ok ((pallas.claim,
        pallas.batch), last) :=
    (pallasReplays_reduce key.relation B.1).replays O _ _ last (by
      show OrdinaryContext (B.2.absorb _).context
      rw [Transcript.absorb]
      dsimp only
      rw [hctxB, hctxStart]
      exact ⟨by decide, by decide⟩) hred hist hlastH
  have hpallas0 : (key.pallasReduction d0.publicInputs (proofWithPallas d0.proof
      (streamAfter (hist.take pallas.transcript.history.length) B.2)) start).runTables
      (canon hist) = .ok pallas := by
    rw [hstream]
    have := runTables_pallasReduction_of_reduce (O := canon hist) (key := key)
      (publicInputs := d0.publicInputs) (proof := proofWithPallas d0.proof proof.pallas)
      (t := start) (by rw [hbatch0]; exact hred0) hlastBytes
    rw [this, ← hpt]
  refine ⟨proofWithPallas d0.proof (streamAfter (hist.take pallas.transcript.history.length) B.2),
    ?_, by rw [hpt]; exact hctxL⟩
  unfold pallasOutputs
  refine List.mem_filterMap.mpr ⟨d0, hd0, ?_⟩
  rw [hstart0]
  dsimp only
  rw [hbatch0, hpallas0]
  dsimp only
  rw [hpubs]
  split
  · rfl
  · rename_i hn
    exact absurd hcp.symm hn

/-- Whether every entry is a sample. -/
def allSampled (entries : List Transcript.Entry) : Bool :=
  entries.all fun e => match e with
    | .sampled _ => true
    | .absorbed _ => false

/-- The samples of a list of entries that are all samples. -/
def sampledBytes (entries : List Transcript.Entry) : List (List UInt8) :=
  entries.filterMap fun e => match e with
    | .sampled out => some out
    | .absorbed _ => none

/-- Entries that are all samples are the samples of their bytes. -/
theorem eq_of_allSampled {entries : List Transcript.Entry} (h : allSampled entries = true) :
    entries = (sampledBytes entries).map .sampled := by
  induction entries with
  | nil => rfl
  | cons e es ih =>
    simp only [allSampled, List.all_cons, Bool.and_eq_true] at h
    cases e with
    | sampled out =>
      have h2 := ih h.2
      simp only [sampledBytes, List.filterMap_cons, List.map_cons, List.cons.injEq, true_and]
      exact h2
    | absorbed m => simp at h

/-- Samples are all samples. -/
theorem allSampled_map (failed : List (List UInt8)) : allSampled (failed.map .sampled) = true := by
  simp [allSampled]

/-- Samples absorb nothing. -/
theorem filterMap_absorbed?_sampled (failed : List (List UInt8)) :
    (failed.map Transcript.Entry.sampled).filterMap absorbed? = [] := by
  induction failed with
  | nil => rfl
  | cons f fs ih => simp [absorbed?]


/-! ## The mixes -/

/-- **The datum of mix `j` at the state `s`, by the replay.** -/
def mixAt? (key : Key) (j : ℕ) (s : Transcript) : Option MixData :=
  (List.range (s.history.length + 1)).findSome? fun p =>
    (pallasOutputs key s.history p).findSome? fun run =>
      match bitsOf? ((s.history.drop p).filterMap absorbed?) with
      | none => none
      | some bits =>
        match (mixPrefix BitSumcheck.sampleAttempts bits j).result (canon s.history)
            run.pallas.transcript with
        | .ok (earlier, mid) =>
          if s.context = mid.context ∧ mid.history <+: s.history
              ∧ allSampled (s.history.drop mid.history.length) = true then
            some { words := run.pallas.batch.words, columns := bits.columns, earlier := earlier }
          else none
        | .error _ => none

/-- **What the replay finds is the datum of the mix.** -/
theorem mixAt?_sound {key : Key} {j : ℕ} {s : Transcript} {d : MixData}
    (h : mixAt? key j s = some d) : MixAt key j s d := by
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
        · rename_i bits hbits
          split at hrun
          · rename_i earlier mid hmix
            split at hrun
            · rename_i hcond
              obtain ⟨hctx, ⟨rest, hrest⟩, hall⟩ := hcond
              rw [Option.some.injEq] at hrun
              subst hrun
              have hdrop : s.history.drop mid.history.length = rest := by
                rw [← hrest, List.drop_left' rfl]
              rw [hdrop] at hall
              refine ⟨canon s.history, d0.publicInputs, proofWithBits (proofWithPallas d0.proof
                (streamAfter (s.history.take p) ((key.relation.batch d0.publicInputs
                  start).runTables (canon s.history)).2)) bits, start, pallas', mid,
                sampledBytes rest, hstart, hpallas, hmix, ?_, rfl, rfl⟩
              rw [← eq_of_allSampled hall]
              cases s
              simp only at hctx hrest ⊢
              rw [hctx, hrest]
            · exact absurd hrun (by simp)
          · exact absurd hrun (by simp)
      · exact absurd hd0 (by simp)
    · exact absurd hd0 (by simp)


/-- **The datum of a mix is what the replay finds.** -/
theorem mixAt?_complete {key : Key} {j : ℕ} {s : Transcript} {d : MixData} (h : MixAt key j s d) :
    mixAt? key j s = some d := by
  have h' := h
  obtain ⟨O, pubs, proof, start, pallas, mid, failed, hstart, hpallas, hmix, hs, hwords,
    hcolumns⟩ := h'
  obtain ⟨entries, hentries, hmsgs⟩ := absorbsMsgs_mixPrefix _ proof.bits j O _ _ _ hmix
  obtain ⟨hctxMid, -⟩ := (bitReplays_mixPrefix BitSumcheck.sampleAttempts proof.bits j).grows O _
    _ _ hmix
  have hsh : s.history
      = pallas.transcript.history ++ entries ++ failed.map Transcript.Entry.sampled := by
    rw [hs]
    show mid.history ++ _ = _
    rw [hentries]
  have hprefix : pallas.transcript.history <+: s.history := by
    rw [hsh, List.append_assoc]
    exact List.prefix_append _ _
  obtain ⟨proof', hmem, hctxP⟩ := exists_mem_pallasOutputs hstart hpallas hprefix
  set p := pallas.transcript.history.length with hp
  have hdrop : s.history.drop p = entries ++ failed.map Transcript.Entry.sampled := by
    rw [hsh, List.append_assoc, List.drop_left' hp.symm]
  have hbitsOf : bitsOf? ((s.history.drop p).filterMap absorbed?)
      = some { columns := proof.bits.columns, rounds := [] } := by
    rw [hdrop, List.filterMap_append, filterMap_absorbed?_sampled, List.append_nil, hmsgs]
    have := bitsOf?_messages { columns := proof.bits.columns, rounds := [] }
    simpa using this
  have hmixC : (mixPrefix BitSumcheck.sampleAttempts { columns := proof.bits.columns, rounds := [] }
      j).result (canon s.history) pallas.transcript = .ok (d.earlier, mid) :=
    (bitReplays_mixPrefix BitSumcheck.sampleAttempts proof.bits j).replays O _ _ _ (by
      show OrdinaryContext pallas.transcript.context
      rw [hctxP]
      exact ⟨by decide, by decide⟩) hmix s.history (by
        show mid.history <+: s.history
        rw [hs]
        exact List.prefix_append _ _)
  have hcond : s.context = mid.context ∧ mid.history <+: s.history
      ∧ allSampled (s.history.drop mid.history.length) = true := by
    refine ⟨by rw [hs], by rw [hs]; exact List.prefix_append _ _, ?_⟩
    rw [hs]
    show allSampled ((mid.history ++ failed.map Transcript.Entry.sampled).drop mid.history.length)
      = true
    rw [List.drop_left' rfl]
    exact allSampled_map failed
  obtain ⟨x, hx⟩ : ∃ x, mixAt? key j s = some x := by
    unfold mixAt?
    rw [← Option.isSome_iff_exists, List.findSome?_isSome_iff]
    refine ⟨p, List.mem_range.mpr (Nat.lt_succ_of_le ?_), ?_⟩
    · rw [hp]
      exact hprefix.length_le
    · rw [List.findSome?_isSome_iff]
      refine ⟨_, hmem, ?_⟩
      dsimp only
      rw [hbitsOf]
      dsimp only
      rw [hmixC]
      dsimp only
      split
      · rfl
      · rename_i hn
        exact absurd hcond hn
  rw [hx, MixAt.unique (mixAt?_sound hx) h]

/-- **The replay decides the datum of a mix.** -/
theorem mixAt?_eq_some_iff {key : Key} {j : ℕ} {s : Transcript} {d : MixData} :
    mixAt? key j s = some d ↔ MixAt key j s d :=
  ⟨mixAt?_sound, mixAt?_complete⟩


/-! ## The rounds -/

/-- The part before the challenge of round `i` reads only the columns and the rounds up to it. -/
theorem roundPrefix_take (attempts : ℕ) (bits : BitSumcheckProof) (i : ℕ) :
    roundPrefix attempts { columns := bits.columns, rounds := bits.rounds.take (i + 1) } i
      = roundPrefix attempts bits i := by
  unfold roundPrefix
  have h1 : (bits.rounds.take (i + 1)).take i = bits.rounds.take i := by
    rw [List.take_take, Nat.min_eq_left (Nat.le_succ i)]
  have h2 : (bits.rounds.take (i + 1))[i]? = bits.rounds[i]? := by
    rw [List.getElem?_take]
    simp
  simp only [h1, h2]

/-- **The datum of round `i` at the state `s`, by the replay.** -/
def roundAt? (key : Key) (i : ℕ) (s : Transcript) : Option RoundData :=
  (List.range (s.history.length + 1)).findSome? fun p =>
    (pallasOutputs key s.history p).findSome? fun run =>
      match bitsOf? ((s.history.drop p).filterMap absorbed?) with
      | none => none
      | some bits =>
        match (roundPrefix BitSumcheck.sampleAttempts bits i).result (canon s.history)
            run.pallas.transcript with
        | .ok ((mixes, earlier), work) =>
          if bits.rounds.length = i + 1 ∧ s.context = work.context ∧ work.history <+: s.history
              ∧ allSampled (s.history.drop work.history.length) = true then
            some { words := run.pallas.batch.words, columns := bits.columns,
                   rounds := bits.rounds, mixes := mixes, earlier := earlier }
          else none
        | .error _ => none

/-- **What the replay finds is the datum of the round.** -/
theorem roundAt?_sound {key : Key} {i : ℕ} {s : Transcript} {d : RoundData}
    (h : roundAt? key i s = some d) : RoundAt key i s d := by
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
        · rename_i bits hbits
          split at hrun
          · rename_i mixes earlier work hround
            split at hrun
            · rename_i hcond
              obtain ⟨hlen, hctx, ⟨rest, hrest⟩, hall⟩ := hcond
              rw [Option.some.injEq] at hrun
              subst hrun
              have hdrop : s.history.drop work.history.length = rest := by
                rw [← hrest, List.drop_left' rfl]
              rw [hdrop] at hall
              refine ⟨canon s.history, d0.publicInputs, proofWithBits (proofWithPallas d0.proof
                (streamAfter (s.history.take p) ((key.relation.batch d0.publicInputs
                  start).runTables (canon s.history)).2)) bits, start, pallas', work,
                sampledBytes rest, hstart, hpallas, ?_, hround, ?_, rfl, rfl, ?_⟩
              · show i < bits.rounds.length
                omega
              · rw [← eq_of_allSampled hall]
                cases s
                simp only at hctx hrest ⊢
                rw [hctx, hrest]
              · show bits.rounds = bits.rounds.take (i + 1)
                rw [List.take_of_length_le (by omega)]
            · exact absurd hrun (by simp)
          · exact absurd hrun (by simp)
      · exact absurd hd0 (by simp)
    · exact absurd hd0 (by simp)

/-- **The datum of a round is what the replay finds.** -/
theorem roundAt?_complete {key : Key} {i : ℕ} {s : Transcript} {d : RoundData}
    (h : RoundAt key i s d) : roundAt? key i s = some d := by
  have h' := h
  obtain ⟨O, pubs, proof, start, pallas, work, failed, hstart, hpallas, hi, hround, hs, hwords,
    hcolumns, hrounds⟩ := h'
  obtain ⟨entries, hentries, hmsgs⟩ := absorbsMsgs_roundPrefix _ proof.bits hi O _ _ _ hround
  have hsh : s.history = pallas.transcript.history ++ entries
      ++ failed.map Transcript.Entry.sampled := by
    rw [hs]
    show work.history ++ _ = _
    rw [hentries]
  have hprefix : pallas.transcript.history <+: s.history := by
    rw [hsh, List.append_assoc]
    exact List.prefix_append _ _
  obtain ⟨proof', hmem, hctxP⟩ := exists_mem_pallasOutputs hstart hpallas hprefix
  set p := pallas.transcript.history.length with hp
  have hdrop : s.history.drop p = entries ++ failed.map Transcript.Entry.sampled := by
    rw [hsh, List.append_assoc, List.drop_left' hp.symm]
  have hbitsOf : bitsOf? ((s.history.drop p).filterMap absorbed?)
      = some { columns := proof.bits.columns, rounds := proof.bits.rounds.take (i + 1) } := by
    rw [hdrop, List.filterMap_append, filterMap_absorbed?_sampled, List.append_nil, hmsgs]
    exact bitsOf?_roundMessages proof.bits (i + 1)
  have hroundC : (roundPrefix BitSumcheck.sampleAttempts
      { columns := proof.bits.columns, rounds := proof.bits.rounds.take (i + 1) } i).result
      (canon s.history) pallas.transcript = .ok ((d.mixes, d.earlier), work) := by
    rw [roundPrefix_take _ _ i]
    exact (bitReplays_roundPrefix BitSumcheck.sampleAttempts proof.bits i).replays O _ _ _ (by
      show OrdinaryContext pallas.transcript.context
      rw [hctxP]
      exact ⟨by decide, by decide⟩) hround s.history (by
        show work.history <+: s.history
        rw [hs]
        exact List.prefix_append _ _)
  have hcond : (proof.bits.rounds.take (i + 1)).length = i + 1 ∧ s.context = work.context
      ∧ work.history <+: s.history
      ∧ allSampled (s.history.drop work.history.length) = true := by
    refine ⟨by rw [List.length_take]; omega, by rw [hs], by rw [hs]; exact List.prefix_append _ _,
      ?_⟩
    rw [hs]
    show allSampled ((work.history ++ failed.map Transcript.Entry.sampled).drop
      work.history.length) = true
    rw [List.drop_left' rfl]
    exact allSampled_map failed
  obtain ⟨x, hx⟩ : ∃ x, roundAt? key i s = some x := by
    unfold roundAt?
    rw [← Option.isSome_iff_exists, List.findSome?_isSome_iff]
    refine ⟨p, List.mem_range.mpr (Nat.lt_succ_of_le ?_), ?_⟩
    · rw [hp]
      exact hprefix.length_le
    · rw [List.findSome?_isSome_iff]
      refine ⟨_, hmem, ?_⟩
      dsimp only
      rw [hbitsOf]
      dsimp only
      rw [hroundC]
      dsimp only
      split
      · rfl
      · rename_i hn
        exact absurd hcond hn
  rw [hx, RoundAt.unique (roundAt?_sound hx) h]

/-- **The replay decides the datum of a round.** -/
theorem roundAt?_eq_some_iff {key : Key} {i : ℕ} {s : Transcript} {d : RoundData} :
    roundAt? key i s = some d ↔ RoundAt key i s d :=
  ⟨roundAt?_sound, roundAt?_complete⟩

end PQZcash.Hinoki.Composition
