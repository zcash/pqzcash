module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.Commitment
public import PQZcash.Hinoki.Soundness.Composition.Verifier.PallasRecorded
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Point
public import PQZcash.Hinoki.Soundness.Pallas.Equations
public import PQZcash.Hinoki.Soundness.Pallas.Reduce
import all Init.Data.String.Defs

@[expose] public section

/-!
# What the circuit transcript records of the third stage

The third stage for a key (`Key.pallasReduction`) samples the point that batches the equations,
and then runs the masked exchange, from the circuit transcript after the verifier's start. This
file shows that the transcript at the end of the stage fixes what the stage leaves.

* `publicInputs_eq_of_prefixes`: two histories that begin with the header of the circuit
  transcript, and that are prefixes of one list, are of the same public inputs. The public
  inputs are read as the messages of 8 and of 32 bytes after the first three
  (`cells_of_header`).
* `start_eq_of_prefixes`: two accepted starts of the verifier whose histories are prefixes of
  one list left the same transcript.
* `batch_eq_of_blocks`: the batch of the equations is a function of the answers to the samples
  of its point.
* `pallasReduction_recorded`: take two accepted third stages of one key, each from an accepted
  start, against any oracles. If the histories that they leave are prefixes of one list, they
  have the same public inputs and left the same claim, the same batch and the same transcript.

* `valid_of_pallasReduction`: an accepted third stage leaves a valid transcript.

So a state that a later challenge of the circuit transcript is sampled from fixes the weights
that the third stage left, which the sets of the fourth stage take, and it is a valid state if
what follows keeps it valid.

## What is proved, and what is not

Proved: the statements above, for the verifier's own definitions. Not here: the same of the
states inside the stage, at each of its challenges, which the ties of the third stage's own
classes need.
-/

namespace PQZcash.Hinoki.Composition

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec CompElliptic.Fields.Pasta
open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

/-! ## The header -/

/-- **The public inputs and the root, read from a history of the circuit transcript**: after
the first three messages, the messages of 8 and of 32 bytes are those of the public inputs and
then the root, whatever follows the header. -/
theorem cells_of_header (key : Verifier.KeyHeader) (publicInputs : List (List Fp))
    (proof : Proof) (rest : List Transcript.Entry) :
    (((Verifier.header key publicInputs proof).map Transcript.Entry.absorbed
        ++ rest).drop 3).takeWhile isCell
      = (inputsMessages publicInputs).map .absorbed ++ [.absorbed proof.root.toList] := by
  have hdrop : ((Verifier.header key publicInputs proof).map Transcript.Entry.absorbed
        ++ rest).drop 3
      = ((inputsMessages publicInputs).map Transcript.Entry.absorbed
          ++ [.absorbed proof.root.toList])
        ++ (.absorbed key.frame.toList :: .absorbed "masked binary reduction v1".toUTF8.toList
          :: .absorbed proof.mixerSeed.toList :: .absorbed proof.bindingValues.toList
          :: .absorbed "Halo2 BitZ masked Akita bridge v1".toUTF8.toList :: rest) := by
    simp [Verifier.header, inputsMessages]
  have hcells : ∀ e ∈ (inputsMessages publicInputs).map Transcript.Entry.absorbed
      ++ [.absorbed proof.root.toList], isCell e = true := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨message, hmessage, rfl⟩ := List.mem_map.mp he
      obtain ⟨column, -, hmessage⟩ := List.mem_flatMap.mp hmessage
      rcases List.mem_cons.mp hmessage with rfl | hcell
      · simp [isCell, length_encodeU64]
      · obtain ⟨x, -, rfl⟩ := List.mem_map.mp hcell
        simp [isCell, Verifier.length_cellBytes]
    · rw [List.mem_singleton.mp he]
      simp [isCell]
  have hframe : isCell (.absorbed key.frame.toList) = false := by simp [isCell]
  rw [hdrop, List.takeWhile_append_of_pos hcells, List.takeWhile_cons_of_neg (by simp [hframe]),
    List.append_nil]

/-- **Two histories of the circuit transcript that are prefixes of one list are of the same
public inputs.** -/
theorem publicInputs_eq_of_prefixes {key : Verifier.KeyHeader}
    {publicInputs publicInputs' : List (List Fp)} {proof proof' : Proof}
    {rest rest' whole : List Transcript.Entry}
    (h : (Verifier.header key publicInputs proof).map Transcript.Entry.absorbed ++ rest
      <+: whole)
    (h' : (Verifier.header key publicInputs' proof').map Transcript.Entry.absorbed ++ rest'
      <+: whole) : publicInputs = publicInputs' := by
  obtain ⟨more, hwhole⟩ := h
  obtain ⟨more', hwhole'⟩ := h'
  have hcells := cells_of_header key publicInputs proof (rest ++ more)
  have hcells' := cells_of_header key publicInputs' proof' (rest' ++ more')
  rw [← List.append_assoc, hwhole] at hcells
  rw [← List.append_assoc, hwhole', hcells] at hcells'
  have hcolumns := (List.append_inj' hcells' rfl).1
  exact Verifier.columns_injective
    (List.map_injective_iff.mpr (fun a b hab => by injection hab) hcolumns)

/-- The header has as many messages for any two proofs. -/
theorem length_header (key : Verifier.KeyHeader) (publicInputs : List (List Fp))
    (proof proof' : Proof) :
    (Verifier.header key publicInputs proof).length
      = (Verifier.header key publicInputs proof').length := by
  simp [Verifier.header]

/-- **Two accepted starts whose histories are prefixes of one list left the same
transcript**, and are of the same public inputs. -/
theorem start_eq_of_prefixes {O O' : blake3.Tables} {key : Verifier.KeyHeader}
    {publicInputs publicInputs' : List (List Fp)} {proof proof' : Proof}
    {start start' : Transcript}
    (h : (Verifier.start key publicInputs proof).runTables O = some start)
    (h' : (Verifier.start key publicInputs' proof').runTables O' = some start')
    {whole : List Transcript.Entry} (hprefix : start.history <+: whole)
    (hprefix' : start'.history <+: whole) : publicInputs = publicInputs' ∧ start = start' := by
  obtain ⟨seed, hcontext, hhistory, -⟩ := Verifier.history_of_start h
  obtain ⟨seed', hcontext', hhistory', -⟩ := Verifier.history_of_start h'
  have hinputs : publicInputs = publicInputs' :=
    publicInputs_eq_of_prefixes (hhistory ▸ hprefix) (hhistory' ▸ hprefix')
  subst hinputs
  refine ⟨rfl, ?_⟩
  have hsame : start.history = start'.history := by
    refine (Comparable.of_prefixes hprefix hprefix').eq_of_length_eq ?_
    rw [hhistory, hhistory', List.length_append, List.length_append, List.length_map,
      List.length_map, length_header key publicInputs proof proof']
    rfl
  obtain ⟨context, history⟩ := start
  obtain ⟨context', history'⟩ := start'
  dsimp only at hcontext hcontext' hsame
  rw [hcontext, hcontext', hsame]

/-! ## The batch of the equations -/

/-- A loop whose turns give the same against two families of oracles gives the same. -/
theorem runTables_forIn_congr {α β : Type} {O O' : blake3.Tables}
    {f : α → β → Blake3Comp (ForInStep β)}
    (h : ∀ a b, (f a b).runTables O = (f a b).runTables O') (l : List α) (init : β) :
    (forIn l init f).runTables O = (forIn l init f).runTables O' := by
  induction l generalizing init with
  | nil => rfl
  | cons a l ih =>
    rw [List.forIn_cons, runTables_bind, runTables_bind, h a init]
    cases (f a init).runTables O' with
    | done b => rfl
    | yield b => exact ih b

/-- **The batch of the equations is a function of the answers to its samples**: against two
families of oracles that answer the samples of the point alike, `Relation.batch` gives the
same batch and leaves the same transcript. -/
theorem batch_eq_of_blocks {O O' : blake3.Tables} (r : Relation)
    (publicInputs : List (List Fp)) (t : Transcript)
    (h : challengeBlocks O t (arity r.equations.size)
      = challengeBlocks O' t (arity r.equations.size)) :
    (r.batch publicInputs t).runTables O = (r.batch publicInputs t).runTables O' := by
  obtain ⟨hstate, hpoint, -⟩ :=
    sampleLoop O (le_refl 64) (List.range' 0 (arity r.equations.size)) t #[]
  obtain ⟨hstate', hpoint', -⟩ :=
    sampleLoop O' (le_refl 64) (List.range' 0 (arity r.equations.size)) t #[]
  rw [List.length_range'] at hstate hpoint hstate' hpoint'
  rw [← h] at hstate' hpoint'
  unfold Relation.batch
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one, runTables_bind, runTables_pure, ← Array.forIn_toList,
    Pallas.runTables_forIn_yield, Array.toList_zip]
  have hloop : (forIn (List.range' 0 (arity r.equations.size)) (t, (#[] : Array Fp))
        fun (_ : ℕ) (s : Transcript × Array Fp) =>
          (s.1.sample 64 (le_refl 64) >>= fun x =>
            Pure.pure (ForInStep.yield (x.2, s.2.push (Pallas.challengeOf x.1)))
              : Blake3Comp (ForInStep (Transcript × Array Fp)))).runTables O
      = (forIn (List.range' 0 (arity r.equations.size)) (t, (#[] : Array Fp))
        fun (_ : ℕ) (s : Transcript × Array Fp) =>
          (s.1.sample 64 (le_refl 64) >>= fun x =>
            Pure.pure (ForInStep.yield (x.2, s.2.push (Pallas.challengeOf x.1)))
              : Blake3Comp (ForInStep (Transcript × Array Fp)))).runTables O' :=
    Prod.ext (hstate.trans hstate'.symm) (Array.toList_inj.mp (hpoint.trans hpoint'.symm))
  rw [hloop, runTables_forIn_congr (O := O) (O' := O')]
  intro a b
  rw [runTables_bind, runTables_bind, Pallas.runTables_forIn_yield,
    Pallas.runTables_forIn_yield, runTables_pure, runTables_pure]

/-- Two lists of answers that leave histories which are prefixes of one list, and that are as
many, are the same. -/
theorem blocks_eq_of_prefixes {t : Transcript} {blocks blocks' : List Block}
    (hlength : blocks.length = blocks'.length) {whole : List Transcript.Entry}
    (h : (afterChallenges t blocks).history <+: whole)
    (h' : (afterChallenges t blocks').history <+: whole) : blocks = blocks' := by
  rw [history_afterChallenges] at h h'
  have hentries := (Comparable.of_prefixes h h').append_eq
    (by rw [List.length_map, List.length_map, hlength])
  refine List.map_injective_iff.mpr (fun b b' hbb => ?_) hentries
  have hbytes : (firstBytes 64 (le_refl 64) b).toList
      = (firstBytes 64 (le_refl 64) b').toList := by
    injection hbb
  have hvectors := Vector.toList_inj.mp hbytes
  rwa [firstBytes_all, firstBytes_all] at hvectors

/-! ## The stage -/

/-- **The transcript records the third stage.** Take two accepted masked Pallas reductions of
one key, each from an accepted start of the verifier, against any oracles and on any proofs.
If the histories of the transcripts that they leave are prefixes of one list, then they are of
the same public inputs, from the same start, and they left the same claim, the same batch and
the same transcript. -/
theorem pallasReduction_recorded {key : Key} {O O' : blake3.Tables}
    {publicInputs publicInputs' : List (List Fp)} {proof proof' : Proof}
    {start start' : Transcript} {output output' : Pallas.Output}
    (hstart : (Verifier.start key.header publicInputs proof).runTables O = some start)
    (hstart' : (Verifier.start key.header publicInputs' proof').runTables O' = some start')
    (h : (key.pallasReduction publicInputs proof start).runTables O = .ok output)
    (h' : (key.pallasReduction publicInputs' proof' start').runTables O' = .ok output')
    {whole : List Transcript.Entry} (hprefix : output.transcript.history <+: whole)
    (hprefix' : output'.transcript.history <+: whole) :
    publicInputs = publicInputs' ∧ start = start' ∧ output.claim = output'.claim
      ∧ output.batch = output'.batch ∧ output.transcript = output'.transcript := by
  obtain ⟨last, hreduce, -, htranscript⟩ := Pallas.reduce_of_pallasReduction h
  obtain ⟨last', hreduce', -, htranscript'⟩ := Pallas.reduce_of_pallasReduction h'
  have hlast : last.transcript.history <+: whole := by
    rw [← htranscript]
    exact hprefix
  have hlast' : last'.transcript.history <+: whole := by
    rw [← htranscript']
    exact hprefix'
  -- The histories in order: the start, the samples of the batch's point, the exchange.
  have hgrows := (recorded_pallasReduce _ _).grows O _ _ last hreduce
  have hgrows' := (recorded_pallasReduce _ _).grows O' _ _ last' hreduce'
  rw [transcript_batch] at hgrows hgrows'
  have hbatch : (afterChallenges start
      (challengeBlocks O start (arity key.relation.equations.size))).history <+: whole :=
    ((List.prefix_append _ _).trans hgrows.2).trans hlast
  have hbatch' : (afterChallenges start'
      (challengeBlocks O' start' (arity key.relation.equations.size))).history <+: whole :=
    ((List.prefix_append _ _).trans hgrows'.2).trans hlast'
  have hfirst : start.history <+: whole := by
    refine List.IsPrefix.trans ?_ hbatch
    rw [history_afterChallenges]
    exact List.prefix_append _ _
  have hfirst' : start'.history <+: whole := by
    refine List.IsPrefix.trans ?_ hbatch'
    rw [history_afterChallenges]
    exact List.prefix_append _ _
  obtain ⟨rfl, rfl⟩ := start_eq_of_prefixes hstart hstart' hfirst hfirst'
  have hblocks := blocks_eq_of_prefixes
    ((length_challengeBlocks O start _).trans (length_challengeBlocks O' start _).symm)
    hbatch hbatch'
  have hsame := batch_eq_of_blocks key.relation publicInputs start hblocks
  rw [← hsame] at hreduce'
  -- The exchange, from states that agree.
  have hagree : pallasFrame.Agree
      (Pallas.startOf key proof ((key.relation.batch publicInputs start).runTables O).2)
      (Pallas.startOf key proof' ((key.relation.batch publicInputs start).runTables O).2) :=
    ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hresult, hends⟩ := (recorded_pallasReduce _ _).same.of_prefixes hagree hreduce
    hreduce' (whole := whole) hlast hlast'
  rw [Prod.mk.injEq] at hresult
  exact ⟨rfl, rfl, hresult.1, hresult.2, by rw [htranscript, htranscript', hends.1]⟩

/-- **The third stage only extends the history**: the transcript that an accepted masked
Pallas reduction leaves has the context of the one that it took, and a history that starts
with that one's. -/
theorem grows_of_pallasReduction {key : Key} {O : blake3.Tables}
    {publicInputs : List (List Fp)} {proof : Proof} {start : Transcript}
    {output : Pallas.Output}
    (h : (key.pallasReduction publicInputs proof start).runTables O = .ok output) :
    output.transcript.context = start.context
      ∧ start.history <+: output.transcript.history := by
  obtain ⟨last, hreduce, -, htranscript⟩ := Pallas.reduce_of_pallasReduction h
  obtain ⟨hcontext, hprefix⟩ := (recorded_pallasReduce _ _).grows O _ _ last hreduce
  rw [htranscript]
  constructor
  · refine hcontext.trans ?_
    change (Transcript.absorb _ _).context = _
    rw [transcript_batch]
    exact context_afterChallenges _ _
  · refine List.IsPrefix.trans ?_ hprefix
    change _ <+: (Transcript.absorb _ _).history
    rw [transcript_batch, Transcript.history_absorb, history_afterChallenges, List.append_assoc]
    exact List.prefix_append _ _

/-- **An accepted third stage leaves a valid transcript**, for a key whose domain is shorter
than `2 ^ 64` bytes: the start is valid, the samples of the batch's point are 64 bytes, and the
exchange keeps the transcript valid. -/
theorem valid_of_pallasReduction {key : Key} {O : blake3.Tables}
    {publicInputs : List (List Fp)} {proof : Proof} {start : Transcript}
    {output : Pallas.Output} (hdomain : key.header.domain.length < 2 ^ 64)
    (hstart : (Verifier.start key.header publicInputs proof).runTables O = some start)
    (h : (key.pallasReduction publicInputs proof start).runTables O = .ok output) :
    output.transcript.Valid := by
  obtain ⟨last, hreduce, -, htranscript⟩ := Pallas.reduce_of_pallasReduction h
  rw [htranscript]
  refine valid_pallasReduce _ _ O _ _ last hreduce ?_
  change (Transcript.absorb _ _).Valid
  rw [transcript_batch]
  exact (valid_afterChallenges (Verifier.valid_of_start hdomain hstart) _).absorb
    (by decide +kernel)

end PQZcash.Hinoki.Composition
