module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.Point
public import PQZcash.Hinoki.Soundness.Composition.Replay

@[expose] public section

/-!
# The start and the batch of the equations replay from their history

The two computations before the masked Pallas exchange: the start of the verifier (the header
absorbed, and the first proof of work), and the batch of the equations (samples of 64 bytes, and
then a computation with no oracle). Against the oracles of a history that their transcript at
the end is a start of, each gives what it gave against any oracles.
-/

namespace PQZcash.Hinoki.Composition

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open CompElliptic.Fields.Pasta

/-- A block of 64 bytes, padded, is itself. -/
theorem padBlock_toList (b : Block) : padBlock b.toList = b := by
  apply Vector.ext
  intro i hi
  simp [padBlock, List.getD_eq_getElem?_getD]


/-- **A computation depends only on the answers to its queries**: against two oracles that
agree on the queries that it asks against the first, it gives the same. -/
theorem runTables_congr {α : Type} (c : Blake3Comp α) (O O' : blake3.Tables)
    (h : ∀ q ∈ c.queries O, O' q.1 q.2 = O q.1 q.2) : c.runTables O' = c.runTables O := by
  induction c with
  | pure a => rfl
  | query i x k ih =>
    have hx : O' i x = O i x := h ⟨i, x⟩ List.mem_cons_self
    show (k (O' i x)).runTables O' = (k (O i x)).runTables O
    rw [hx]
    exact ih (O i x) fun q hq => h q (List.mem_cons_of_mem _ hq)

/-- A computation that asks no query, against any oracles. -/
def NoQuery {α : Type} (c : Blake3Comp α) : Prop := ∀ O : blake3.Tables, c.queries O = []

/-- A value asks no query. -/
theorem NoQuery.pure {α : Type} (a : α) : NoQuery (Pure.pure a : Blake3Comp α) := fun _ => rfl

/-- Two computations in sequence that ask no query ask none. -/
theorem NoQuery.bind {α β : Type} {c : Blake3Comp α} {f : α → Blake3Comp β} (hc : NoQuery c)
    (hf : ∀ a, NoQuery (f a)) : NoQuery (c >>= f) := fun O => by
  rw [queries_bind, hc O, hf _ O]
  rfl

/-- A loop whose turns ask no query asks none. -/
theorem NoQuery.forIn {β γ : Type} (l : List γ) {f : γ → β → Blake3Comp (ForInStep β)}
    (hf : ∀ c b, NoQuery (f c b)) (init : β) : NoQuery (ForIn.forIn l init f) := by
  induction l generalizing init with
  | nil => exact NoQuery.pure _
  | cons c l ih =>
    rw [List.forIn_cons]
    refine NoQuery.bind (hf c init) fun r => ?_
    cases r with
    | done b => exact NoQuery.pure b
    | yield b => exact ih b

/-- A computation followed by one that asks no query asks the queries of the first. -/
theorem queries_bind_of_noQuery {α β : Type} (O : blake3.Tables) (c : Blake3Comp α)
    {f : α → Blake3Comp β} (hf : ∀ a, NoQuery (f a)) : (c >>= f).queries O = c.queries O := by
  rw [queries_bind, hf _ O, List.append_nil]

/-- A loop over an array whose turns ask no query asks none. -/
theorem NoQuery.forIn_array {β γ : Type} (l : Array γ) {f : γ → β → Blake3Comp (ForInStep β)}
    (hf : ∀ c b, NoQuery (f c b)) (init : β) : NoQuery (ForIn.forIn l init f) := by
  rw [← Array.forIn_toList]
  exact NoQuery.forIn l.toList hf init

/-- **The oracles of a history agree with the run's on the queries of its samples of 64
bytes in turn**, if the state after them is a start of the history. -/
theorem canon_challengeQueries (O : blake3.Tables) :
    ∀ (count : ℕ) (t : Transcript), OrdinaryContext t.context →
      ∀ hist : List Transcript.Entry,
        (afterChallenges t (challengeBlocks O t count)).history <+: hist →
        ∀ q ∈ challengeQueries O t count, canon hist q.1 q.2 = O q.1 q.2
  | 0, _, _, _, _, q, hq => absurd hq (by simp [challengeQueries])
  | count + 1, t, hctx, hist, hprefix, q, hq => by
    obtain ⟨b, hb⟩ : ∃ b : Block, O .transcript (t.sampleQuery 64) = b := ⟨_, rfl⟩
    have hunfold : challengeBlocks O t (count + 1)
        = O .transcript (t.sampleQuery 64)
          :: challengeBlocks O (afterChallenge t (O .transcript (t.sampleQuery 64))) count := rfl
    have hqueries : challengeQueries O t (count + 1) = ⟨.transcript, t.sampleQuery 64⟩
        :: challengeQueries O (afterChallenge t (O .transcript (t.sampleQuery 64))) count := rfl
    rw [hunfold, hb] at hprefix
    rw [hqueries, hb, List.mem_cons] at hq
    rcases hq with rfl | hq
    · show canonAnswer hist (t.sampleQuery 64) = O .transcript (t.sampleQuery 64)
      rw [hb, canonAnswer_sampleQuery hctx (out := b.toList) (by simp) ?_, padBlock_toList]
      have h2 := history_afterChallenges t (b :: challengeBlocks O (afterChallenge t b) count)
      refine List.IsPrefix.trans ?_ (h2 ▸ hprefix)
      rw [List.map_cons, firstBytes_all]
      exact ⟨List.map (fun block => Transcript.Entry.sampled (firstBytes 64 (le_refl 64)
        block).toList) (challengeBlocks O (afterChallenge t b) count), by simp⟩
    · exact canon_challengeQueries O count (afterChallenge t b) hctx hist hprefix q hq

/-- Take apart a computation with no oracle. -/
macro "no_query" : tactic => `(tactic|
  repeat (first
    | exact NoQuery.pure _
    | (apply NoQuery.forIn; intro _ _)
    | (apply NoQuery.forIn_array; intro _ _)
    | (apply NoQuery.bind; rotate_left; intro _)
    | split
    | (dsimp only)))

/-- **The queries of the batch of the equations** are those of its samples. -/
theorem queries_batch (O : blake3.Tables) (r : Relation) (publicInputs : List (List Fp))
    (t : Transcript) :
    (r.batch publicInputs t).queries O = challengeQueries O t (arity r.equations.size) := by
  obtain ⟨-, -, hqueries⟩ := sampleLoop O (by decide) (List.range' 0 (arity r.equations.size)) t #[]
  rw [List.length_range'] at hqueries
  unfold Relation.batch
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one]
  rw [queries_bind_of_noQuery _ _ fun _ => by no_query]
  exact hqueries

/-- **The batch of the equations replays**: against the oracles of a history that its transcript
at the end is a start of, it gives what it gave against any oracles. -/
theorem runTables_batch_canon (O : blake3.Tables) (r : Relation) (publicInputs : List (List Fp))
    (t : Transcript) (hctx : OrdinaryContext t.context) (hist : List Transcript.Entry)
    (hprefix : ((r.batch publicInputs t).runTables O).2.history <+: hist) :
    (r.batch publicInputs t).runTables (canon hist) = (r.batch publicInputs t).runTables O := by
  refine runTables_congr _ O (canon hist) fun q hq => ?_
  rw [queries_batch] at hq
  rw [transcript_batch] at hprefix
  exact canon_challengeQueries O _ t hctx hist hprefix q hq

/-- **The start of the verifier replays**: its header is absorbed with no oracle, and its proof
of work replays. -/
theorem runTables_start_canon {O : blake3.Tables} {key : Verifier.KeyHeader}
    {publicInputs : List (List Fp)} {proof : Proof} {t : Transcript}
    (h : (Verifier.start key publicInputs proof).runTables O = some t)
    {hist : List Transcript.Entry} (hprefix : t.history <+: hist) :
    (Verifier.start key publicInputs proof).runTables (canon hist) = some t :=
  runTables_checkCircuitWork_canon (by
    show Context.circuitProof ≠ .circuitWork ∧ Context.circuitProof ≠ .openingWork
    decide) h hprefix

end PQZcash.Hinoki.Composition
