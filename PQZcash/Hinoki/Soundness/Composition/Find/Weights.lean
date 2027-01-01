module

public import PQZcash.Hinoki.Soundness.Composition.Find.Search
public import PQZcash.Hinoki.Soundness.Composition.Verifier.RingSwitch.Weights

@[expose] public section

/-!
# The finder of the weights of a seed in their set

`RingSwitchTie.WeightsHit accept count log` says that there are a state, functions that give
the answers of the log, and an entry of the log that samples 32 bytes from the state, with no
query for the weights of its seed before it, such that the weights of the seed are accepted.
This file makes it a search.

* Whether a log has a query for a weight of a seed (`RingSwitchTie.SeedAsked`) is decided by a
  scan of its queries (`seedAsked_iff`).
* The state is one that the log samples from (`sampledStates`), the entry is read with its
  answer (`answerAt?`), and the functions are the answers of the log.
* `weightsFinder accept count` is the finder of `WeightsHit accept count`, the event of the
  class `RingSwitchTie.weightsWay`.
-/

namespace PQZcash.Hinoki.Composition

open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.OracleSpec PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.RingSwitch
open RingSwitchTie

/-- A log has a query for a weight of a seed exactly when the scan of its queries finds one. -/
theorem seedAsked_iff {log : blake3.Log} {seed : Digest} :
    SeedAsked log seed ↔ log.keys.any (isSeedQuery seed) = true :=
  exists_seedQuery_iff

/-- Whether a log has a query for a weight of a seed is decided by a scan of its queries. -/
instance SeedAsked.decidable (log : blake3.Log) (seed : Digest) :
    Decidable (SeedAsked log seed) :=
  decidable_of_iff _ seedAsked_iff.symm

/-- The condition of `WeightsHit` on a state, functions and an entry of the log: the entry is
the sample of 32 bytes from the state, and the definition's conditions hold of its answer. -/
def WeightsHitAt (accept : blake3.Log → Transcript → Array F128 → Bool) (count : ℕ)
    (log : blake3.Log) (u : Transcript) (O : blake3.Tables)
    (split : Split (Σ x : blake3.Query, blake3.range x.fst)) : Prop :=
  u.Valid ∧ ∃ block, answerAt? (u.sampleQuery 32) split.entry = some block
    ∧ (¬SeedAsked split.before (Transcript.half block)
      ∧ (∀ x ∈ (weightsFrom (Transcript.half block) count 0 (Array.mkEmpty count)).queries O,
        x ∈ log.keys)
      ∧ accept split.before u
        ((weightsFrom (Transcript.half block) count 0 (Array.mkEmpty count)).runTables O)
        = true)

/-- The condition of `WeightsHit` is decided, part by part. -/
instance WeightsHitAt.decidable (accept : blake3.Log → Transcript → Array F128 → Bool)
    (count : ℕ) (log : blake3.Log) (u : Transcript) (O : blake3.Tables)
    (split : Split (Σ x : blake3.Query, blake3.range x.fst)) :
    Decidable (WeightsHitAt accept count log u O split) := by
  unfold WeightsHitAt
  exact inferInstance

/-- **The finder of the weights of a seed in their set**: the search of
`WeightsHit accept count` through the states that the log samples from and the entries of the
log, with the answers of the log as the functions. The witness names the state and the
entry. -/
def weightsFinder (accept : blake3.Log → Transcript → Array F128 → Bool) (count : ℕ) :
    Finder (WeightsHit accept count) :=
  Finder.ofSplits (WeightsHitAt accept count) sampledStates
    (fun log => by
      constructor
      · rintro ⟨u, O, after, block, before, hu, hsplit, hO, hseed, hq, hacc⟩
        exact ⟨u, O, after, _, before, hsplit, hO, hu, block, answerAt?_eq_some_iff.mpr rfl,
          hseed, hq, hacc⟩
      · rintro ⟨u, O, after, e, before, hsplit, hO, hu, block, he, hseed, hq, hacc⟩
        obtain rfl := answerAt?_eq_some_iff.mp he
        exact ⟨u, O, after, block, before, hu, hsplit, hO, hseed, hq, hacc⟩)
    (fun log u O split hsplit _ h => by
      obtain ⟨hu, block, he, -⟩ := h
      have hmem : split.entry.fst ∈ log.keys :=
        List.mem_keys_of_mem (hsplit ▸ List.mem_append_right _ List.mem_cons_self)
      rw [answerAt?_eq_some_iff.mp he] at hmem
      exact mem_sampledStates hu (by norm_num) hmem)
    (fun log u O split _ hO h => by
      obtain ⟨hu, block, he, hseed, hq, hacc⟩ := h
      obtain ⟨hsameRun, hsame⟩ := run_answersOf
        (weightsFrom (Transcript.half block) count 0 (Array.mkEmpty count)) hO hq
      exact ⟨hu, block, he, hseed, by rw [hsame]; exact hq, by rw [hsameRun]; exact hacc⟩)

end PQZcash.Hinoki.Composition
