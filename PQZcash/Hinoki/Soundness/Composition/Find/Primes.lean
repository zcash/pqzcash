module

public import PQZcash.Hinoki.Soundness.Composition.Find.Blocks
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Bitz.Primes

@[expose] public section

/-!
# The finder of the three primes

`BitzTie.PrimesHit accept attempts log` says that there are a state that the primes can start
from, functions that give the answers of the log, and a first entry of the log that is a query
after the state, such that the test of the three primes passes. This file makes it a search.

* Whether a query is after a state (`BitzTie.Later`) is decided: the query is read back, and
  the steps after the state have payloads of 8 bytes (`later_iff`). Whether a state can start
  the primes (`BitzTie.StartsPrimes`) is decided by its last step.
* The state is one of those that the states which the log samples from went through
  (`prefixStates`), and the functions are the answers of the log.
* `primesFinder accept attempts` is the finder of `PrimesHit accept attempts`, the event of the
  class `BitzTie.primesWay`.
-/

namespace PQZcash.Hinoki.Composition

open PQZcash.Oracle PQZcash.Oracle.OracleSpec PQZcash.Oracle.MultiOracleComp
open BitzTie

/-- **A query is after a state exactly when it is read as one**: it samples 8 bytes from the
state after steps whose payloads have 8 bytes. -/
theorem later_iff {t : Transcript} {x : blake3.Query} :
    Later t x ↔ ∃ p, stepsOf? t x = some p ∧ (p.snd = 8 ∧ ∀ e ∈ p.fst, e.payload.length = 8) := by
  constructor
  · rintro ⟨more, hmore, rfl⟩
    refine ⟨(more, 8), stepsOf?_eq_some_iff.mpr ⟨fun e he => ?_, by norm_num, rfl⟩, rfl, hmore⟩
    rw [hmore e he]
    norm_num
  · rintro ⟨⟨more, len⟩, hsome, hlen, hmore⟩
    have hlen8 : len = 8 := hlen
    subst hlen8
    exact ⟨more, hmore, (stepsOf?_eq_some_iff.mp hsome).right.right⟩

/-- Whether a query is after a state is decided by reading the query back. -/
instance Later.decidable (t : Transcript) (x : blake3.Query) : Decidable (Later t x) :=
  decidable_of_iff _ later_iff.symm

/-- Whether a state can start the primes is decided by its last step. -/
instance StartsPrimes.decidable (t : Transcript) : Decidable (StartsPrimes t) :=
  match h : t.history.getLast? with
  | some e =>
    decidable_of_iff (e.payload.length ≠ 8)
      ⟨fun hne _ he' => Option.some.inj (h.symm.trans he') ▸ hne, fun hstart => hstart e h⟩
  | none => isTrue fun e he => absurd (h.symm.trans he) (Option.some_ne_none e).symm

/-- The condition of `PrimesHit` on a state, functions and an entry of the log: what the
definition says after the entry and the functions are named. -/
def PrimesHitAt (accept : blake3.Log → Transcript → ℕ → Bool) (attempts : ℕ)
    (log : blake3.Log) (t : Transcript) (O : blake3.Tables)
    (split : Split (Σ x : blake3.Query, blake3.range x.fst)) : Prop :=
  t.Valid ∧ StartsPrimes t ∧ Later t split.entry.fst
    ∧ (∀ e' ∈ split.before, ¬Later t e'.fst)
    ∧ (∀ x ∈ (primesTest (accept split.before t) attempts 3 [] t).queries O, x ∈ log.keys)
    ∧ (primesTest (accept split.before t) attempts 3 [] t).runTables O = true

/-- The condition of `PrimesHit` is decided, part by part. -/
instance PrimesHitAt.decidable (accept : blake3.Log → Transcript → ℕ → Bool) (attempts : ℕ)
    (log : blake3.Log) (t : Transcript) (O : blake3.Tables)
    (split : Split (Σ x : blake3.Query, blake3.range x.fst)) :
    Decidable (PrimesHitAt accept attempts log t O split) := by
  unfold PrimesHitAt
  exact inferInstance

/-- **The finder of the three primes**: the search of `PrimesHit accept attempts` through the
states that the log's samples went through and the entries of the log, with the answers of the
log as the functions. The witness names the state and the entry. -/
def primesFinder (accept : blake3.Log → Transcript → ℕ → Bool) (attempts : ℕ) :
    Finder (PrimesHit accept attempts) :=
  Finder.ofSplits (PrimesHitAt accept attempts) prefixStates
    (fun log => by
      constructor
      · rintro ⟨t, O, after, e, before, ht, hstart, hsplit, hlater, hfirst, hO, hq, hrun⟩
        exact ⟨t, O, after, e, before, hsplit, hO, ht, hstart, hlater, hfirst, hq, hrun⟩
      · rintro ⟨t, O, after, e, before, hsplit, hO, ht, hstart, hlater, hfirst, hq, hrun⟩
        exact ⟨t, O, after, e, before, ht, hstart, hsplit, hlater, hfirst, hO, hq, hrun⟩)
    (fun log t O split hsplit _ h => by
      obtain ⟨ht, -, ⟨more, hmore, hx⟩, -⟩ := h
      have hmem : split.entry.fst ∈ log.keys :=
        List.mem_keys_of_mem (hsplit ▸ List.mem_append_right _ List.mem_cons_self)
      rw [hx] at hmem
      refine mem_prefixStates (fun e he => ?_) (by norm_num) hmem
      rcases List.mem_append.mp he with he | he
      · exact ht e he
      · rw [hmore e he]
        norm_num)
    (fun log t O split _ hO h => by
      obtain ⟨ht, hstart, hlater, hfirst, hq, hrun⟩ := h
      obtain ⟨hsameRun, hsame⟩ :=
        run_answersOf (primesTest (accept split.before t) attempts 3 [] t) hO hq
      exact ⟨ht, hstart, hlater, hfirst, by rw [hsame]; exact hq, by rw [hsameRun]; exact hrun⟩)

end PQZcash.Hinoki.Composition
