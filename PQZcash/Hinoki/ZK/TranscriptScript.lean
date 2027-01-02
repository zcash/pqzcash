module

public import PQZcash.Hinoki.ZK.Blake2sTranscript

@[expose] public section

/-!
# Transcript programs: the searches of a prover, and scripts

`Blake2sTranscript.lean` has the transcript of the Rust as operations that ask the oracle:
`Transcript.new`, `absorb`, `sample`, and the two tests of a nonce that a verifier runs. This
file adds what a prover runs, and a small language of programs over one transcript.

## The operations of a prover

* `Transcript.digest`: the digest of the state (`digest`, `transcript/mod.rs`), one query.
* `Transcript.firstNonce`: the first of `cap` nonces from a start whose work hash passes a
  test, or none.
* `Transcript.grind`: the search of the reduction, the ring switch and the opening (`grind`,
  `transcript/mod.rs`): the digest of the state, the first nonce whose work hash on the
  digest and the bits has `bits` leading zeros in its first 8 bytes, and the nonce absorbed
  in 8 bytes.
* `Transcript.circuitGrind`: the search of the circuit proof (`grind`,
  `proof/reductions/sumcheck.rs`): a sample of 32 bytes, the first nonce whose work hash on
  the sample has 10 leading zeros in its first 4 bytes, and the nonce absorbed in 8 bytes.

**The cap is an argument, and it is a difference from the Rust.** The searches of the Rust
try the nonces `0, 1, …` with no bound (`(0..=u64::MAX).find`, `(0..).find`). A search here
tries `cap` nonces and returns `none` if none passes. On a run in which the search of the
Rust needs at most `cap` tries the two find the same nonce, by reading; no statement here
is about the Rust. Every statement of this file holds for every cap. A nonce is hashed as
a `UInt64`, as in the model: with a cap above `2 ^ 64` a search would try nonces again.

`runTables_sample_one` and `runTables_sample_two` give a sample of at most 32 bytes and of
33 to 64 bytes from its three and its four answers on a table.

## Scripts

A `Script α` is a program over one transcript state that can do nothing but the operations:
absorb a string, sample bytes, take the digest, search in one of the two formats, and
return a value of `α`. It is a tree: after an operation the rest of the program is a
function of the answer, so a loop whose length depends on the samples is a script. It is
a monad, and a program is written in it with `do`.

`Script.run` runs a script on a transcript state with the operations above, as an oracle
computation; the result is `none` when a search found no nonce below its cap. `Script.runAt`
is the run on a table. `runAt_bind` is the composition: the run of two programs in sequence
is the run of the second from the state and the value of the first.

A script does not mention a layout, a schedule or a chain of the model. It is the object at
which a prover written in the order of the Rust and the games of the model are compared:
`TranscriptScriptChain.lean` says what the chain of a stage of the model is after the blocks
of one step, as the run of one operation.

## What is not claimed

* Nothing about BLAKE2s: every statement is about an oracle table.
* Nothing about the Rust prover. That the operations are those of `transcript/mod.rs` is by
  reading, as for the operations of `Blake2sTranscript.lean`.
* A script has one transcript. A prover with several transcripts runs a script on each; the
  queries of the Merkle trees and of the salts are not operations of a script.
-/

namespace PQZcash.Hinoki.ZK

open CompPoly.Bytes CompPoly.DelimitedCodec
open PQZcash.Oracle
open PQZcash.Oracle.MultiOracleComp (runTables runTables_bind runTables_pure)

/-- Asking the transcript oracle on a table gives the entry of the table. -/
theorem runTables_hashInContext (O : blake2s.Tables) (q : Context × List UInt8) :
    (hashInContext q).runTables O = O .transcript q := rfl

namespace Transcript

/-! ## The operations of a prover -/

/-- The digest of the state (`digest`, `transcript/mod.rs`): one query, and the state does
not change. -/
def digest (t : Transcript) : Blake2sComp Digest := hashInContext t.digestQuery

/-- The digest on a table. -/
theorem runTables_digest (O : blake2s.Tables) (t : Transcript) :
    t.digest.runTables O = O .transcript t.digestQuery := rfl

/-- The first nonce among `start, …, start + cap - 1` whose work hash, the answer to the
query `q` of the nonce, passes the test `ok`; none if no such nonce passes. The nonces are
tried in order and the search stops at the first that passes. -/
def firstNonce (q : ℕ → Context × List UInt8) (ok : Block → Bool) :
    ℕ → ℕ → Blake2sComp (Option ℕ)
  | 0, _ => pure none
  | cap + 1, start => hashInContext (q start) >>= fun a =>
      if ok a then pure (some start) else firstNonce q ok cap (start + 1)

/-- A search with no nonce left finds none. -/
theorem runTables_firstNonce_zero (O : blake2s.Tables) (q : ℕ → Context × List UInt8)
    (ok : Block → Bool) (start : ℕ) : (firstNonce q ok 0 start).runTables O = none := by
  rw [firstNonce]
  rfl

/-- A try that passes ends the search. -/
theorem runTables_firstNonce_pass (O : blake2s.Tables) (q : ℕ → Context × List UInt8)
    (ok : Block → Bool) (cap start : ℕ) (h : ok (O .transcript (q start)) = true) :
    (firstNonce q ok (cap + 1) start).runTables O = some start := by
  rw [firstNonce, runTables_bind, runTables_hashInContext]
  simp only [h, ↓reduceIte, runTables_pure]

/-- A try that fails goes on to the next nonce. -/
theorem runTables_firstNonce_fail (O : blake2s.Tables) (q : ℕ → Context × List UInt8)
    (ok : Block → Bool) (cap start : ℕ) (h : ok (O .transcript (q start)) = false) :
    (firstNonce q ok (cap + 1) start).runTables O =
      (firstNonce q ok cap (start + 1)).runTables O := by
  rw [firstNonce, runTables_bind, runTables_hashInContext]
  simp only [h, Bool.false_eq_true, ↓reduceIte]

/-- **A search finds the first nonce that passes.** If the nonces `start, …, start + j - 1`
fail the test on the table, the nonce `start + j` passes, and the cap allows `j + 1` tries,
the search returns `start + j`. -/
theorem runTables_firstNonce (O : blake2s.Tables) (q : ℕ → Context × List UInt8)
    (ok : Block → Bool) :
    ∀ (j cap start : ℕ), j < cap →
      (∀ i < j, ok (O .transcript (q (start + i))) = false) →
      ok (O .transcript (q (start + j))) = true →
      (firstNonce q ok cap start).runTables O = some (start + j)
  | 0, cap + 1, start, _, _, hok => runTables_firstNonce_pass O q ok cap start hok
  | j + 1, cap + 1, start, hj, hno, hok => by
    have e : ∀ i, start + 1 + i = start + (i + 1) := fun i => by omega
    have ih := runTables_firstNonce O q ok j cap (start + 1) (Nat.lt_of_succ_lt_succ hj)
      (fun i hi => (congrArg (fun m => ok (O .transcript (q m))) (e i)).trans
        (hno (i + 1) (Nat.succ_lt_succ hi)))
      ((congrArg (fun m => ok (O .transcript (q m))) (e j)).trans hok)
    rw [runTables_firstNonce_fail O q ok cap start (hno 0 (Nat.succ_pos j)), ih, e j]

/-- The same for a search from the nonce `0`. -/
theorem runTables_firstNonce_of_first (O : blake2s.Tables) (q : ℕ → Context × List UInt8)
    (ok : Block → Bool) {j cap : ℕ} (hj : j < cap)
    (hno : ∀ i < j, ok (O .transcript (q i)) = false) (hok : ok (O .transcript (q j)) = true) :
    (firstNonce q ok cap 0).runTables O = some j := by
  have h := runTables_firstNonce O q ok j cap 0 hj
    (fun i hi => (congrArg (fun m => ok (O .transcript (q m))) (Nat.zero_add i)).trans (hno i hi))
    ((congrArg (fun m => ok (O .transcript (q m))) (Nat.zero_add j)).trans hok)
  rwa [Nat.zero_add] at h

/-- The 32 bytes of a block. -/
theorem take_toList_block (b : Block) {n : ℕ} (hn : 32 ≤ n) : b.toList.take n = b.toList :=
  List.take_of_length_le (by rw [Vector.length_toList]; exact hn)

/-- **A sample of at most 32 bytes from its three answers.** If `d` is the answer to the
query of the sample, `ρ` the root of the stream on `d`, and `c` block `0` of the stream on
`ρ`, the sample is the first bytes of `c`, and the transcript absorbs them. -/
theorem runTables_sample_one (O : blake2s.Tables) (t : Transcript) {n : ℕ} (hn0 : 0 < n)
    (hn : n ≤ 32) {d ρ c : Block} (hd : d = O .transcript (t.sampleQuery n))
    (hρ : ρ = O .transcript (streamRootQuery d))
    (hc : c = O .transcript (streamBlockQuery ρ 0)) :
    (t.sample n).runTables O =
      (c.toList.take n, { t with history := t.history ++ [.sampled (c.toList.take n)] }) := by
  have h1 : (n + 31) / 32 = 1 := by omega
  have hsq : (squeeze (t.sampleQuery n) n).runTables O = c.toList.take n := by
    rw [runTables_squeeze, h1, ← hd, ← hρ]
    simp only [List.range_one, List.map_cons, List.map_nil, ← hc]
    exact congrArg (List.take n) (List.append_nil c.toList)
  rw [runTables_sample, hsq]

/-- **A sample of 33 to 64 bytes from its four answers**: the digest, the root, and the
blocks `0` and `1` of the stream. -/
theorem runTables_sample_two (O : blake2s.Tables) (t : Transcript) {n : ℕ} (hn0 : 32 < n)
    (hn : n ≤ 64) {d ρ c c' : Block} (hd : d = O .transcript (t.sampleQuery n))
    (hρ : ρ = O .transcript (streamRootQuery d))
    (hc : c = O .transcript (streamBlockQuery ρ 0))
    (hc' : c' = O .transcript (streamBlockQuery ρ 1)) :
    (t.sample n).runTables O =
      ((c.toList ++ c'.toList).take n,
        { t with history := t.history ++ [.sampled ((c.toList ++ c'.toList).take n)] }) := by
  have h1 : (n + 31) / 32 = 2 := by omega
  have hsq : (squeeze (t.sampleQuery n) n).runTables O = (c.toList ++ c'.toList).take n := by
    rw [runTables_squeeze, h1, ← hd, ← hρ]
    simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons,
      List.map_nil, ← hc, ← hc']
    exact congrArg (fun l => List.take n (c.toList ++ l)) (List.append_nil c'.toList)
  rw [runTables_sample, hsq]

/-- The search of the reduction, the ring switch and the opening (`grind`,
`transcript/mod.rs`), with at most `cap` nonces: the digest of the state, the first nonce
whose work hash on the digest, the bits and the nonce has `bits` leading zeros in its first 8
bytes (`workQuery`, the test of `checkWork`), and the nonce absorbed in 8 bytes. `none` if
no nonce below the cap passes; the Rust has no cap. -/
def grind (t : Transcript) (bits cap : ℕ) : Blake2sComp (Option (ℕ × Transcript)) :=
  t.digest >>= fun d =>
    firstNonce (fun n => workQuery d bits (UInt64.ofNat n))
      (fun a => decide (bits ≤ leadingZeros 8 a)) cap 0 >>= fun r =>
    pure (r.map fun n => (n, t.absorb (encodeU64 (UInt64.ofNat n).toNat)))

/-- The search of the circuit proof (`grind`, `proof/reductions/sumcheck.rs`), with at most
`cap` nonces: a sample of 32 bytes, the first nonce whose work hash on the sample and the
nonce has 10 leading zeros in its first 4 bytes (`circuitWorkQuery`, the test of
`checkCircuitWork`), and the nonce absorbed in 8 bytes. `none` if no nonce below the cap
passes; the Rust has no cap. -/
def circuitGrind (t : Transcript) (cap : ℕ) : Blake2sComp (Option (ℕ × Transcript)) :=
  t.sample 32 >>= fun p =>
    firstNonce (fun n => circuitWorkQuery p.1 (UInt64.ofNat n))
      (fun a => decide (10 ≤ leadingZeros 4 a)) cap 0 >>= fun r =>
    pure (r.map fun n => (n, p.2.absorb (encodeU64 (UInt64.ofNat n).toNat)))

/-- The search of the circuit proof on a table. -/
theorem runTables_circuitGrind (O : blake2s.Tables) (t : Transcript) (cap : ℕ) :
    (t.circuitGrind cap).runTables O =
      ((firstNonce (fun n => circuitWorkQuery ((t.sample 32).runTables O).1 (UInt64.ofNat n))
        (fun a => decide (10 ≤ leadingZeros 4 a)) cap 0).runTables O).map fun n =>
          (n, ((t.sample 32).runTables O).2.absorb (encodeU64 (UInt64.ofNat n).toNat)) := by
  simp only [circuitGrind, runTables_bind, runTables_pure]

/-- The search of the other transcripts on a table. -/
theorem runTables_grind (O : blake2s.Tables) (t : Transcript) (bits cap : ℕ) :
    (t.grind bits cap).runTables O =
      ((firstNonce (fun n => workQuery (O .transcript t.digestQuery) bits (UInt64.ofNat n))
        (fun a => decide (bits ≤ leadingZeros 8 a)) cap 0).runTables O).map fun n =>
          (n, t.absorb (encodeU64 (UInt64.ofNat n).toNat)) := by
  simp only [grind, runTables_bind, runTables_pure, runTables_digest]

end Transcript

/-! ## Scripts -/

/-- A program over one transcript state: the operations of the Rust transcript and a
returned value. After an operation the rest of the program is a function of its answer. -/
inductive Script (α : Type) : Type where
  /-- Return a value. -/
  | done (a : α)
  /-- Absorb a string (`absorb_slice`), then go on. -/
  | absorbThen (s : List UInt8) (k : Script α)
  /-- Sample `n` bytes (`fill_sampling_bytes`), then go on with them. -/
  | sampleThen (n : ℕ) (k : List UInt8 → Script α)
  /-- Take the digest of the state (`digest`), then go on with it. -/
  | digestThen (k : Digest → Script α)
  /-- Search in the format of `grind` of the transcript, with a cap, then go on with the
  nonce. -/
  | workThen (bits cap : ℕ) (k : ℕ → Script α)
  /-- Search in the format of the circuit proof, with a cap, then go on with the nonce. -/
  | circuitWorkThen (cap : ℕ) (k : ℕ → Script α)

namespace Script

variable {α β : Type}

/-- One script, then the one that its value selects. -/
def bind : Script α → (α → Script β) → Script β
  | .done a, f => f a
  | .absorbThen s k, f => .absorbThen s (k.bind f)
  | .sampleThen n k, f => .sampleThen n fun o => (k o).bind f
  | .digestThen k, f => .digestThen fun d => (k d).bind f
  | .workThen bits cap k, f => .workThen bits cap fun n => (k n).bind f
  | .circuitWorkThen cap k, f => .circuitWorkThen cap fun n => (k n).bind f

instance : Monad Script where
  pure := .done
  bind := .bind

/-- Absorb a string. -/
def absorb (s : List UInt8) : Script Unit := .absorbThen s (.done ())

/-- Sample `n` bytes. -/
def sample (n : ℕ) : Script (List UInt8) := .sampleThen n .done

/-- The digest of the state. -/
def digest : Script Digest := .digestThen .done

/-- A search in the format of `grind` of the transcript; the value is the nonce. -/
def work (bits cap : ℕ) : Script ℕ := .workThen bits cap .done

/-- A search in the format of the circuit proof; the value is the nonce. -/
def circuitWork (cap : ℕ) : Script ℕ := .circuitWorkThen cap .done

/-- Where a program goes after a search: nowhere if the search found no nonce. -/
def afterWork (k : ℕ → Transcript → Blake2sComp (Option (α × Transcript))) :
    Option (ℕ × Transcript) → Blake2sComp (Option (α × Transcript))
  | none => pure none
  | some p => k p.1 p.2

/-- Run a script on a transcript state, with the operations of `Transcript`. The result is
the value and the state, or `none` if a search found no nonce below its cap. -/
def run : Script α → Transcript → Blake2sComp (Option (α × Transcript))
  | .done a, t => pure (some (a, t))
  | .absorbThen s k, t => k.run (t.absorb s)
  | .sampleThen n k, t => t.sample n >>= fun p => (k p.1).run p.2
  | .digestThen k, t => t.digest >>= fun d => (k d).run t
  | .workThen bits cap k, t => t.grind bits cap >>= afterWork fun n t' => (k n).run t'
  | .circuitWorkThen cap k, t => t.circuitGrind cap >>= afterWork fun n t' => (k n).run t'

/-- The run of a script on a table. -/
def runAt (O : blake2s.Tables) (S : Script α) (t : Transcript) : Option (α × Transcript) :=
  (S.run t).runTables O

variable (O : blake2s.Tables)

/-- A program that returns leaves the state as it is. -/
theorem runAt_pure (a : α) (t : Transcript) :
    (pure a : Script α).runAt O t = some (a, t) := rfl

/-- The run of an absorb and then a program. -/
theorem runAt_absorbThen (s : List UInt8) (k : Script α) (t : Transcript) :
    (absorbThen s k).runAt O t = k.runAt O (t.absorb s) := rfl

/-- The run of a sample and then a program. -/
theorem runAt_sampleThen (n : ℕ) (k : List UInt8 → Script α) (t : Transcript) :
    (sampleThen n k).runAt O t =
      (k ((t.sample n).runTables O).1).runAt O ((t.sample n).runTables O).2 := by
  simp only [runAt, run, runTables_bind]

/-- The run of a digest and then a program. -/
theorem runAt_digestThen (k : Digest → Script α) (t : Transcript) :
    (digestThen k).runAt O t = (k (O .transcript t.digestQuery)).runAt O t := by
  simp only [runAt, run, runTables_bind, Transcript.runTables_digest]

/-- The run of a search of the format of `grind` and then a program. -/
theorem runAt_workThen (bits cap : ℕ) (k : ℕ → Script α) (t : Transcript) :
    (workThen bits cap k).runAt O t =
      ((t.grind bits cap).runTables O).bind fun p => (k p.1).runAt O p.2 := by
  simp only [runAt, run, runTables_bind]
  cases (t.grind bits cap).runTables O <;> rfl

/-- The run of a search of the circuit format and then a program. -/
theorem runAt_circuitWorkThen (cap : ℕ) (k : ℕ → Script α) (t : Transcript) :
    (circuitWorkThen cap k).runAt O t =
      ((t.circuitGrind cap).runTables O).bind fun p => (k p.1).runAt O p.2 := by
  simp only [runAt, run, runTables_bind]
  cases (t.circuitGrind cap).runTables O <;> rfl

/-- **Composition.** The run of two programs in sequence is the run of the first and then,
from its value and its state, the run of the second; it is `none` if the first is. -/
theorem runAt_bind (S : Script α) (f : α → Script β) (t : Transcript) :
    (S >>= f).runAt O t = (S.runAt O t).bind fun p => (f p.1).runAt O p.2 := by
  induction S generalizing t with
  | done a => rfl
  | absorbThen s k ih => exact ih (t.absorb s)
  | sampleThen n k ih =>
    rw [runAt_sampleThen]
    exact (runAt_sampleThen O n (fun o => (k o).bind f) t).trans (ih _ _)
  | digestThen k ih =>
    rw [runAt_digestThen]
    exact (runAt_digestThen O (fun d => (k d).bind f) t).trans (ih _ _)
  | workThen bits cap k ih =>
    rw [runAt_workThen]
    refine (runAt_workThen O bits cap (fun n => (k n).bind f) t).trans ?_
    cases (t.grind bits cap).runTables O with
    | none => rfl
    | some p => exact ih _ _
  | circuitWorkThen cap k ih =>
    rw [runAt_circuitWorkThen]
    refine (runAt_circuitWorkThen O cap (fun n => (k n).bind f) t).trans ?_
    cases (t.circuitGrind cap).runTables O with
    | none => rfl
    | some p => exact ih _ _

/-- An absorb on a table. -/
theorem runAt_absorb (s : List UInt8) (t : Transcript) :
    (absorb s).runAt O t = some ((), t.absorb s) := rfl

/-- A sample on a table. -/
theorem runAt_sample (n : ℕ) (t : Transcript) :
    (sample n).runAt O t = some ((t.sample n).runTables O) := by
  rw [sample, runAt_sampleThen]
  rfl

/-- A digest on a table. -/
theorem runAt_digest (t : Transcript) :
    digest.runAt O t = some (O .transcript t.digestQuery, t) := by
  rw [digest, runAt_digestThen]
  rfl

/-- A search of the format of `grind` on a table. -/
theorem runAt_work (bits cap : ℕ) (t : Transcript) :
    (work bits cap).runAt O t = (t.grind bits cap).runTables O := by
  rw [work, runAt_workThen]
  cases (t.grind bits cap).runTables O <;> rfl

/-- A search of the circuit format on a table. -/
theorem runAt_circuitWork (cap : ℕ) (t : Transcript) :
    (circuitWork cap).runAt O t = (t.circuitGrind cap).runTables O := by
  rw [circuitWork, runAt_circuitWorkThen]
  cases (t.circuitGrind cap).runTables O <;> rfl

/-- Absorb the strings of a list, in order. -/
def absorbAll : List (List UInt8) → Script Unit
  | [] => pure ()
  | s :: rest => .absorbThen s (absorbAll rest)

/-- Absorbing a list of strings adds them to the history, in order. -/
theorem runAt_absorbAll (xs : List (List UInt8)) (t : Transcript) :
    (absorbAll xs).runAt O t =
      some ((), { t with history := t.history ++ xs.map Transcript.Entry.absorbed }) := by
  induction xs generalizing t with
  | nil => simp only [absorbAll, runAt_pure, List.map_nil, List.append_nil]
  | cons s rest ih =>
    rw [absorbAll, runAt_absorbThen, ih]
    simp only [Transcript.absorb, List.append_assoc, List.singleton_append, List.map_cons]

end Script

end PQZcash.Hinoki.ZK
