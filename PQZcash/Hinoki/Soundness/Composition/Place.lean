module

public import PQZcash.Hinoki.Soundness.Composition.Work

@[expose] public section

/-!
# The place of a query in the transcript of its stage

A stage samples its challenges one after the other from one transcript, each behind its proof
of work. The state that a challenge is sampled from holds what the transcript took in before
it, so the challenges of a stage are sampled from states at different places of the transcript,
and a query can start the test of a challenge at one place only. A class whose sets are empty
for the states at other places than its own needs to charge only the queries at its place.

* `placeOf place log x` is the place of the block that the query `x` touches after the log
  `log`, for a function `place` of the state that a block is sampled from: the state after the
  proof of work of the transcript whose block `x` touches. A query touches the block of one
  proof of work unless two digests in the log agree in their first 32 bytes
  (`eq_of_touchesWork`), so that is one place (`placeOf_of_touchesWork`).
* `placeCharge place k i δ` is the charge `δ` for the queries of the stage with the context
  `k` at the place `i`, and 0 for the others.
* `charged_of_places`: events that charge the queries at different places of one stage charge
  a query of the stage the largest of their charges together, and not the sum.
* `Way.ofWorkBlocks_place`: a class of blocks behind a proof of work whose sets are empty
  outside one stage and one place charges the queries of that stage at that place.

## What is not here

The places of the states of a stage: they are with the stage's classes.
-/

namespace PQZcash.Hinoki.Composition

open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open scoped ENNReal

variable {ι : Type*}

/-- The query `x` touches, after the log, a block at the place `i`: the block behind the proof
of work of a valid transcript, not one of the proofs of work, with some nonce, and `place` of
that transcript after it absorbed the nonce is `i`. -/
def PlaceAt (place : Transcript → ι) (log : blake3.Log) (x : blake3.Query) (i : ι) : Prop :=
  ∃ (t : Transcript) (nonce : UInt64) (bits count : ℕ), t.Valid ∧ t.context ≠ .openingWork
    ∧ TouchesWork bits count log (t, nonce) x ∧ place (afterWork t nonce) = i

open Classical in
/-- **The place of the block that a query touches**, after a log, for a function `place` of the
state that a block is sampled from, if the query touches a block. -/
noncomputable def placeOf (place : Transcript → ι) (log : blake3.Log) (x : blake3.Query) :
    Option ι :=
  if h : ∃ i, PlaceAt place log x i then some (Classical.choose h) else none

/-- **A query touches blocks at one place.** A query that touches the block behind a proof of
work of a valid transcript, not one of the proofs of work, has the place of that transcript
after it absorbed the nonce, unless two digests in the log agree in their first 32 bytes. -/
theorem placeOf_of_touchesWork (place : Transcript → ι) {bits count : ℕ} {before : blake3.Log}
    {t : Transcript} {nonce : UInt64} {x : blake3.Query} (ht : t.Valid)
    (hcontext : t.context ≠ .openingWork) (hx : TouchesWork bits count before (t, nonce) x)
    (hagree : ¬before.HasProjCollision .transcript Transcript.half) :
    placeOf place before x = some (place (afterWork t nonce)) := by
  have hex : ∃ i, PlaceAt place before x i := ⟨_, t, nonce, bits, count, ht, hcontext, hx, rfl⟩
  obtain ⟨t', nonce', bits', count', ht', hcontext', hx', hi⟩ := Classical.choose_spec hex
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_touchesWork ht' hcontext' ht hcontext hx' hx hagree)
  unfold placeOf
  split
  · exact congrArg some hi.symm
  · next h => exact absurd hex h

open Classical in
/-- **The charge of a class at one place of one stage**: `δ` for a query of the stage whose
transcript has the context `k` that touches a block at the place `i`, after the log, and 0 for
any other query. -/
noncomputable def placeCharge (place : Transcript → ι) (k : Context) (i : ι) (δ : ℝ≥0∞)
    (log : blake3.Log) (x : blake3.Query) : ℝ≥0∞ :=
  if stageOf log x = some k ∧ placeOf place log x = some i then δ else 0

/-- A query of the stage at the place has the charge. -/
theorem placeCharge_of {place : Transcript → ι} {k : Context} {i : ι} {log : blake3.Log}
    {x : blake3.Query} (hstage : stageOf log x = some k) (hplace : placeOf place log x = some i)
    (δ : ℝ≥0∞) : placeCharge place k i δ log x = δ :=
  ite_eq_left ⟨hstage, hplace⟩

/-- The charge at a place of a stage is at most the charge of the stage. -/
theorem placeCharge_le_stageCharge (place : Transcript → ι) (k : Context) (i : ι) (δ : ℝ≥0∞)
    (log : blake3.Log) (x : blake3.Query) :
    placeCharge place k i δ log x ≤ stageCharge k δ log x := by
  by_cases h : stageOf log x = some k ∧ placeOf place log x = some i
  · rw [placeCharge_of h.1 h.2, stageCharge_of_stageOf h.1]
  · have hzero : placeCharge place k i δ log x = 0 := ite_eq_right h
    rw [hzero]
    exact zero_le

/-- **A query is at one place.** The charges at different places of one stage add up, for any
query, to the charge of the stage with the largest of them at most. -/
theorem sum_map_placeCharge_le {κ : Type*} (place : Transcript → ι) (k : Context) (f : κ → ι)
    (δ : κ → ℝ≥0∞) {Δ : ℝ≥0∞} (l : List κ) (hnodup : (l.map f).Nodup)
    (hδ : ∀ a ∈ l, δ a ≤ Δ) (log : blake3.Log) (x : blake3.Query) :
    (l.map fun a => placeCharge place k (f a) (δ a) log x).sum ≤ stageCharge k Δ log x := by
  induction l with
  | nil => exact zero_le
  | cons a l ih =>
    rw [List.map_cons, List.nodup_cons] at hnodup
    rw [List.map_cons, List.sum_cons]
    by_cases ha : stageOf log x = some k ∧ placeOf place log x = some (f a)
    · have htail : (l.map fun b => placeCharge place k (f b) (δ b) log x).sum = 0 := by
        refine List.sum_eq_zero fun y hy => ?_
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
        exact ite_eq_right fun hb' =>
          hnodup.1 (List.mem_map.mpr ⟨b, hb, Option.some.inj (hb'.2.symm.trans ha.2)⟩)
      rw [htail, add_zero, placeCharge_of ha.1 ha.2, stageCharge_of_stageOf ha.1]
      exact hδ a List.mem_cons_self
    · have hzero : placeCharge place k (f a) (δ a) log x = 0 := ite_eq_right ha
      rw [hzero, zero_add]
      exact ih hnodup.2 fun b hb => hδ b (List.mem_cons_of_mem _ hb)

open Classical in
/-- **The events at different places of one stage, together.** If each event of a list charges
the queries of the stage with the context `k` at its own place, and no two of them have the
same place, the event that one of them holds charges a query of the stage the largest of their
charges at most, and any other query nothing. -/
theorem charged_of_places {κ : Type*} (place : Transcript → ι) (k : Context) (l : List κ)
    {Bad : κ → blake3.Log → Prop} (f : κ → ι) (δ : κ → ℝ≥0∞) {Δ : ℝ≥0∞}
    (h : ∀ a ∈ l, Charged (Bad a) (placeCharge place k (f a) (δ a)))
    (hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) (hδ : ∀ a ∈ l, δ a ≤ Δ) :
    Charged (fun log => ∃ a ∈ l, Bad a log) (stageCharge k Δ) := by
  have hnodup : (l.dedup.map f).Nodup :=
    (List.nodup_dedup l).map_on fun a ha b hb =>
      hinj a (List.mem_dedup.mp ha) b (List.mem_dedup.mp hb)
  refine (Charged.exists_mem l.dedup fun a ha => h a (List.mem_dedup.mp ha)).mono ?_
    fun log x _ _ => sum_map_placeCharge_le place k f δ l.dedup hnodup
      (fun a ha => hδ a (List.mem_dedup.mp ha)) log x
  rintro log ⟨a, ha, hbad⟩
  exact ⟨a, List.mem_dedup.mpr ha, hbad⟩

/-- **A class of blocks behind a proof of work charges the queries at one place of one stage.**
Suppose that the set of a block is empty unless the transcript of its proof of work has the
context `k`, which is not the context of the proofs of work of the circuit transcript, and the
state that the block is sampled from is at the place `i`. Then the class charges a query of
the stage with that context at that place its term, `m / (2 ^ 128 * 2 ^ bits)`, and any other
query nothing. -/
theorem Way.ofWorkBlocks_place {accept : blake3.Log → Transcript → List F128 → Bool}
    {bits count m : ℕ} (hbits : bits ≤ 64)
    (hdensity : ∀ before s,
      {p : Fin count → F128 | accept before s (List.ofFn p) = true}.ncard * 2 ^ 128
        ≤ m * (2 ^ 128) ^ count)
    {k : Context} (hcircuit : k ≠ .circuitWork) {place : Transcript → ι} {i : ι}
    (hstage : ∀ before t nonce block, accept before (afterWork t nonce) block = true →
      t.context = k ∧ place (afterWork t nonce) = i) :
    Charged (Way.ofWorkBlocks accept bits count m).Bad
      (placeCharge place k i (bound (Term.bytes16 m bits).error)) := by
  refine workHit_charged hbits hdensity
    fun before t nonce x ht hcontext htouch hagree ⟨block, hblock⟩ => ?_
  obtain ⟨hk, hi⟩ := hstage before t nonce block hblock
  have hstageOf : stageOf before x = some k :=
    (stageOf_of_touchesWork htouch hcontext (hk ▸ hcircuit) hagree).trans (congrArg some hk)
  have hplace : placeOf place before x = some i :=
    (placeOf_of_touchesWork place ht hcontext htouch hagree).trans (congrArg some hi)
  rw [placeCharge_of hstageOf hplace, bound_bytes16_error]

end PQZcash.Hinoki.Composition
