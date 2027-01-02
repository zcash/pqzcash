module

public import PQZcash.Hinoki.ZK.JunkLoop
public import PQZcash.Hinoki.ZK.FiatShamirWork
public import PQZcash.Hinoki.ZK.Blake2sFormat

@[expose] public section

/-!
# Salts that are derived from a secret seed

The theorems of `LeavesTrees.lean` and `FiatShamirTrees.lean` give every leaf an independent uniform
salt. Hinoki draws one 32-byte seed for a tree and reads the salts off the stream `suite::salts`
under that seed, a keyed stream of BLAKE2s. This file proves that the two are within a small error
for an observer of a retry loop on one cache.

## The model

The stream is a random oracle `κ`. The prover asks it at `kin s 0`, …, `kin s (nb - 1)` for its
secret seed `s` and gets `nb` blocks (`seedBlocks`). The salts of the attempt are `expand` of
these blocks. For the stream of the salts this is the oracle `Blake2sOracle.rowSalts`, whose
domain is a key and a block index: a block of the stream under a secret key is a query at that
key.
The idealization is that the stream under a fresh key is a random function of the block index,
and that the observer can ask it under any key.

* `seededGame`: each attempt draws a seed, derives its salts and runs the attempt `A`.
* `uniformSaltGame`: each attempt draws its salts uniformly and runs `A`.

`A` does not ask `κ`. An attempt derives all its salts at its start; Hinoki derives the salts of
the second tree at the second commitment.

## The result

`seed_salts_error_bound`: the two games are within

`2 * c * ((q₁ κ + (c - 1) * nb) * δ + δ₂) + c * (q₁ κ + q₃ κ) * δ`,

where `δ` bounds the chance that a fixed input of `κ` is one of the inputs of a uniform seed
(`2 ^ (-256)` for one 32-byte seed), `δ₂` bounds the chance that the inputs of a seed repeat
(two seeds of an attempt that are equal), and `q₁ κ`, `q₃ κ` count the queries of the observer
to `κ`. The first term is the chance that a seed repeats an input of the cache or of itself,
counted twice. The second is the chance that the observer asks `κ` at the seed of an attempt,
for each attempt.

## The proof

Program the answers of `κ` (`programQueries_error_bound`). Then each attempt leaves the entries
of its derivation in the cache and runs with salts that are `expand` of uniform blocks. The
entries are forgotten by `junk_loop_twoPhase_eventClose` of `JunkLoop.lean`: an attempt reads
its seed only there.

## The composition

`uniformSaltGame_eq`: an honest loop with uniform salts is `uniformSaltGame` of its attempts. So the
hop goes in front of the retry theorems. `SaltSeedOpen.lean` composes it with the format with an
early opening. The simulator is unchanged.

## What is not covered

An attempt asks the stream for the salts of both trees at its start. In Hinoki the second seed
is drawn at the second commitment. The seed is used for the salts only.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open MeasureTheory
open scoped ENNReal

universe uι ud

section SaltSeed

variable {ι : Type uι} {spec : OracleSpec.{uι, ud, 0} ι} {κ : ι} {Sd Sl Ω Out Aux β : Type}

/-- The entries of the derivation of the blocks `B` from the seed `s`. -/
def seedEntries (κ : ι) (kin : Sd → ℕ → spec.domain κ) (s : Sd) (B : List (spec.range κ)) :
    spec.Log :=
  tapeEntries κ (chainInputs (fun bs : List (spec.range κ) => kin s bs.length) [] B) B

/-- The derivation: ask the stream oracle `κ` for the first `nb` blocks under the seed `s`. -/
def seedBlocks (κ : ι) (kin : Sd → ℕ → spec.domain κ) (nb : ℕ) (s : Sd) :
    MultiOracleComp spec (List (spec.range κ)) :=
  fsRoundsHalt κ (fun bs => kin s bs.length) (fun _ => false) nb []

variable [Fintype Sd] [Nonempty Sd] [Fintype Sl] [Nonempty Sl]

/-- One attempt with derived salts: draw a seed, derive the blocks, and run `A` with the salts
`expand` of the blocks. -/
def seededTry (kin : Sd → ℕ → spec.domain κ) (nb : ℕ) (expand : List (spec.range κ) → Sl)
    (A : Sl → MultiOracleComp spec Out) : ProgComp spec Out :=
  .draw Sd fun s => ProgComp.lift (seedBlocks κ kin nb s >>= fun B => A (expand B))

/-- One attempt with uniform salts. -/
def uniformTry (A : Sl → MultiOracleComp spec Out) : ProgComp spec Out :=
  .draw Sl fun S => ProgComp.lift (A S)

variable [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)]

/-- The game with derived salts. Each of up to `c` attempts has an independent state `ω`, draws
a seed and derives its salts. The observer runs before and after on the same cache. -/
noncomputable def seededGame (kin : Sd → ℕ → spec.domain κ) (nb : ℕ)
    (expand : List (spec.range κ) → Sl) (A : Ω → Sl → MultiOracleComp spec Out)
    (ok : Out → Bool) (c : ℕ) (μ : PMF Ω) (pre : MultiOracleComp spec Aux)
    (post : Option Out → Aux → MultiOracleComp spec β) : PMF (Option β) :=
  (piLaw c fun _ => μ).bind fun ωs =>
    twoPhase pre (retryLoop ok c fun k => seededTry kin nb expand (A (ωs k))) post

/-- The game with uniform salts in each attempt. -/
noncomputable def uniformSaltGame (A : Ω → Sl → MultiOracleComp spec Out) (ok : Out → Bool)
    (c : ℕ) (μ : PMF Ω) (pre : MultiOracleComp spec Aux)
    (post : Option Out → Aux → MultiOracleComp spec β) : PMF (Option β) :=
  (piLaw c fun _ => μ).bind fun ωs =>
    twoPhase pre (retryLoop ok c fun k => uniformTry (A (ωs k))) post

/-- What one attempt draws when the answers of `κ` are programmed: its state, its seed and the
blocks of the stream. -/
noncomputable def seedDraw (κ : ι) (Sd : Type) [Fintype Sd] [Nonempty Sd] (nb : ℕ) (μ : PMF Ω) :
    PMF (Ω × Sd × (Fin nb → spec.range κ)) :=
  μ.bind fun ω => (uniform Sd).bind fun s =>
    (uniform (Fin nb → spec.range κ)).map fun t => (ω, s, t)

/-- What the derivation of an attempt leaves in the cache. -/
def seedJunk (kin : Sd → ℕ → spec.domain κ) {nb : ℕ}
    (x : Ω × Sd × (Fin nb → spec.range κ)) : ProgComp spec Unit :=
  ProgComp.programAll (seedEntries κ kin x.2.1 (List.ofFn x.2.2)) (.pure ())

/-- The attempt with the salts of given blocks. It does not read the seed. -/
def saltRun (expand : List (spec.range κ) → Sl) (A : Ω → Sl → MultiOracleComp spec Out)
    {nb : ℕ} (z : Ω × (Fin nb → spec.range κ)) : ProgComp spec Out :=
  ProgComp.lift (A z.1 (expand (List.ofFn z.2)))

omit [Fintype Sl] [Nonempty Sl] in
/-- An attempt with programmed answers of `κ`: uniform blocks, programmed at the inputs of the
seed, and then the attempt with their salts. `A` must not ask `κ`. -/
theorem run_programQueries_seededTry (kin : Sd → ℕ → spec.domain κ) (nb : ℕ)
    (expand : List (spec.range κ) → Sl) {A : Sl → MultiOracleComp spec Out} {qA : ι → ℕ}
    (hA : ∀ S, (A S).QueryBound qA) (hκ : qA κ = 0) (L : spec.Log) :
    ((seededTry kin nb expand A).programQueries fun j => j = κ).run L =
      (uniform Sd).bind fun s => (uniform (Fin nb → spec.range κ)).bind fun t =>
        (ProgComp.programAll (seedEntries κ kin s (List.ofFn t))
          (ProgComp.lift (A (expand (List.ofFn t))))).run L := by
  have hstep : ∀ s : Sd,
      (ProgComp.lift (seedBlocks κ kin nb s >>= fun B => A (expand B))).programQueries
        (fun j => j = κ) =
      (ProgComp.lift (seedBlocks κ kin nb s)).programQueries (fun j => j = κ) >>= fun B =>
        ProgComp.lift (A (expand B)) := by
    intro s
    rw [ProgComp.lift_bind, ProgComp.programQueries_bind]
    refine congrArg _ (funext fun B => ?_)
    exact ProgComp.programQueries_lift _ (hA _) fun j hj => hj ▸ hκ
  rw [seededTry]
  change (ProgComp.draw Sd fun s => (ProgComp.lift _).programQueries _).run L = _
  rw [ProgComp.run]
  refine congrArg _ (funext fun s => ?_)
  rw [hstep, seedBlocks, run_programQueries_fsRoundsHalt]
  refine congrArg _ (funext fun t => ?_)
  rw [haltLen_eq_length _ _ _ (fun _ _ => rfl), List.take_length,
    List.take_of_length_le (by rw [length_chainInputs]), List.nil_append]
  rfl

omit [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)] [Fintype Sl] [Nonempty Sl] in
/-- A cache holds an input of a uniform seed with probability at most `δ` for each of its
entries of `κ`. -/
theorem seed_hit_prob_le [DecidableEq ι] (kin : Sd → ℕ → spec.domain κ) {δ : ℝ≥0∞}
    (hδ : ∀ t, (uniform Sd).toOuterMeasure {s | ∃ i, kin s i = t} ≤ δ) (K : spec.Log) :
    (uniform Sd).toOuterMeasure {s | ∃ i, (⟨κ, kin s i⟩ : spec.Query) ∈ K.keys} ≤
      K.count κ * δ := by
  induction K with
  | nil => simp
  | cons e K ih =>
    obtain ⟨⟨i', x⟩, r⟩ := e
    have hcons : OracleSpec.Log.count (⟨⟨i', x⟩, r⟩ :: K) κ =
        OracleSpec.Log.count K κ + if i' = κ then 1 else 0 := by
      simp [OracleSpec.Log.count, List.countP_cons]
    by_cases hi : i' = κ
    · subst hi
      have hsub : {s | ∃ i, (⟨i', kin s i⟩ : spec.Query) ∈ List.keys (⟨⟨i', x⟩, r⟩ :: K)} ⊆
          {s | ∃ i, kin s i = x} ∪ {s | ∃ i, (⟨i', kin s i⟩ : spec.Query) ∈ K.keys} := by
        rintro s ⟨i, hi⟩
        have hi' : (⟨i', kin s i⟩ : spec.Query) ∈ (⟨i', x⟩ : spec.Query) :: K.keys := hi
        rcases List.mem_cons.mp hi' with h | h
        · exact Or.inl ⟨i, eq_of_heq (Sigma.mk.inj h).2⟩
        · exact Or.inr ⟨i, h⟩
      refine ((measure_mono hsub).trans (measure_union_le _ _)).trans
        ((add_le_add (hδ x) ih).trans_eq ?_)
      rw [hcons]
      simp [add_mul, add_comm]
    · have hsub : {s | ∃ i, (⟨κ, kin s i⟩ : spec.Query) ∈ List.keys (⟨⟨i', x⟩, r⟩ :: K)} ⊆
          {s | ∃ i, (⟨κ, kin s i⟩ : spec.Query) ∈ K.keys} := by
        rintro s ⟨i, hi₀⟩
        have hi' : (⟨κ, kin s i⟩ : spec.Query) ∈ (⟨i', x⟩ : spec.Query) :: K.keys := hi₀
        rcases List.mem_cons.mp hi' with h | h
        · exact absurd (Sigma.mk.inj h).1.symm hi
        · exact ⟨i, h⟩
      refine ((measure_mono hsub).trans ih).trans_eq ?_
      rw [hcons]
      simp [hi]

omit [Fintype Sd] [Nonempty Sd] [Fintype Sl] [Nonempty Sl] [DecidableEq ι]
  [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)] in
/-- An input of the derivation is an input of the seed. -/
theorem mem_keys_seedEntries {kin : Sd → ℕ → spec.domain κ} {s : Sd}
    {B : List (spec.range κ)} {x : spec.Query} (hx : x ∈ (seedEntries κ kin s B).keys) :
    ∃ i, x = ⟨κ, kin s i⟩ := by
  obtain ⟨t, ht, rfl⟩ := mem_of_mem_keys_tapeEntries hx
  obtain ⟨i, -, rfl⟩ := mem_chainInputs ht
  exact ⟨_, rfl⟩

omit [Fintype Sd] [Nonempty Sd] [Fintype Sl] [Nonempty Sl] [∀ i, DecidableEq (spec.domain i)]
  [∀ i, Fintype (spec.range i)] [∀ i, Nonempty (spec.range i)] in
/-- The derivation of `nb` blocks has at most `nb` entries, all of `κ`. -/
theorem count_seedEntries_le (kin : Sd → ℕ → spec.domain κ) (s : Sd) {nb : ℕ}
    (t : Fin nb → spec.range κ) (j : ι) :
    OracleSpec.Log.count (seedEntries κ kin s (List.ofFn t)) j ≤ if j = κ then nb else 0 := by
  refine (count_tapeEntries_le _ _ j).trans ?_
  rw [List.length_ofFn]

/-- A lifted computation does not fail. -/
theorem run_lift_fail {α : Type} (X : MultiOracleComp spec α) (L : spec.Log) :
    ((ProgComp.lift X).run L).toOuterMeasure {none} = 0 := by
  rw [ProgComp.run_lift, PMF.toOuterMeasure_map_apply]
  have h : (some ⁻¹' ({none} : Set (Option (α × spec.Log)))) = ∅ :=
    Set.eq_empty_of_forall_notMem fun x hx => by cases hx
  rw [h]
  simp

omit [Fintype Sd] [Nonempty Sd] in
/-- The programmed derivation fails only if the cache holds an input of the seed, or the inputs
of the seed repeat. -/
theorem programmed_seed_fail_le (kin : Sd → ℕ → spec.domain κ) (s : Sd)
    (B : List (spec.range κ)) {α : Type} (X : MultiOracleComp spec α) (L : spec.Log) :
    ((ProgComp.programAll (seedEntries κ kin s B) (ProgComp.lift X)).run L).toOuterMeasure
        {none} ≤
      ({s | ∃ i, (⟨κ, kin s i⟩ : spec.Query) ∈ L.keys} : Set Sd).indicator (fun _ => 1) s +
        ({s | ¬ Function.Injective (kin s)} : Set Sd).indicator (fun _ => 1) s := by
  by_cases hinj : Function.Injective (kin s)
  swap
  · rw [Set.indicator_of_mem (show s ∈ {s | ¬ Function.Injective (kin s)} from hinj)]
    exact (toOuterMeasure_apply_le_one _ _).trans le_add_self
  by_cases hs : ∃ i, (⟨κ, kin s i⟩ : spec.Query) ∈ L.keys
  · rw [Set.indicator_of_mem (show s ∈ {s | ∃ i, (⟨κ, kin s i⟩ : spec.Query) ∈ L.keys} from hs)]
    exact (toOuterMeasure_apply_le_one _ _).trans le_self_add
  · refine le_of_eq_of_le ?_ zero_le
    have hfresh : ∀ x ∈ (seedEntries κ kin s B).keys, x ∉ L.keys := fun x hx hmem => by
      obtain ⟨i, rfl⟩ := mem_keys_seedEntries hx
      exact hs ⟨i, hmem⟩
    have hnd : (seedEntries κ kin s B).NodupKeys :=
      nodupKeys_tapeEntries _ (nodup_chainInputs (fun a b hab => hinj hab) [] B)
    rw [ProgComp.run_programAll, ProgComp.installAll_of_fresh hnd hfresh]
    exact run_lift_fail X _

variable {kin : Sd → ℕ → spec.domain κ} {nb : ℕ} {expand : List (spec.range κ) → Sl}
  {A : Ω → Sl → MultiOracleComp spec Out} {qA q₁ q₃ : ι → ℕ} {ok : Out → Bool} {c : ℕ}
  {μ : PMF Ω} {δ δ₂ : ℝ≥0∞}

/-- What one attempt with derived salts adds to the cache at most. -/
def seedFoot (κ : ι) (nb : ℕ) (qA : ι → ℕ) (j : ι) : ℕ := (if j = κ then nb else 0) + qA j

omit [Fintype Sl] [Nonempty Sl] in
/-- The loop of the programmed attempts rarely fails: an attempt fails only if the cache holds
an input of its seed, or the inputs of its seed repeat. -/
theorem seeded_programmed_fail_le
    (hinj : (uniform Sd).toOuterMeasure {s | ¬ Function.Injective (kin s)} ≤ δ₂)
    (hδ : ∀ t, (uniform Sd).toOuterMeasure {s | ∃ i, kin s i = t} ≤ δ)
    (hA : ∀ ω S, (A ω S).QueryBound qA) (hκ : qA κ = 0) (ωs : Fin c → Ω) {L : spec.Log}
    (hL : ∀ j, L.count j ≤ q₁ j) :
    ((retryLoop ok c fun k =>
        (seededTry kin nb expand (A (ωs k))).programQueries fun j => j = κ).run
          L).toOuterMeasure {none} ≤ c * (((q₁ κ + (c - 1) * nb : ℕ) : ℝ≥0∞) * δ + δ₂) := by
  refine retryLoop_fail_prob_le _ _ c _
    (fun j L => ∀ i, L.count i ≤ q₁ i + j * seedFoot κ nb qA i)
    (fun k L hI => ⟨?_, fun o L' ho i => ?_⟩) L (by simpa using hL)
  · rw [run_programQueries_seededTry kin nb expand (hA _) hκ, ← expect_indicator, expect_bind]
    refine (expect_mono (g := fun s =>
      ({s | ∃ i, (⟨κ, kin s i⟩ : spec.Query) ∈ L.keys} : Set Sd).indicator (fun _ => 1) s +
        ({s | ¬ Function.Injective (kin s)} : Set Sd).indicator (fun _ => 1) s)
      fun s _ => ?_).trans ?_
    · rw [expect_bind]
      refine (expect_mono fun t _ => ?_).trans_eq (expect_const _ _)
      rw [expect_indicator]
      exact programmed_seed_fail_le kin s _ _ L
    rw [expect_add, expect_indicator, expect_indicator]
    refine add_le_add ((seed_hit_prob_le kin hδ L).trans (mul_le_mul_left ?_ _)) hinj
    · have h := hI κ
      simp only [seedFoot, hκ, ↓reduceIte, add_zero] at h
      have hk : (k : ℕ) * nb ≤ (c - 1) * nb := Nat.mul_le_mul_right _ (by omega)
      exact_mod_cast h.trans (Nat.add_le_add_left hk _)
  · rw [run_programQueries_seededTry kin nb expand (hA _) hκ] at ho
    obtain ⟨s, -, ho⟩ := (PMF.mem_support_bind_iff _ _ _).mp ho
    obtain ⟨t, -, ho⟩ := (PMF.mem_support_bind_iff _ _ _).mp ho
    have h : L'.count i ≤ L.count i + ((if i = κ then nb else 0) + qA i) :=
      Footprint.programAll (count_seedEntries_le kin s t)
        (Footprint.lift (hA (ωs k) (expand (List.ofFn t)))) L L' o ho i
    have h' := hI i
    have e : ((k : ℕ) + 1) * seedFoot κ nb qA i =
        (k : ℕ) * seedFoot κ nb qA i + ((if i = κ then nb else 0) + qA i) := by
      rw [Nat.add_mul, one_mul, seedFoot]
    change _ ≤ _ + ((k : ℕ) + 1) * seedFoot κ nb qA i
    rw [e]
    omega

omit [Fintype Sl] [Nonempty Sl] in
variable (kin nb expand A ok c μ) in
/-- The loop of the programmed attempts, as a loop over independent draws: each attempt leaves
the entries of its derivation and runs with the salts of its blocks. -/
theorem seeded_programmed_eq (hA : ∀ ω S, (A ω S).QueryBound qA) (hκ : qA κ = 0)
    (pre : MultiOracleComp spec Aux) (post : Option Out → Aux → MultiOracleComp spec β) :
    ((piLaw c fun _ => seedDraw κ Sd nb μ).bind fun xs =>
        twoPhase pre (retryLoop ok c fun k => seedJunk kin (xs k) >>= fun _ =>
          saltRun expand A ((xs k).1, (xs k).2.2)) post) =
      (piLaw c fun _ => μ).bind fun ωs =>
        twoPhase pre (retryLoop ok c fun k =>
          (seededTry kin nb expand (A (ωs k))).programQueries fun j => j = κ) post := by
  rw [seedDraw, piLaw_bind_const, PMF.bind_bind]
  refine congrArg _ (funext fun ωs => ?_)
  exact (twoPhase_eq_bind_of_run _ _ _ _ _
    (run_retryLoop_of_mixture ok
      (fun x : Ω × Sd × (Fin nb → spec.range κ) => seedJunk kin x >>= fun _ =>
        saltRun expand A (x.1, x.2.2)) c _ _ fun k L => by
        rw [run_programQueries_seededTry kin nb expand (hA _) hκ, PMF.bind_bind]
        refine congrArg _ (funext fun s => ?_)
        rw [PMF.bind_map]
        refine congrArg _ (funext fun t => ?_)
        change _ = (ProgComp.programAll _ (ProgComp.pure ()) >>= fun _ => _).run L
        rw [ProgComp.programAll_bind]
        rfl)).symm

variable (nb expand A ok c μ) in
/-- The loop of the attempts with the salts of uniform blocks is the loop with uniform salts.
`expand` must send uniform blocks to uniform salts. -/
theorem uniformSalt_eq
    (hexp : (uniform (Fin nb → spec.range κ)).map (fun t => expand (List.ofFn t)) = uniform Sl)
    (pre : MultiOracleComp spec Aux) (post : Option Out → Aux → MultiOracleComp spec β) :
    ((piLaw c fun _ => seedDraw κ Sd nb μ).bind fun xs =>
        twoPhase pre (retryLoop ok c fun k => saltRun expand A ((xs k).1, (xs k).2.2)) post) =
      uniformSaltGame A ok c μ pre post := by
  rw [seedDraw, piLaw_bind_const, PMF.bind_bind, uniformSaltGame]
  refine congrArg _ (funext fun ωs => ?_)
  exact (twoPhase_eq_bind_of_run _ _ _ _ _
    (run_retryLoop_of_mixture ok
      (fun x : Ω × Sd × (Fin nb → spec.range κ) => saltRun expand A (x.1, x.2.2)) c _ _
      fun k L => by
        rw [uniformTry, ProgComp.run, ← hexp, PMF.bind_map]
        simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, PMF.bind_const]
        rfl)).symm

/-- **Derived salts are as good as uniform salts.** The game in which each attempt derives its
salts from a fresh secret seed through the stream oracle `κ` and the game in which each attempt
draws them uniformly are within

`2 * c * ((q₁ κ + (c - 1) * nb) * δ + δ₂) + c * (q₁ κ + q₃ κ) * δ`.

`δ` bounds the chance that a fixed input of `κ` is an input of a uniform seed (`hδ`), `δ₂` the
chance that the inputs of a uniform seed repeat (`hinj`), `expand` sends uniform blocks to
uniform salts (`hexp`), and the attempt `A` does not ask `κ` (`hκ`). The observer may ask `κ`
before and after, `q₁ κ` and `q₃ κ` times. -/
theorem seed_salts_error_bound
    (hinj : (uniform Sd).toOuterMeasure {s | ¬ Function.Injective (kin s)} ≤ δ₂)
    (hδ : ∀ t, (uniform Sd).toOuterMeasure {s | ∃ i, kin s i = t} ≤ δ)
    (hexp : (uniform (Fin nb → spec.range κ)).map (fun t => expand (List.ofFn t)) = uniform Sl)
    (hA : ∀ ω S, (A ω S).QueryBound qA) (hκ : qA κ = 0) {pre : MultiOracleComp spec Aux}
    {post : Option Out → Aux → MultiOracleComp spec β} (hpre : pre.QueryBound q₁)
    (hpost : ∀ r aux, (post r aux).QueryBound q₃) :
    EventClose (seededGame kin nb expand A ok c μ pre post) (uniformSaltGame A ok c μ pre post)
      (c * (((q₁ κ + (c - 1) * nb : ℕ) : ℝ≥0∞) * δ + δ₂) +
        (c * (((q₁ κ + (c - 1) * nb : ℕ) : ℝ≥0∞) * δ + δ₂) + 0 +
          c * (((q₁ κ + q₃ κ : ℕ) : ℝ≥0∞) * δ))) := by
  classical
  -- The programmed loop rarely fails.
  have hfail : ∀ ωs : Fin c → Ω, (twoPhase pre (retryLoop ok c fun k =>
      (seededTry kin nb expand (A (ωs k))).programQueries fun j => j = κ)
        post).toOuterMeasure {none} ≤ c * (((q₁ κ + (c - 1) * nb : ℕ) : ℝ≥0∞) * δ + δ₂) := by
    intro ωs
    rw [twoPhase_none]
    refine (expect_mono fun y hy => ?_).trans_eq (expect_const _ _)
    obtain ⟨new, hnew, hcount⟩ := exists_append_of_mem_support hpre hy
    exact seeded_programmed_fail_le hinj hδ hA hκ ωs (L := y.2) fun j => by
      rw [hnew, List.append_nil]
      exact hcount j
  -- Program the answers of the stream oracle.
  have h1 : EventClose (seededGame kin nb expand A ok c μ pre post)
      ((piLaw c fun _ => μ).bind fun ωs => twoPhase pre (retryLoop ok c fun k =>
        (seededTry kin nb expand (A (ωs k))).programQueries fun j => j = κ) post)
      (c * (((q₁ κ + (c - 1) * nb : ℕ) : ℝ≥0∞) * δ + δ₂)) :=
    eventClose_bind_const _ fun ωs _ => by
      have h := programQueries_error_bound (fun j => j = κ) pre
        (retryLoop ok c fun k => seededTry kin nb expand (A (ωs k))) post
      rw [programQueries_retryLoop] at h
      exact h.mono (hfail ωs)
  rw [← seeded_programmed_eq kin nb expand A ok c μ hA hκ] at h1
  -- Forget the entries of the derivations.
  have hJ : ∀ x : Ω × Sd × (Fin nb → spec.range κ),
      Footprint (seedJunk kin x) fun j => (if j = κ then nb else 0) + 0 := fun x =>
    Footprint.programAll (count_seedEntries_le kin x.2.1 x.2.2) (Footprint.pure ())
  have h2 := junk_loop_twoPhase_eventClose (ok := ok) (c := c) (foot := seedFoot κ nb qA)
    (footP := qA) (footC := qA) (ξ := seedDraw κ Sd nb μ)
    (π := fun x : Ω × Sd × (Fin nb → spec.range κ) => (x.1, x.2.2)) (J := seedJunk kin)
    (R := saltRun expand A) (ε := ((q₁ κ + q₃ κ : ℕ) : ℝ≥0∞) * δ) hpre hpost
    (fun x L L₁ L₂ o h₁ h₂ j => by
      have e₁ : L₁.count j ≤ L.count j + ((if j = κ then nb else 0) + 0) := hJ x L L₁ () h₁ j
      have e₂ : L₂.count j ≤ L₁.count j + qA j :=
        Footprint.lift (hA x.1 (expand (List.ofFn x.2.2))) L₁ L₂ o h₂ j
      rw [seedFoot]
      omega)
    (fun x L L' o h j => by
      have e := Footprint.lift (hA x.1 (expand (List.ofFn x.2.2))) L L' o h j
      split_ifs <;> exact e)
    (by
      intro L _ Bk hBk
      rw [seedDraw, expect_bind]
      refine (expect_mono fun ω _ => ?_).trans_eq (expect_const μ _)
      rw [expect_bind]
      simp only [expect_map]
      rw [expect_comm]
      refine (expect_mono fun t _ => ?_).trans_eq (expect_const _ _)
      rw [expect_comm]
      refine (expect_mono fun o ho => ?_).trans_eq (expect_const _ _)
      cases o with
      | none => simp
      | some K =>
        have hKc : K.count κ ≤ q₁ κ + c * qA κ + qA κ + q₃ κ :=
          hBk (ω, Classical.arbitrary Sd, t) K ho κ
        simp only [hκ, Nat.mul_zero, Nat.add_zero] at hKc
        refine (expect_mono (g := ({s | ∃ i, (⟨κ, kin s i⟩ : spec.Query) ∈ K.keys} :
          Set Sd).indicator fun _ => 1) fun s _ => ?_).trans ((expect_indicator _ _).le.trans
            ((seed_hit_prob_le kin hδ K).trans (mul_le_mul_left (by exact_mod_cast hKc) _)))
        by_cases hs : ∃ i, (⟨κ, kin s i⟩ : spec.Query) ∈ K.keys
        · rw [Set.indicator_of_mem (show s ∈ {s | ∃ i, (⟨κ, kin s i⟩ : spec.Query) ∈ K.keys}
            from hs)]
          exact toOuterMeasure_apply_le_one _ _
        · refine le_of_eq_of_le ?_ zero_le
          change ((seedJunk kin (ω, s, t)).run L).toOuterMeasure (junkHit L K) = 0
          rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
          rintro o' ho' ⟨y, hy, x, hx, hxL, hxK⟩
          obtain rfl := Option.mem_def.mp hy
          obtain ⟨hk, hkeq, -⟩ := exists_fresh_append_of_run ho'
          rw [seedJunk, ProgComp.run_programAll] at ho'
          cases hins : ProgComp.installAll (seedEntries κ kin s (List.ofFn t)) L with
          | none =>
            rw [hins] at ho'
            exact absurd ((PMF.mem_support_pure_iff _ _).mp ho') (by simp)
          | some L₂ =>
            rw [hins] at ho'
            obtain ⟨-, -, rfl⟩ := ProgComp.fresh_of_installAll hins
            obtain ⟨-, hy2⟩ := Prod.mk.inj (Option.some.inj
              ((PMF.mem_support_pure_iff _ _).mp ho'))
            rw [hy2, List.keys_append, List.mem_append] at hx
            rcases hx with hx | hx
            · have hx' : x ∈ (seedEntries κ kin s (List.ofFn t)).keys := by
                simpa [List.keys] using hx
              obtain ⟨i, rfl⟩ := mem_keys_seedEntries hx'
              exact hs ⟨i, hxK⟩
            · exact hxL hx)
  rw [uniformSalt_eq nb expand A ok c μ hexp] at h2
  have hA' : ((piLaw c fun _ => seedDraw κ Sd nb μ).bind fun xs =>
      twoPhase pre (retryLoop ok c fun k => seedJunk kin (xs k) >>= fun _ =>
        saltRun expand A ((xs k).1, (xs k).2.2)) post).toOuterMeasure {none} ≤
      c * (((q₁ κ + (c - 1) * nb : ℕ) : ℝ≥0∞) * δ + δ₂) := by
    rw [seeded_programmed_eq kin nb expand A ok c μ hA hκ]
    exact toOuterMeasure_bind_le fun ωs _ => hfail ωs
  have hB' : (uniformSaltGame A ok c μ pre post).toOuterMeasure {none} ≤ 0 := by
    refine toOuterMeasure_bind_le fun ωs _ => ?_
    rw [twoPhase_none]
    refine (expect_mono fun y _ => ?_).trans_eq (expect_const _ _)
    refine (retryLoop_fail_prob_le ok 0 c _ (fun _ _ => True)
      (fun k L _ => ⟨?_, fun _ _ _ => trivial⟩) y.2 trivial).trans_eq (mul_zero _)
    rw [uniformTry, ProgComp.run]
    exact toOuterMeasure_bind_le fun S _ => (run_lift_fail _ L).le
  exact h1.trans (h2.mono (add_le_add (add_le_add hA' hB') le_rfl))

/-- The loop with uniform salts in each attempt draws the salts of all attempts before the loop:
the salts of an attempt that does not run are not used. -/
theorem run_retryLoop_uniformTry (ok : Out → Bool) :
    ∀ (c : ℕ) (A : Fin c → Sl → MultiOracleComp spec Out) (L : spec.Log),
      (retryLoop ok c fun k => uniformTry (A k)).run L =
        (uniform (Fin c → Sl)).bind fun S =>
          (retryLoop ok c fun k => ProgComp.lift (A k (S k))).run L
  | 0, _, L => by
    simp only [retryLoop, PMF.bind_const]
  | c + 1, A, L => by
    have hrun : (uniformTry (A 0)).run L =
        (uniform Sl).bind fun s => (ProgComp.lift (A 0 s)).run L := rfl
    rw [uniform_fin_succ, PMF.bind_bind]
    simp only [PMF.bind_map, Function.comp_def, retryLoop, Fin.cons_zero, Fin.cons_succ,
      ProgComp.run_bind]
    rw [hrun, PMF.bind_bind]
    refine congrArg _ (funext fun s => ?_)
    refine (congrArg _ (funext fun r => ?_)).trans (PMF.bind_comm _ _ _)
    cases r with
    | none => simp
    | some y =>
      simp only [ProgComp.andThen_some]
      by_cases hok : ok y.1
      · simp only [hok, ↓reduceIte, PMF.bind_const]
      · simp only [hok]
        exact run_retryLoop_uniformTry ok c _ y.2

/-- The game with uniform salts, with the salts of all attempts drawn before the loop. -/
theorem uniformSaltGame_eq (A : Ω → Sl → MultiOracleComp spec Out) (ok : Out → Bool) (c : ℕ)
    (μ : PMF Ω) (pre : MultiOracleComp spec Aux)
    (post : Option Out → Aux → MultiOracleComp spec β) :
    uniformSaltGame A ok c μ pre post =
      (piLaw c fun _ => μ).bind fun ωs => (uniform (Fin c → Sl)).bind fun S =>
        twoPhase pre (retryLoop ok c fun k => ProgComp.lift (A (ωs k) (S k))) post := by
  rw [uniformSaltGame]
  refine congrArg _ (funext fun ωs => ?_)
  exact twoPhase_eq_bind_of_run _ _ _ _ _ fun L => run_retryLoop_uniformTry ok c _ L

end SaltSeed

/-! ## Two seeds in one attempt -/

section TwoSeeds

variable {D E : Type} [Fintype D] [Nonempty D] [Fintype E] [Nonempty E]

/-- The inputs of the stream for a pair of seeds: block `i` under the first seed for the first
`nb₁` blocks, and the blocks under the second seed after them. Hinoki draws one seed for each
tree. -/
def twoSeedInput (nb₁ : ℕ) (s : D × D) (i : ℕ) : D × ℕ :=
  if i < nb₁ then (s.1, i) else (s.2, i - nb₁)

omit [Fintype D] [Nonempty D] in
/-- The inputs of two different seeds are distinct. -/
theorem twoSeedInput_injective {nb₁ : ℕ} {s : D × D} (h : s.2 ≠ s.1) :
    Function.Injective (twoSeedInput nb₁ s) := by
  intro i j hij
  simp only [twoSeedInput] at hij
  split_ifs at hij with hi hj hj
  · exact congrArg Prod.snd hij
  · exact absurd (congrArg Prod.fst hij).symm h
  · exact absurd (congrArg Prod.fst hij) h
  · have e : i - nb₁ = j - nb₁ := congrArg Prod.snd hij
    omega

/-- A uniform element is a given one with probability `1 / |D|`. -/
theorem uniform_eq_prob (d : D) :
    (uniform D).toOuterMeasure {a | a = d} = (Fintype.card D : ℝ≥0∞)⁻¹ := by
  rw [show {a | a = d} = ({d} : Set D) from rfl, PMF.toOuterMeasure_apply_singleton,
    uniform_apply]

/-- The first part of a uniform pair is a given element with probability `1 / |D|`. -/
theorem uniform_fst_eq_prob (d : D) :
    (uniform (D × E)).toOuterMeasure {s | s.1 = d} = (Fintype.card D : ℝ≥0∞)⁻¹ := by
  have h : ∀ (a : D) (b : E), ({s : D × E | s.1 = d}).indicator (fun _ => (1 : ℝ≥0∞)) (a, b) =
      ({a | a = d} : Set D).indicator (fun _ => 1) a := fun a b => rfl
  rw [uniform_prod, ← expect_indicator, expect_bind]
  simp only [expect_map, h, expect_const]
  rw [expect_indicator, uniform_eq_prob]

/-- The second part of a uniform pair is a given element with probability `1 / |E|`. -/
theorem uniform_snd_eq_prob (e : E) :
    (uniform (D × E)).toOuterMeasure {s | s.2 = e} = (Fintype.card E : ℝ≥0∞)⁻¹ := by
  have h : ∀ (a : D) (b : E), ({s : D × E | s.2 = e}).indicator (fun _ => (1 : ℝ≥0∞)) (a, b) =
      ({b | b = e} : Set E).indicator (fun _ => 1) b := fun a b => rfl
  rw [uniform_prod_swap, ← expect_indicator, expect_bind]
  simp only [expect_map, h, expect_const]
  rw [expect_indicator, uniform_eq_prob]

/-- Two uniform seeds are equal with probability `1 / |D|`. -/
theorem uniform_diag_prob :
    (uniform (D × D)).toOuterMeasure {s | s.2 = s.1} = (Fintype.card D : ℝ≥0∞)⁻¹ := by
  have h : ∀ a b : D, ({s : D × D | s.2 = s.1}).indicator (fun _ => (1 : ℝ≥0∞)) (a, b) =
      ({b | b = a} : Set D).indicator (fun _ => 1) b := fun a b => rfl
  rw [uniform_prod, ← expect_indicator, expect_bind]
  simp only [expect_map, h]
  simp only [expect_indicator, uniform_eq_prob, expect_const]

/-- A fixed input of the stream is an input of two uniform seeds with probability at most
`2 / |D|`: the `δ` of `seed_salts_error_bound`. -/
theorem twoSeedInput_hit_prob_le (nb₁ : ℕ) (t : D × ℕ) :
    (uniform (D × D)).toOuterMeasure {s | ∃ i, twoSeedInput nb₁ s i = t} ≤
      2 * (Fintype.card D : ℝ≥0∞)⁻¹ := by
  have hsub : {s : D × D | ∃ i, twoSeedInput nb₁ s i = t} ⊆
      {s | s.1 = t.1} ∪ {s | s.2 = t.1} := by
    rintro s ⟨i, hi⟩
    rw [twoSeedInput] at hi
    split_ifs at hi
    · exact Or.inl (congrArg Prod.fst hi)
    · exact Or.inr (congrArg Prod.fst hi)
  refine ((measure_mono hsub).trans (measure_union_le _ _)).trans_eq ?_
  rw [uniform_fst_eq_prob, uniform_snd_eq_prob, two_mul]

/-- The inputs of two uniform seeds repeat with probability at most `1 / |D|`: the `δ₂` of
`seed_salts_error_bound`. -/
theorem twoSeedInput_not_injective_prob_le (nb₁ : ℕ) :
    (uniform (D × D)).toOuterMeasure {s | ¬ Function.Injective (twoSeedInput nb₁ s)} ≤
      (Fintype.card D : ℝ≥0∞)⁻¹ := by
  refine (measure_mono fun s hs => ?_).trans_eq uniform_diag_prob
  by_contra h
  exact hs (twoSeedInput_injective h)

end TwoSeeds

end PQZcash.Hinoki.ZK
