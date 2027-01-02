module

public import PQZcash.Hinoki.ZK.FiatShamirOpen
public import PQZcash.Hinoki.ZK.LeavesPlain

@[expose] public section

/-!
# Fiat–Shamir with retries when the first tree has leaves without salts

Hinoki's first tree, of level 0, hashes each column without a salt (`HinokiL1`), and only its second
tree, of level 1, has salted leaves (`HinokiA1`, salts from a keyed stream). The first opening,
of the first tree, publishes columns and siblings and no salt. This file states the real game of a
prover with an early opening for such a format and takes the first steps of its analysis.

## The game

The format and the prover are those of `FiatShamirOpen.lean` (`FSFormat₃`, `FSProver₃`), with a
second encoding `leaf₀` of a column as an input of the leaf oracle, for the first tree. An attempt
runs as `LeavesOpen.lean`'s `honestTry₃` with no salted column in its first batch (`m₁ = 0` there):

* `plainChoose₁`: hash the columns of the first tree with `leaf₀`, as ordinary queries to the leaf
  oracle, and run the first stage of `fsOpenChoose₁` on their digests.
* the salted columns of the second tree are hashed with fresh salts, and `plainChoose₂` runs the
  second stage. The first opening reveals no salt, so its positions do not enter the salted
  machinery: it opens the empty set there.
* `plainChoose₃` runs the third stage with no revealed salt and opens the positions of the
  second tree that `F.opened` names.

`fsPlainRealGame` is the loop of `c` such attempts with independent states drawn from `μ`, in
the two-phase experiment. `plainOutput` publishes with no salt at a position of the first tree.

## The steps proved here

* `fsPlainHybrid` is one attempt with the salted leaves delayed and with every query to the
  transcript oracle or to the leaf oracle programmed. The only leaf queries of a delayed attempt
  are those of the first tree, so these become programmed entries.
* `fsPlainRealGame_hybrid_error_bound`: the real game and the loop of `fsPlainHybrid` are within
  the hiding term of the salted columns (`honestLoop₃_twoPhase_error_bound_of_asks`, with the first
  tree's queries counted as queries of the first stage) and `c * εB`, where `εB` bounds, on
  average over the state, the chance that an attempt fails to program (`PlainPassFail`).
* `expect_retryLoop_fail_le`: the failure of a loop whose attempts read independent states is
  bounded by the average failure of one attempt.
* `plainFormat F d₁` and `plainProver P d₁`: the format and the prover of `FiatShamirOpen.lean`
  with no salted column in the first tree, for fixed digests `d₁` of the plain columns.
  `plainChoose₂_eq`, `plainChoose₃_eq`: after the plain columns, the second and third stages of the
  real game are those of `plainProver P d₁`, so the later steps (`FiatShamirPlainRun.lean`) can
  reuse `FiatShamirOpen.lean` for each `d₁`.

## What later files do

`FiatShamirPlainForget.lean` has the simulator's game and the step from `fsPlainHybrid` to it:
the closed columns of the first tree are programmed in every attempt, also in the published one, and
are forgotten as junk whose inputs the observer cannot guess from the view; this is where the
guess bound of a closed column of level 0 enters (`PlainColumnGuess`). `PlainPassFail` is a
hypothesis here; `plainPassFail_of_split` (`FiatShamirPlainRun.lean`) splits it into its leaf part
`plainLeaves_fail_prob_le` and `PlainTreeFail`, which `FiatShamirPlainRoot.lean` derives from the
first root.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open MeasureTheory
open scoped ENNReal

universe uι ud

/-! ## A loop of attempts on independent states -/

section Mix

variable {ι : Type uι} {spec : OracleSpec.{uι, ud, 0} ι} [DecidableEq ι]
  [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)] {Ω Out : Type}

/-- **The failure of a loop on independent states.** Attempt `k` of the loop is `H (ωs k)`, and
the states are independent draws from `μ`. Let an invariant `I k` of the cache hold before
attempt `k`: it holds at the start, and every run of an attempt without failure takes `I k` to
`I (k + 1)`. If on a cache with its invariant one attempt fails with probability at most `b` on
average over its state, the loop fails with probability at most `c * b` on average over the
states. This is `retryLoop_fail_prob_le` for a bound that holds only on average: the cache
before an attempt does not depend on that attempt's state. -/
theorem expect_retryLoop_fail_le (ok : Out → Bool) (b : ℝ≥0∞) (μ : PMF Ω)
    (H : Ω → ProgComp spec Out) :
    ∀ (c : ℕ) (I : ℕ → spec.Log → Prop),
      (∀ (k : ℕ), k < c → ∀ L : spec.Log, I k L →
        (expect μ fun ω => ((H ω).run L).toOuterMeasure {none}) ≤ b ∧
        ∀ ω o L', some (o, L') ∈ ((H ω).run L).support → I (k + 1) L') →
      ∀ L, I 0 L → (expect (piLaw c fun _ => μ) fun ωs =>
        ((retryLoop ok c fun k => H (ωs k)).run L).toOuterMeasure {none}) ≤ c * b
  | 0, _, _, L, _ => by
    simp [retryLoop, ProgComp.run, piLaw]
  | c + 1, I, h, L, hL => by
    obtain ⟨hb, hI⟩ := h 0 (Nat.succ_pos c) L hL
    have ih := expect_retryLoop_fail_le ok b μ H c (fun j => I (j + 1))
      (fun k hk L' hI' => h (k + 1) (Nat.succ_lt_succ hk) L' hI')
    rw [expect_piLaw_succ]
    have hstep (ω : Ω) : (expect (piLaw c fun _ => μ) fun ωs =>
        ((retryLoop ok (c + 1) fun k => H ((Fin.cons ω ωs : Fin (c + 1) → Ω) k)).run
          L).toOuterMeasure {none}) ≤ ((H ω).run L).toOuterMeasure {none} + c * b := by
      simp only [retryLoop, Fin.cons_zero, Fin.cons_succ]
      simp only [ProgComp.run_bind, ← expect_indicator, expect_bind]
      rw [expect_comm]
      calc _ ≤ expect ((H ω).run L) fun r =>
            ({none} : Set (Option (Out × spec.Log))).indicator (fun _ => 1) r + c * b := by
            refine expect_mono fun r hr => ?_
            cases r with
            | none =>
              simp [expect_pure, expect_const]
            | some y =>
              obtain ⟨o, L'⟩ := y
              have hzero : ({none} : Set (Option (Out × spec.Log))).indicator
                  (fun _ => (1 : ℝ≥0∞)) (some (o, L')) = 0 :=
                Set.indicator_of_notMem (by simp) _
              rw [hzero, zero_add]
              by_cases hok : ok o
              · simp [hok, ProgComp.run, expect_pure]
              · simp only [hok, Bool.false_eq_true, ↓reduceIte, ProgComp.andThen_some]
                simp only [expect_indicator]
                exact ih L' (hI ω o L' hr)
        _ = _ := by rw [expect_add, expect_const, expect_indicator]
    calc _ ≤ expect μ fun ω => ((H ω).run L).toOuterMeasure {none} + c * b :=
          expect_mono fun ω _ => hstep ω
      _ ≤ b + c * b := by rw [expect_add, expect_const]; exact add_le_add hb le_rfl
      _ = ((c + 1 : ℕ) : ℝ≥0∞) * b := by push_cast; ring

end Mix

/-! ## The game -/

section Game

variable {ι : Type uι} {spec : OracleSpec.{uι, ud, 0} ι} {τ ℓ : ι}
  {Salt Row V Tr₁ Tr₂ R₁ R₂ Out : Type} {m₁ m₂ : ℕ}
  {F : FSFormat₃ spec τ ℓ Salt Row V Tr₁ Tr₂ R₁ R₂ Out m₁ m₂} {Ω : Type}

/-- The positions of the second tree in a set of positions of both trees, as positions of the
salted batch of `plainChoose₃`, which has no first batch. -/
def secondPositions (I : Finset (Fin (m₁ + m₂))) : Finset (Fin (0 + m₂)) :=
  Finset.univ.filter fun j => Fin.natAdd m₁ (Fin.cast (Nat.zero_add m₂) j) ∈ I

/-- The salts of both trees from those of the second tree: no salt at a position of the first
tree. -/
def plainSalts {α : Type} (σ : Fin (0 + m₂) → Option α) : Fin (m₁ + m₂) → Option α :=
  Fin.append (fun _ : Fin m₁ => none) fun j => σ (Fin.cast (Nat.zero_add m₂).symm j)

variable (leaf₀ : Row → spec.domain ℓ)

/-- The first stage of an attempt whose first tree has leaves without salts: hash its columns with
`leaf₀`, as queries to the leaf oracle, then run the first stage of `fsOpenChoose₁` on their
digests. As a stage of `honestTry₃` it has no salted columns before it. -/
def plainChoose₁ (P : FSProver₃ F Ω) (S : OpenRules Ω (spec.range τ)) (ω : Ω) :
    Choose₁ spec ℓ Row (Tr₁ × List (spec.range τ)) 0 m₂ :=
  fun _ => askAll ℓ m₁ (fun j => leaf₀ (P.rows₁ ω j)) >>= fsOpenChoose₁ P S ω

/-- The second stage: `fsOpenChoose₂`. The first opening reveals no salt, so as a stage of
`honestTry₃` it opens no salted column. -/
def plainChoose₂ (P : FSProver₃ F Ω) (S : OpenRules Ω (spec.range τ)) (ω : Ω) :
    Choose₂ spec ℓ (Tr₁ × List (spec.range τ))
      ((Tr₁ × Tr₂) × List (spec.range τ) × List (spec.range τ)) 0 m₂ :=
  fun d₂ a => fsOpenChoose₂ P S ω d₂ a >>= fun r => .pure (r.map fun Ia => (∅, Ia.2))

/-- The third stage: `fsOpenChoose₃` with no revealed salt. It opens the positions of the
second tree that the last opening names. -/
def plainChoose₃ (P : FSProver₃ F Ω) (S : OpenRules Ω (spec.range τ)) (good : V → Bool)
    (ω : Ω) :
    Choose₃ spec Salt ((Tr₁ × Tr₂) × List (spec.range τ) × List (spec.range τ))
      ((Tr₁ × Tr₂) × V) (0 + m₂) :=
  fun _ a => fsOpenChoose₃ P S good ω (fun _ => none) a >>= fun r =>
    .pure (r.map fun Im => (secondPositions Im.1, Im.2))

variable (F) in
/-- The proof that the observer gets: `F.publish` with the salts of the second tree and none at
the first. -/
def plainOutput (out : LeafOut spec ℓ Salt ((Tr₁ × Tr₂) × V) (0 + m₂)) : Out :=
  F.publish out.2.2.1.1.1 out.2.2.1.1.2 out.2.2.1.2 (plainSalts out.2.2.2)

variable [Fintype Salt] [Nonempty Salt] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)] [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)]
  {Aux β : Type}

/-- **The real game with retries when the first tree has leaves without salts.** The first
phase of the observer runs. Then the prover makes up to `c` honest attempts, each with an
independent state from `μ` and independent salts for the second tree, on the one cache. An
attempt hashes the columns of the first tree with `leaf₀`, runs the first stage, hashes the salted
columns of the second tree, runs the second stage and the third, and publishes if its view passes
`good`. The observer gets the proof of the first attempt that passes, or `none`, and goes on with
the same oracles. -/
noncomputable def fsPlainRealGame (P : FSProver₃ F Ω) (S : OpenRules Ω (spec.range τ)) (c : ℕ)
    (μ : PMF Ω) (good : V → Bool) (pre : MultiOracleComp spec Aux)
    (post : Option Out → Aux → MultiOracleComp spec β) : PMF (Option β) :=
  (piLaw c fun _ => μ).bind fun ωs => (uniform (Fin c → Fin (0 + m₂) → Salt)).bind fun Sl =>
    twoPhase pre
      (ProgComp.lift (honestLoop₃ F.enc c (fun _ => Fin.elim0)
        (fun k => plainChoose₁ leaf₀ P S (ωs k)) (fun k => plainChoose₂ P S (ωs k))
        (fun k => plainChoose₃ P S good (ωs k)) Sl))
      fun o aux => post (o.map (plainOutput F)) aux

/-- One attempt with the salted leaves delayed and every query to the transcript oracle or to
the leaf oracle programmed. A delayed attempt asks the leaf oracle only at the columns of the first
tree, so those become programmed entries with uniform digests. -/
def fsPlainHybrid (P : FSProver₃ F Ω) (S : OpenRules Ω (spec.range τ)) (good : V → Bool)
    (ω : Ω) : ProgComp spec (Option (LeafOut spec ℓ Salt ((Tr₁ × Tr₂) × V) (0 + m₂))) :=
  (delayedTry₃ F.enc Fin.elim0 (plainChoose₁ leaf₀ P S ω) (plainChoose₂ P S ω)
    (plainChoose₃ P S good ω)).programQueries fun j => j = τ ∨ j = ℓ

/-- The attempts of the programmed loop rarely fail to program, on average over the state: on a
cache within the budget `q`, `fsPlainHybrid` fails with probability at most `ε` on average over a
state from `μ`. This is an input of `fsPlainRealGame_hybrid_error_bound`. A failure is a
transcript input that the cache holds, a column of the first tree whose leaf input the cache holds
or that another column of the attempt shares (`plainLeaves_fail_prob_le`), or a salted column of an
opening that the cache holds. -/
def PlainPassFail (P : FSProver₃ F Ω) (S : OpenRules Ω (spec.range τ)) (good : V → Bool)
    (μ : PMF Ω) (q : ι → ℕ) (ε : ℝ≥0∞) : Prop :=
  ∀ L : spec.Log, (∀ j, L.count j ≤ q j) →
    (expect μ fun ω => ((fsPlainHybrid leaf₀ P S good ω).run L).toOuterMeasure {none}) ≤ ε

omit [Fintype Salt] [Nonempty Salt] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)] [∀ i, DecidableEq (spec.domain i)] in
/-- The first stage asks the leaf oracle at the `m₁` columns of the first tree, what the first tree
asks, and the transcript oracle `N₁` times. -/
theorem plainChoose₁_queryBound (P : FSProver₃ F Ω) (S : OpenRules Ω (spec.range τ)) (ω : Ω)
    {qT₁ : ι → ℕ} (hT₁ : ∀ d, (F.tree₁ d).QueryBound qT₁) (d : Fin 0 → spec.range ℓ) :
    (plainChoose₁ leaf₀ P S ω d).QueryBound
      fun j => Function.update (fun _ => 0) ℓ m₁ j +
        (qT₁ j + (Function.update (fun _ => 0) τ S.N₁ j + 0)) :=
  (askAll_queryBound ℓ m₁ _).bind fun d₁ => fsOpenChoose₁_queryBound P S ω hT₁ d₁

omit [Fintype Salt] [Nonempty Salt] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)] [∀ i, DecidableEq (spec.domain i)] in
/-- The second stage asks what the second tree asks and the transcript oracle `N₂` times. -/
theorem plainChoose₂_queryBound (P : FSProver₃ F Ω) (S : OpenRules Ω (spec.range τ)) (ω : Ω)
    {qT₂ : ι → ℕ} (hT₂ : ∀ d, (F.tree₂ d).QueryBound qT₂) (d : Fin m₂ → spec.range ℓ)
    (a : Tr₁ × List (spec.range τ)) :
    (plainChoose₂ P S ω d a).QueryBound
      fun j => qT₂ j + (Function.update (fun _ => 0) τ S.N₂ j + 0) + 0 :=
  (fsOpenChoose₂_queryBound P S ω hT₂ d a).bind fun _ => .pure _ fun _ => 0

omit [Fintype Salt] [Nonempty Salt] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)] [∀ i, DecidableEq (spec.domain i)] in
/-- The third stage asks the transcript oracle `N₃` times and no other oracle. -/
theorem plainChoose₃_queryBound (P : FSProver₃ F Ω) (S : OpenRules Ω (spec.range τ))
    (good : V → Bool) (ω : Ω) (σ : Fin (0 + m₂) → Option Salt)
    (a : (Tr₁ × Tr₂) × List (spec.range τ) × List (spec.range τ)) :
    (plainChoose₃ P S good ω σ a).QueryBound
      fun j => Function.update (fun _ => 0) τ S.N₃ j + 0 + 0 :=
  (fsOpenChoose₃_queryBound P S good ω _ a).bind fun _ => .pure _ fun _ => 0

/-- **The real game is the loop of programmed attempts, when the first tree has no salts.** The
real game with retries and the loop of `fsPlainHybrid` on independent states are within

`(c * m₂ * (q₁ ℓ + q₃ ℓ) + C(c * m₂, 2) + C(c, 2) * m₂ ^ 2 + c * c * m₂ * (m₁ + qT₁ ℓ + qT₂ ℓ))
  / |Salt| + c * εB`.

The first part hides the salted columns of the second tree
(`honestLoop₃_twoPhase_error_bound_of_asks`, with the columns of the first tree as leaf queries of
the first stage). Then the transcript queries and the leaf queries of the first tree are programmed
(`programQueries_error_bound`); that step costs the chance that the programmed loop fails, at most
`c * εB` by `PlainPassFail` within the budget of the last attempt and `expect_retryLoop_fail_le`.
`hfoot` bounds what one attempt adds to the cache. Only the salted encoding `F.enc` must be
injective in the salt; `leaf₀` has no salt. -/
theorem fsPlainRealGame_hybrid_error_bound (P : FSProver₃ F Ω) (S : OpenRules Ω (spec.range τ))
    (c : ℕ) (μ : PMF Ω) (good : V → Bool)
    (henc : ∀ row, Function.Injective fun a => F.enc a row) (hτℓ : τ ≠ ℓ) {qT₁ qT₂ : ι → ℕ}
    (hT₁ : ∀ d, (F.tree₁ d).QueryBound qT₁) (hT₂ : ∀ d, (F.tree₂ d).QueryBound qT₂)
    {q₁ q₃ foot : ι → ℕ} {εB : ℝ≥0∞}
    (hfoot : ∀ ω L o L', some (o, L') ∈ ((fsPlainHybrid leaf₀ P S good ω).run L).support →
      ∀ j, L'.count j ≤ L.count j + foot j)
    (hprog : PlainPassFail leaf₀ P S good μ (fun j => q₁ j + (c - 1) * foot j) εB)
    {pre : MultiOracleComp spec Aux} {post : Option Out → Aux → MultiOracleComp spec β}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃) :
    EventClose (fsPlainRealGame leaf₀ P S c μ good pre post)
      ((piLaw c fun _ => μ).bind fun ωs =>
        twoPhase pre (retryLoop Option.isSome c fun k => fsPlainHybrid leaf₀ P S good (ωs k))
          fun r aux => post (r.join.map (plainOutput F)) aux)
      (((c * m₂ * (q₁ ℓ + q₃ ℓ) + (c * m₂).choose 2 + c.choose 2 * (m₂ * m₂) +
          c * c * m₂ * (m₁ + qT₁ ℓ + qT₂ ℓ) : ℕ) : ℝ≥0∞) / Fintype.card Salt + c * εB) := by
  -- For fixed states: delayed salted leaves, then programmed answers.
  have hω (ωs : Fin c → Ω) :
      EventClose
        ((uniform (Fin c → Fin (0 + m₂) → Salt)).bind fun Sl =>
          twoPhase pre
            (ProgComp.lift (honestLoop₃ F.enc c (fun _ => Fin.elim0)
              (fun k => plainChoose₁ leaf₀ P S (ωs k)) (fun k => plainChoose₂ P S (ωs k))
              (fun k => plainChoose₃ P S good (ωs k)) Sl))
            fun o aux => post (o.map (plainOutput F)) aux)
        (twoPhase pre (retryLoop Option.isSome c fun k => fsPlainHybrid leaf₀ P S good (ωs k))
          fun r aux => post (r.join.map (plainOutput F)) aux)
        (((c * m₂ * (q₁ ℓ + q₃ ℓ) + (c * m₂).choose 2 + c.choose 2 * (m₂ * m₂) +
            c * c * m₂ * (m₁ + qT₁ ℓ + qT₂ ℓ) : ℕ) : ℝ≥0∞) / Fintype.card Salt +
          (twoPhase pre (retryLoop Option.isSome c fun k => fsPlainHybrid leaf₀ P S good (ωs k))
            fun r aux => post (r.join.map (plainOutput F)) aux).toOuterMeasure {none}) := by
    have hL := honestLoop₃_twoPhase_error_bound_of_asks F.enc henc c (fun _ => Fin.elim0)
      (fun k => plainChoose₁ leaf₀ P S (ωs k)) (fun k => plainChoose₂ P S (ωs k))
      (fun k => plainChoose₃ P S good (ωs k))
      (fun k d => plainChoose₁_queryBound leaf₀ P S (ωs k) hT₁ d)
      (fun k d a => plainChoose₂_queryBound P S (ωs k) hT₂ d a)
      (fun k σ a => plainChoose₃_queryBound P S good (ωs k) σ a) hpre
      (post := fun o aux => post (o.map (plainOutput F)) aux) (fun o aux => hpost _ aux)
    rw [delayedLoop₃, twoPhase_map] at hL
    have h₂ := programQueries_error_bound (fun j => j = τ ∨ j = ℓ) pre
      (retryLoop Option.isSome c fun k =>
        delayedTry₃ F.enc Fin.elim0 (plainChoose₁ leaf₀ P S (ωs k))
          (plainChoose₂ P S (ωs k)) (plainChoose₃ P S good (ωs k)))
      (fun r aux => post (r.join.map (plainOutput F)) aux)
    rw [programQueries_retryLoop] at h₂
    refine (hL.trans h₂).mono (le_of_eq ?_)
    congr 1
    congr 2
    simp only [Function.update_self, Function.update_of_ne hτℓ.symm, Nat.zero_add]
    ring
  -- Average over the states: the failure of the programmed loop is at most `c * εB`.
  have h := eventClose_bind (piLaw c fun _ => μ) _ fun ωs _ => hω ωs
  refine h.mono ?_
  change expect (piLaw c fun _ => μ) _ ≤ _
  rw [expect_add, expect_const]
  refine add_le_add le_rfl ?_
  simp only [twoPhase_none]
  rw [expect_comm]
  refine (expect_mono fun y hy => ?_).trans_eq (expect_const _ _)
  obtain ⟨new, hnew, hcount⟩ := exists_append_of_mem_support hpre hy
  refine expect_retryLoop_fail_le Option.isSome εB μ (fsPlainHybrid leaf₀ P S good) c
    (fun k L => ∀ j, L.count j ≤ q₁ j + k * foot j) (fun k hk L hI => ⟨?_, ?_⟩) y.2 ?_
  · exact hprog L fun j => (hI j).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
  · intro ω o L' ho j
    have h₁ := hfoot ω L o L' ho j
    have h₂ := hI j
    rw [Nat.add_mul, one_mul]
    omega
  · intro j
    rw [hnew, List.append_nil, zero_mul, add_zero]
    exact hcount j

end Game

/-! ## The format with the digests of the first tree fixed -/

section Fixed

variable {ι : Type uι} {spec : OracleSpec.{uι, ud, 0} ι} {τ ℓ : ι}
  {Salt Row V Tr₁ Tr₂ R₁ R₂ Out : Type} {m₁ m₂ : ℕ}
  {F : FSFormat₃ spec τ ℓ Salt Row V Tr₁ Tr₂ R₁ R₂ Out m₁ m₂} {Ω : Type}

/-- Bind is associative for computations with oracle access. `plainChoose₂_eq` and
`plainChoose₃_eq` reassociate the stages with it. -/
theorem multiOracleComp_bind_assoc {α β γ : Type} (A : MultiOracleComp spec α)
    (f : α → MultiOracleComp spec β) (g : β → MultiOracleComp spec γ) :
    A >>= f >>= g = A >>= fun a => f a >>= g := by
  induction A with
  | pure a => rfl
  | query i t k ih => exact congrArg (MultiOracleComp.query i t) (funext ih)

variable (F) in
/-- The format of the salted machinery for an attempt whose plain columns of the first tree have
the digests `d₁`. It has no salted column of the first tree (`m₁ = 0`): its first tree is
`F.tree₁ d₁`, its first opening is empty, its last opening is the part of `F.opened` in the second
tree, and it reveals no salt of the first tree to the third stage or the proof. Each attempt of
`fsPlainRealGame` runs, after hashing its plain columns to `d₁`, as an attempt of this format. -/
def plainFormat (d₁ : Fin m₁ → spec.range ℓ) :
    FSFormat₃ spec τ ℓ Salt Row V Tr₁ Tr₂ R₁ R₂ Out 0 m₂ where
  enc := F.enc
  tree₁ _ := F.tree₁ d₁
  tree₂ := F.tree₂
  root₁ := F.root₁
  root₂ := F.root₂
  inputs₁ := F.inputs₁
  inputs₂ := F.inputs₂
  coins₁ := F.coins₁
  coins₂ := F.coins₂
  opened v := secondPositions (F.opened v)
  openedRow v j h :=
    F.openedRow v (Fin.natAdd m₁ (Fin.cast (Nat.zero_add m₂) j)) (Finset.mem_filter.mp h).2
  publish t₁ t₂ v σ := F.publish t₁ t₂ v (plainSalts σ)
  opened₁ _ := ∅
  openedRow₁ _ j h := absurd h (Finset.notMem_empty j)
  inputs₃ t₁ t₂ _ v := F.inputs₃ t₁ t₂ (fun _ => none) v
  coins₃ := F.coins₃

/-- The prover of `plainFormat F d₁`: that of `F`, with no salted column in the first tree and no
revealed salt in the third stage. -/
def plainProver (P : FSProver₃ F Ω) (d₁ : Fin m₁ → spec.range ℓ) :
    FSProver₃ (plainFormat F d₁) Ω where
  rows₁ _ := Fin.elim0
  rows₂ := P.rows₂
  next₁ := P.next₁
  next₂ := P.next₂
  next₃ ω t₁ t₂ _ := P.next₃ ω t₁ t₂ fun _ => none
  view := P.view
  coins₁_view := P.coins₁_view
  coins₂_view := P.coins₂_view
  coins₃_view := P.coins₃_view
  inputs₁_view := P.inputs₁_view
  inputs₂_view := P.inputs₂_view
  inputs₃_view ω t₁ t₂ _ b₁ b₂ b₃ := P.inputs₃_view ω t₁ t₂ (fun _ => none) b₁ b₂ b₃
  opened₁_view _ _ _ _ := rfl
  openedRow₁_view _ _ _ _ j h := absurd h (Finset.notMem_empty j)
  openedRow_view ω b₁ b₂ b₃ j h := by
    change F.openedRow _ _ _ = _
    rw [P.openedRow_view, Fin.append_right, Fin.elim0_append]
    rfl

/-- The second stage of `fsPlainRealGame` is that of `plainProver`, for every `d₁`. -/
theorem plainChoose₂_eq (P : FSProver₃ F Ω) (S : OpenRules Ω (spec.range τ)) (ω : Ω)
    (d₁ : Fin m₁ → spec.range ℓ) :
    plainChoose₂ P S ω = fsOpenChoose₂ (plainProver P d₁) S ω := by
  funext d₂ a
  simp only [plainChoose₂, fsOpenChoose₂, multiOracleComp_bind_assoc]
  refine congrArg _ (funext fun t₂ => congrArg _ (funext fun b₂ => ?_))
  change MultiOracleComp.pure _ = _
  split <;> rfl

/-- The third stage of `fsPlainRealGame` is that of `plainProver`, for every `d₁`. -/
theorem plainChoose₃_eq (P : FSProver₃ F Ω) (S : OpenRules Ω (spec.range τ)) (good : V → Bool)
    (ω : Ω) (d₁ : Fin m₁ → spec.range ℓ) :
    plainChoose₃ P S good ω = fsOpenChoose₃ (plainProver P d₁) S good ω := by
  funext σ a
  simp only [plainChoose₃, fsOpenChoose₃, multiOracleComp_bind_assoc]
  refine congrArg _ (funext fun b₃ => ?_)
  change MultiOracleComp.pure _ = _
  by_cases hg : good (P.view ω a.2.1 a.2.2 b₃) = true
  · simp [hg, plainProver, plainFormat]
  · simp [hg, plainProver, plainFormat]

end Fixed

end PQZcash.Hinoki.ZK
