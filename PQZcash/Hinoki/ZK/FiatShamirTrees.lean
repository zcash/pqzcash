module

public import PQZcash.Hinoki.ZK.LeavesTrees
public import PQZcash.Hinoki.ZK.ForgetLoop
public import PQZcash.Hinoki.ZK.FiatShamirHalt

@[expose] public section

/-!
# One attempt with two commitment trees

Hinoki commits twice: to the columns of the first tree, and, after some rounds, to the columns of a
second tree that depend on the challenges of those rounds. This file has the format of a proof with
two trees and the programmed part of an attempt. `FiatShamirOpen.lean` extends it to a prover that
opens the first tree before its last rounds, and has the retry theorem.

## The model

* `FSFormat₂` has two trees with their roots, the transcript inputs of the rounds before the second
  commitment (`inputs₁`, which read the first root) and after it (`inputs₂`, which read both roots),
  and the opened positions among the `m₁ + m₂` columns of both trees.
* `treeStage` is one stage of the programmed attempt: draw the leaf digests, hash the tree, and
  program the transcript inputs of the stage. `run_treeStage` is its law.
* `fsPass₂` programs a view that passes, `fsJunk₂` is what a failed attempt leaves, and `fsStopSim₂`
  is the attempt that is one or the other.

## What is proved

* `Footprint` bounds the entries that a computation adds for each oracle. `fsFootprint₂` is the
  count of one attempt.
* `treeStage_fail_le_of_cont`, `treeStage_take_fail_le`: the failure of a stage at a programming
  step, for all of its entries and for a prefix of them.
* `treeStage_junkHit_le`: the probability that a fixed cache holds an entry of a stage, from
  `StageGuess`.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open MeasureTheory
open scoped ENNReal

universe uι ud

/-! ## What a computation adds to the cache -/

section Footprint

variable {ι : Type uι} {spec : OracleSpec.{uι, ud, 0} ι} [DecidableEq ι]
  [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)] [∀ i, Nonempty (spec.range i)]
  {α β : Type}

/-- Returning a value adds nothing. -/
theorem Footprint.pure (a : α) : Footprint (ProgComp.pure a : ProgComp spec α) fun _ => 0 := by
  intro L L' a' h j
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj ((PMF.mem_support_pure_iff _ _).mp h))
  exact le_rfl

/-- A larger bound is a bound. -/
theorem Footprint.mono {A : ProgComp spec α} {q q' : ι → ℕ} (h : Footprint A q)
    (hq : ∀ j, q j ≤ q' j) : Footprint A q' :=
  fun L L' a ha j => (h L L' a ha j).trans (Nat.add_le_add_left (hq j) _)

/-- Two computations in sequence add what each adds. -/
theorem Footprint.bind {A : ProgComp spec α} {f : α → ProgComp spec β} {q₁ q₂ : ι → ℕ}
    (hA : Footprint A q₁) (hf : ∀ a, Footprint (f a) q₂) :
    Footprint (A >>= f) fun j => q₁ j + q₂ j := by
  intro L L' b h j
  obtain ⟨a, L₁, h₁, h₂⟩ := ProgComp.mem_support_run_bind h
  have := hA L L₁ a h₁ j
  have := hf a L₁ L' b h₂ j
  change _ ≤ _ + (q₁ j + q₂ j)
  omega

/-- A computation that only queries adds at most its queries. -/
theorem Footprint.lift {A : MultiOracleComp spec α} {q : ι → ℕ} (h : A.QueryBound q) :
    Footprint (ProgComp.lift A) q :=
  fun _ _ _ ha j => lift_count_le h ha j

/-- A draw adds nothing. -/
theorem Footprint.draw {γ : Type} [Fintype γ] [Nonempty γ] {k : γ → ProgComp spec α}
    {q : ι → ℕ} (h : ∀ x, Footprint (k x) q) : Footprint (ProgComp.draw γ k) q := by
  intro L L' a ha j
  rw [ProgComp.run] at ha
  obtain ⟨x, -, ha⟩ := (PMF.mem_support_bind_iff _ _ _).mp ha
  exact h x L L' a ha j

/-- Programming a list of entries adds them. -/
theorem Footprint.programAll {E : spec.Log} {k : ProgComp spec α} {e q : ι → ℕ}
    (hE : ∀ j, E.count j ≤ e j) (hk : Footprint k q) :
    Footprint (ProgComp.programAll E k) fun j => e j + q j := by
  intro L L' a ha j
  rw [ProgComp.run_programAll] at ha
  cases h₂ : ProgComp.installAll E L with
  | none =>
    rw [h₂] at ha
    exact absurd ((PMF.mem_support_pure_iff _ _).mp ha) (by simp)
  | some L₂ =>
    rw [h₂] at ha
    obtain ⟨-, -, rfl⟩ := ProgComp.fresh_of_installAll h₂
    have := hk _ L' a ha j
    rw [count_append, count_reverse] at this
    have := hE j
    change _ ≤ _ + (e j + q j)
    omega

omit [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)] in
/-- A prefix of a list of entries has no more entries of an oracle. -/
theorem count_take_le (E : spec.Log) (s : ℕ) (j : ι) :
    OracleSpec.Log.count (E.take s) j ≤ E.count j := by
  rw [OracleSpec.Log.count, OracleSpec.Log.count]
  exact (List.take_sublist s E).countP_le

end Footprint

/-! ## One stage: digests, a tree, and programmed entries -/

section Stage

variable {ι : Type uι} {spec : OracleSpec.{uι, ud, 0} ι} {ℓ : ι} {Tr α β : Type} {m : ℕ}
  [∀ i, Fintype (spec.range i)] [∀ i, Nonempty (spec.range i)]

/-- One stage of an attempt with delayed leaves and programmed challenges: draw the leaf digests,
hash the tree, program the entries `E` that the tree determines, and continue. -/
def treeStage (ℓ : ι) (tree : (Fin m → spec.range ℓ) → MultiOracleComp spec Tr)
    (E : Tr → spec.Log) (k : (Fin m → spec.range ℓ) → Tr → ProgComp spec α) : ProgComp spec α :=
  .draw (Fin m → spec.range ℓ) fun d =>
    ProgComp.lift (tree d) >>= fun t => ProgComp.programAll (E t) (k d t)

/-- A continuation after a stage moves inside. -/
theorem treeStage_bind (tree : (Fin m → spec.range ℓ) → MultiOracleComp spec Tr) (E : Tr → spec.Log)
    (k : (Fin m → spec.range ℓ) → Tr → ProgComp spec α) (f : α → ProgComp spec β) :
    treeStage ℓ tree E k >>= f = treeStage ℓ tree E fun d t => k d t >>= f := by
  change ProgComp.draw _ (fun d => (ProgComp.lift (tree d) >>= _) >>= f) = _
  refine congrArg _ (funext fun d => ?_)
  rw [ProgComp.bind_assoc]
  refine congrArg _ (funext fun t => ?_)
  exact ProgComp.programAll_bind _ _ _

variable [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)]

/-- A stage on a cache: draw the digests, hash the tree, install the entries or fail, and
continue. -/
theorem run_treeStage (tree : (Fin m → spec.range ℓ) → MultiOracleComp spec Tr)
    (E : Tr → spec.Log) (k : (Fin m → spec.range ℓ) → Tr → ProgComp spec α) (L : spec.Log) :
    (treeStage ℓ tree E k).run L =
      (uniform (Fin m → spec.range ℓ)).bind fun d => ((tree d).runRandom L).bind fun z =>
        (ProgComp.installAll (E z.1) z.2).elim (PMF.pure none) fun L₂ => (k d z.1).run L₂ := by
  rw [treeStage, ProgComp.run]
  refine congrArg _ (funext fun d => ?_)
  rw [ProgComp.run_lift_bind]
  refine congrArg _ (funext fun z => ?_)
  rw [ProgComp.run_programAll]
  cases ProgComp.installAll (E z.1) z.2 <;> rfl

/-- A stage adds the queries of its tree, its entries, and what its continuation adds. -/
theorem Footprint.treeStage {tree : (Fin m → spec.range ℓ) → MultiOracleComp spec Tr}
    {E : Tr → spec.Log} {k : (Fin m → spec.range ℓ) → Tr → ProgComp spec α} {qT e q : ι → ℕ}
    (hT : ∀ d, (tree d).QueryBound qT) (hE : ∀ t j, (E t).count j ≤ e j)
    (hk : ∀ d t, Footprint (k d t) q) :
    Footprint (treeStage ℓ tree E k) fun j => qT j + (e j + q j) :=
  Footprint.draw fun d => (Footprint.lift (hT d)).bind fun t =>
    Footprint.programAll (hE t) (hk d t)

end Stage

/-! ## The format and the prover -/

/-- The format of a Fiat–Shamir compilation with two commitment trees. `V` is the view of the
interactive protocol: the prover's messages, the verifier's coins, and the opened columns of both
trees. The second tree is committed after the first rounds, so the transcript inputs of the
first rounds read the first root only. -/
structure FSFormat₂ {ι : Type uι} (spec : OracleSpec.{uι, ud, 0} ι) (τ ℓ : ι)
    (Salt Row V Tr₁ Tr₂ R₁ R₂ Out : Type) (m₁ m₂ : ℕ) where
  /-- The input of the leaf oracle `ℓ` for a salt and a column, for both trees. -/
  enc : Salt → Row → spec.domain ℓ
  /-- Hash the `m₁` leaf digests of the first tree. -/
  tree₁ : (Fin m₁ → spec.range ℓ) → MultiOracleComp spec Tr₁
  /-- Hash the `m₂` leaf digests of the second tree. -/
  tree₂ : (Fin m₂ → spec.range ℓ) → MultiOracleComp spec Tr₂
  /-- The root of a first tree. -/
  root₁ : Tr₁ → R₁
  /-- The root of a second tree. -/
  root₂ : Tr₂ → R₂
  /-- The inputs of the transcript oracle `τ` for the rounds before the second commitment. -/
  inputs₁ : R₁ → V → List (spec.domain τ)
  /-- The inputs of the transcript oracle for the rounds after the second commitment. -/
  inputs₂ : R₁ → R₂ → V → List (spec.domain τ)
  /-- The verifier's coins before the second commitment: one answer block for each round. -/
  coins₁ : V → List (spec.range τ)
  /-- The verifier's coins after the second commitment. -/
  coins₂ : V → List (spec.range τ)
  /-- The opened positions of a view, among the columns of the first tree and then of the second. -/
  opened : V → Finset (Fin (m₁ + m₂))
  /-- The columns of a view, at opened positions only. -/
  openedRow : (v : V) → (j : Fin (m₁ + m₂)) → j ∈ opened v → Row
  /-- The published proof: from the two trees, the view and the salts of the opened positions. -/
  publish : Tr₁ → Tr₂ → V → (Fin (m₁ + m₂) → Option Salt) → Out

variable {ι : Type uι} {spec : OracleSpec.{uι, ud, 0} ι} {τ ℓ : ι}
  {Salt Row V Tr₁ Tr₂ R₁ R₂ Out : Type} {m₁ m₂ : ℕ}

variable {F : FSFormat₂ spec τ ℓ Salt Row V Tr₁ Tr₂ R₁ R₂ Out m₁ m₂} {Ω : Type}

/-- The proof that the observer gets, from what a successful attempt returns. -/
def FSFormat₂.output (F : FSFormat₂ spec τ ℓ Salt Row V Tr₁ Tr₂ R₁ R₂ Out m₁ m₂)
    (out : LeafOut spec ℓ Salt ((Tr₁ × Tr₂) × V) (m₁ + m₂)) : Out :=
  F.publish out.2.2.1.1.1 out.2.2.1.1.2 out.2.2.1.2 out.2.2.2

/-- The transcript entries of the first stage of a view, for a first tree. -/
def FSFormat₂.tape₁ (F : FSFormat₂ spec τ ℓ Salt Row V Tr₁ Tr₂ R₁ R₂ Out m₁ m₂) (v : V)
    (t₁ : Tr₁) : spec.Log :=
  tapeEntries τ (F.inputs₁ (F.root₁ t₁) v) (F.coins₁ v)

/-- The transcript entries of the second stage of a view, for both trees. -/
def FSFormat₂.tape₂ (F : FSFormat₂ spec τ ℓ Salt Row V Tr₁ Tr₂ R₁ R₂ Out m₁ m₂) (v : V)
    (t₁ : Tr₁) (t₂ : Tr₂) : spec.Log :=
  tapeEntries τ (F.inputs₂ (F.root₁ t₁) (F.root₂ t₂) v) (F.coins₂ v)

variable [Fintype Salt] [Nonempty Salt] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)]

variable (F) in
/-- The attempt of the simulator on a view, with its proof as the result: for each tree in turn,
draw the digests, hash the tree and program the transcript inputs of its stage. Then open. -/
def fsPass₂ (v : V) : ProgComp spec (LeafOut spec ℓ Salt ((Tr₁ × Tr₂) × V) (m₁ + m₂)) :=
  treeStage ℓ F.tree₁ (F.tape₁ v) fun d₁ t₁ =>
    treeStage ℓ F.tree₂ (F.tape₂ v t₁) fun d₂ t₂ =>
      delayedOpen F.enc (Fin.append d₁ d₂) (F.opened v) (F.openedRow v) >>= fun salts =>
        .pure (Fin.append d₁ d₂, F.opened v, ((t₁, t₂), v), salts)

variable (F) in
/-- What a discarded attempt with delayed leaves and programmed challenges leaves in the cache,
for the view `v` and the place `st` where it stopped. After a stop in the first stage: the first
tree and the first `s` transcript entries. After the second commitment: the first tree, the
transcript entries of the first stage, the second tree, and the first `s` transcript entries of
the second stage. -/
def fsJunk₂ (st : ℕ ⊕ ℕ) (v : V) : ProgComp spec Unit :=
  match st with
  | .inl s => treeStage ℓ F.tree₁ (fun t₁ => (F.tape₁ v t₁).take s) fun _ _ => .pure ()
  | .inr s => treeStage ℓ F.tree₁ (F.tape₁ v) fun _ t₁ =>
      treeStage ℓ F.tree₂ (fun t₂ => (F.tape₂ v t₁ t₂).take s) fun _ _ => .pure ()

variable (F) in
/-- One attempt on a view, for a prover that stops at `st`: `fsPass₂` on a view that passes, and
`fsJunk₂` with no proof on a view that fails. -/
def fsStopSim₂ (good : V → Bool) (st : ℕ ⊕ ℕ) (v : V) :
    ProgComp spec (Option (LeafOut spec ℓ Salt ((Tr₁ × Tr₂) × V) (m₁ + m₂))) :=
  stopAttempt (fsJunk₂ F st v) (fsPass₂ F v) (good v)

/-- What one attempt adds to the cache at most: the queries of both trees, `n₁ + n₂` transcript
entries, and `m₁ + m₂` leaf entries. -/
def fsFootprint₂ (qT₁ qT₂ : ι → ℕ) (τ ℓ : ι) (m₁ m₂ n₁ n₂ : ℕ) [DecidableEq ι] (j : ι) : ℕ :=
  qT₁ j + qT₂ j + (if j = τ then n₁ + n₂ else 0) + (if j = ℓ then m₁ + m₂ else 0)

/-! ## What the attempts add to the cache -/

section Count

variable [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)]

omit [Fintype Salt] [Nonempty Salt] in
/-- The entries of a discarded attempt are at most `fsFootprint₂` many. -/
theorem fsJunk₂_footprint {qT₁ qT₂ : ι → ℕ} (hT₁ : ∀ d, (F.tree₁ d).QueryBound qT₁)
    (hT₂ : ∀ d, (F.tree₂ d).QueryBound qT₂) {n₁ n₂ : ℕ} {v : V}
    (h₁ : (F.coins₁ v).length ≤ n₁) (h₂ : (F.coins₂ v).length ≤ n₂) (st : ℕ ⊕ ℕ) :
    Footprint (fsJunk₂ F st v) (fsFootprint₂ qT₁ qT₂ τ ℓ m₁ m₂ n₁ n₂) := by
  have e₁ : ∀ (t : Tr₁) (j : ι), OracleSpec.Log.count (F.tape₁ v t) j ≤
      if j = τ then n₁ else 0 := fun t j => by
    refine (count_tapeEntries_le _ _ j).trans ?_
    split_ifs <;> omega
  have e₂ : ∀ (t₁ : Tr₁) (t : Tr₂) (j : ι), OracleSpec.Log.count (F.tape₂ v t₁ t) j ≤
      if j = τ then n₂ else 0 := fun t₁ t j => by
    refine (count_tapeEntries_le _ _ j).trans ?_
    split_ifs <;> omega
  cases st with
  | inl s =>
    refine (Footprint.treeStage hT₁ (e := fun j => if j = τ then n₁ else 0)
      (fun t j => (count_take_le _ _ j).trans (e₁ t j)) fun _ _ => Footprint.pure _).mono
        fun j => ?_
    dsimp only [fsFootprint₂]
    split_ifs <;> omega
  | inr s =>
    refine (Footprint.treeStage hT₁ (e := fun j => if j = τ then n₁ else 0) e₁
      fun _ t₁ => Footprint.treeStage hT₂ (e := fun j => if j = τ then n₂ else 0)
        (fun t j => (count_take_le _ _ j).trans (e₂ t₁ t j)) fun _ _ => Footprint.pure _).mono
          fun j => ?_
    dsimp only [fsFootprint₂]
    split_ifs <;> omega

end Count

/-! ## The programmed attempt -/

section Hybrid

variable [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)]

/-- Exchange a draw with a draw and a run that depends on that second draw. -/
theorem bind_comm₃ {α β γ δ : Type*} (p : PMF α) (q : PMF β) (r : β → PMF γ)
    (f : α → β → γ → PMF δ) :
    (p.bind fun a => q.bind fun b => (r b).bind fun c => f a b c) =
      q.bind fun b => (r b).bind fun c => p.bind fun a => f a b c := by
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun b => ?_)
  exact PMF.bind_comm _ _ _

omit [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] in
variable (F) in
/-- An attempt that fails the test and stopped in the first stage: one stage with a prefix of
the tape, and no proof. -/
theorem fsStopSim₂_inl (good : V → Bool) (s : ℕ) (v : V) (hv : good v = false) :
    fsStopSim₂ F good (.inl s) v =
      treeStage ℓ F.tree₁ (fun t₁ => (F.tape₁ v t₁).take s) fun _ _ => .pure none := by
  rw [fsStopSim₂, stopAttempt]
  simp only [hv, Bool.false_eq_true, ↓reduceIte, fsJunk₂]
  rw [treeStage_bind]
  rfl

omit [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] in
variable (F) in
/-- An attempt that reached the second commitment: two stages. A view that passes has its whole
second tape programmed and is opened. A view that fails has a prefix of it programmed. -/
theorem fsStopSim₂_inr (good : V → Bool) (s : ℕ) (v : V) :
    fsStopSim₂ F good (.inr s) v =
      treeStage ℓ F.tree₁ (F.tape₁ v) fun d₁ t₁ =>
        treeStage ℓ F.tree₂
          (fun t₂ => if good v then F.tape₂ v t₁ t₂ else (F.tape₂ v t₁ t₂).take s)
          fun d₂ t₂ =>
            if good v then
              delayedOpen F.enc (Fin.append d₁ d₂) (F.opened v) (F.openedRow v) >>= fun salts =>
                .pure (some (Fin.append d₁ d₂, F.opened v, ((t₁, t₂), v), salts))
            else .pure none := by
  rw [fsStopSim₂, stopAttempt]
  cases hv : good v with
  | true =>
    simp only [↓reduceIte, fsPass₂]
    rw [treeStage_bind]
    refine congrArg _ (funext fun d₁ => funext fun t₁ => ?_)
    rw [treeStage_bind]
    refine congrArg _ (funext fun d₂ => funext fun t₂ => ?_)
    rw [ProgComp.bind_assoc]
    rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, fsJunk₂]
    rw [treeStage_bind]
    refine congrArg _ (funext fun d₁ => funext fun t₁ => ?_)
    rw [treeStage_bind]
    rfl

end Hybrid

/-! ## An attempt rarely fails to program -/

section Fail

variable [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)]

/-- A last step that only changes the result does not change the probability of failure. -/
theorem run_bind_pure_fail {α γ : Type} (A : ProgComp spec α) (g : α → γ) (L : spec.Log) :
    ((A >>= fun z => ProgComp.pure (g z)).run L).toOuterMeasure {none} =
      (A.run L).toOuterMeasure {none} := by
  rw [ProgComp.run_bind, ← expect_indicator, ← expect_indicator, expect_bind]
  refine congrArg _ (funext fun r => ?_)
  cases r with
  | none => simp
  | some y =>
    rw [ProgComp.andThen_some]
    change expect (PMF.pure _) _ = _
    rw [expect_pure]
    simp

/-- Two stages with the same tree and entries: the one whose continuation fails less often
fails less often. -/
theorem treeStage_fail_le_of_cont {T α α' : Type} {m : ℕ}
    (tree : (Fin m → spec.range ℓ) → MultiOracleComp spec T) (E : T → spec.Log)
    {k : (Fin m → spec.range ℓ) → T → ProgComp spec α}
    {k' : (Fin m → spec.range ℓ) → T → ProgComp spec α'}
    (h : ∀ d t L, ((k d t).run L).toOuterMeasure {none} ≤ ((k' d t).run L).toOuterMeasure {none})
    (L : spec.Log) :
    ((treeStage ℓ tree E k).run L).toOuterMeasure {none} ≤
      ((treeStage ℓ tree E k').run L).toOuterMeasure {none} := by
  rw [run_treeStage, run_treeStage, ← expect_indicator, ← expect_indicator, expect_bind,
    expect_bind]
  refine expect_mono fun d _ => ?_
  rw [expect_bind, expect_bind]
  refine expect_mono fun z _ => ?_
  cases ProgComp.installAll (E z.1) z.2 with
  | none => simp [expect_pure]
  | some L₂ =>
    simp only [Option.elim, expect_indicator]
    exact h d z.1 L₂

/-- A stage that programs a prefix of the entries and stops fails no more often than a stage
that programs all of them and goes on: a prefix that cannot be installed is part of a list that
cannot. -/
theorem treeStage_take_fail_le {T α α' : Type} {m : ℕ}
    (tree : (Fin m → spec.range ℓ) → MultiOracleComp spec T) (E : T → spec.Log) (s : ℕ) (a : α)
    (k' : (Fin m → spec.range ℓ) → T → ProgComp spec α') (L : spec.Log) :
    ((treeStage ℓ tree (fun t => (E t).take s) fun _ _ => ProgComp.pure a).run L).toOuterMeasure
        {none} ≤ ((treeStage ℓ tree E k').run L).toOuterMeasure {none} := by
  rw [run_treeStage, run_treeStage, ← expect_indicator, ← expect_indicator, expect_bind,
    expect_bind]
  refine expect_mono fun d _ => ?_
  rw [expect_bind, expect_bind]
  refine expect_mono fun z _ => ?_
  cases h₁ : ProgComp.installAll ((E z.1).take s) z.2 with
  | some L₂ =>
    refine le_of_eq_of_le ?_ zero_le
    simp [expect_pure, ProgComp.run]
  | none =>
    rw [installAll_take_eq_none h₁]
    simp [expect_pure]

end Fail

/-! ## The inputs of the theorem, from the root of the first tree -/

section Guess

variable [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)]

/-- The new inputs of a tree over fresh digests are hard to find. Hash the tree over fresh leaf
digests on a cache `L` within the budget `qL`. Then a fixed cache `K` within the budget `qK`
holds an input that the tree added to `L` with probability at most `ν`. For the Merkle tree of
BLAKE2s this is `merkleLevels_treeGuess`. -/
def StageGuess {T : Type} {m : ℕ} (ℓ : ι) (tree : (Fin m → spec.range ℓ) → MultiOracleComp spec T)
    (qL qK : ι → ℕ) (ν : ℝ≥0∞) : Prop :=
  ∀ L K : spec.Log, (∀ j, L.count j ≤ qL j) → (∀ j, K.count j ≤ qK j) →
    ((uniform (Fin m → spec.range ℓ)).bind fun d => (tree d).runRandom L).toOuterMeasure
      {z | ∃ x ∈ z.2.keys, x ∉ L.keys ∧ x ∈ K.keys} ≤ ν

/-- **A fixed cache rarely holds a new entry of a stage.** A fixed cache `K` holds an entry that
a stage added to `L` only if it holds a new input of the tree, or the tree is `Bad`, or it holds
a new entry of the continuation. `Bad` covers the programmed entries (`hE`), and the
continuation is only counted for a tree that is not `Bad` (`hk`). -/
theorem treeStage_junkHit_le {T : Type} {m : ℕ}
    {tree : (Fin m → spec.range ℓ) → MultiOracleComp spec T} {E : T → spec.Log}
    {k : (Fin m → spec.range ℓ) → T → ProgComp spec Unit} {qT e qL : ι → ℕ}
    (hT : ∀ d, (tree d).QueryBound qT) (hEc : ∀ t j, (E t).count j ≤ e j) (L K : spec.Log)
    (hL : ∀ j, L.count j ≤ qL j) (Bad : T → Prop) {ε₂ : ℝ≥0∞}
    (hE : ∀ t, ∀ x ∈ (E t).keys, x ∈ K.keys → Bad t)
    (hk : ∀ d t (L₂ : spec.Log), (∀ j, L₂.count j ≤ qL j + (qT j + e j)) → ¬Bad t →
      ((k d t).run L₂).toOuterMeasure (junkHit L₂ K) ≤ ε₂) :
    ((treeStage ℓ tree E k).run L).toOuterMeasure (junkHit L K) ≤
      ((uniform (Fin m → spec.range ℓ)).bind fun d => (tree d).runRandom L).toOuterMeasure
          {z | ∃ x ∈ z.2.keys, x ∉ L.keys ∧ x ∈ K.keys} +
        ((uniform (Fin m → spec.range ℓ)).bind fun d => (tree d).runRandom L).toOuterMeasure
          {z | Bad z.1} + ε₂ := by
  classical
  have hpt (d : Fin m → spec.range ℓ) (z : T × spec.Log)
      (hz : z ∈ ((tree d).runRandom L).support) :
      ((ProgComp.installAll (E z.1) z.2).elim (PMF.pure none)
        fun L₂ => (k d z.1).run L₂).toOuterMeasure (junkHit L K) ≤
        ({z | ∃ x ∈ z.2.keys, x ∉ L.keys ∧ x ∈ K.keys} : Set (T × spec.Log)).indicator
            (fun _ => 1) z +
          ({z | Bad z.1} : Set (T × spec.Log)).indicator (fun _ => 1) z + ε₂ := by
    cases h₂ : ProgComp.installAll (E z.1) z.2 with
    | none =>
      refine le_of_eq_of_le ?_ zero_le
      rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
      intro o ho hmem
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp ho
      obtain ⟨y, hy, -⟩ := hmem
      simp at hy
    | some L₂ =>
      obtain ⟨-, -, rfl⟩ := ProgComp.fresh_of_installAll h₂
      simp only [Option.elim]
      by_cases hB : Bad z.1
      · rw [Set.indicator_of_mem (show z ∈ {z : T × spec.Log | Bad z.1} from hB)]
        exact (toOuterMeasure_apply_le_one _ _).trans (le_add_right le_add_self)
      · by_cases hA : z ∈ {z : T × spec.Log | ∃ x ∈ z.2.keys, x ∉ L.keys ∧ x ∈ K.keys}
        · rw [Set.indicator_of_mem hA]
          exact (toOuterMeasure_apply_le_one _ _).trans (le_add_right le_self_add)
        · refine le_trans ?_ le_add_self
          obtain ⟨new, hnew, hcount⟩ := exists_append_of_mem_support (hT d) hz
          refine (measure_mono fun o ho => ?_).trans (hk d z.1 _ (fun j => ?_) hB)
          · obtain ⟨y, hy, x, hx, hxL, hxK⟩ := ho
            refine ⟨y, hy, x, hx, fun hmem => ?_, hxK⟩
            rw [List.keys_append, List.mem_append] at hmem
            rcases hmem with hmem | hmem
            · exact hB (hE z.1 x (by simpa [List.keys] using hmem) hxK)
            · exact hA ⟨x, hmem, hxL, hxK⟩
          · rw [count_append, count_reverse, hnew, count_append]
            have := hEc z.1 j
            have := hcount j
            have := hL j
            omega
  have hle : ((treeStage ℓ tree E k).run L).toOuterMeasure (junkHit L K) ≤
      expect ((uniform (Fin m → spec.range ℓ)).bind fun d => (tree d).runRandom L) fun z =>
        ({z | ∃ x ∈ z.2.keys, x ∉ L.keys ∧ x ∈ K.keys} : Set (T × spec.Log)).indicator
            (fun _ => 1) z +
          ({z | Bad z.1} : Set (T × spec.Log)).indicator (fun _ => 1) z + ε₂ := by
    rw [run_treeStage, ← expect_indicator]
    rw [expect_bind, expect_bind]
    refine expect_mono fun d _ => ?_
    rw [expect_bind]
    refine expect_mono fun z hz => ?_
    rw [expect_indicator]
    exact hpt d z hz
  refine hle.trans (le_of_eq ?_)
  rw [expect_add, expect_add, expect_const, expect_indicator, expect_indicator]

end Guess

end PQZcash.Hinoki.ZK
