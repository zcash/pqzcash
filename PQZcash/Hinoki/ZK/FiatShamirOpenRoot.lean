module

public import PQZcash.Hinoki.ZK.FiatShamirOpen

@[expose] public section

/-!
# The two programming inputs of the early-opening theorem, from the first root

`fiatShamir_open_forget_error_bound` takes two bounds as hypotheses: `OpenPassFail` (the
simulator's attempt rarely fails to program) and `OpenJunkGuess` (a later query rarely finds an
entry of a discarded attempt). This file derives both from the freshness of the first root, as
`FiatShamirWork.lean` does for two tapes.

* `ViewClean₃`: the transcript inputs of a view are in order for a cache. It adds to
  `ViewClean` that the inputs of the third stage are distinct, are not inputs of the first two
  stages, and hold the first root when the cache holds them.
* `OpenClean`: the view of an attempt is out of order with probability at most `σ`.
* `openPassFail_of_root`: `OpenPassFail` with
  `q τ * ρ + σ + ((m₁ + m₂) * q ℓ + C(m₁ + m₂, 2)) / |Salt|`.
* `openJunkGuess_of_root`: `OpenJunkGuess` with
  `ν₁ + qK τ * ρ + (ν₂ + ((m₁ + m₂) * qK ℓ + C(m₁ + m₂, 2)) / |Salt|) + σ`.

`ρ` bounds the chance that the first root on fresh digests equals a fixed value. `ν₁` and `ν₂`
bound the chance that a fixed cache holds a new input of a tree (`StageGuess`). The term over
`|Salt|` in the second bound is new: an attempt that fails after the first opening leaves the
salted columns of that opening in the cache, and a later query may ask one of them.

The inputs of the third stage hold the salts of the first opening. Their freshness does not
use that: it is asked through the first root, which every input holds.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open MeasureTheory
open scoped ENNReal

universe uι ud

section Guess

variable {ι : Type uι} {spec : OracleSpec.{uι, ud, 0} ι} {τ ℓ : ι}
  {Salt Row V Tr₁ Tr₂ R₁ R₂ Out : Type} {m₁ m₂ : ℕ}
  {F : FSFormat₃ spec τ ℓ Salt Row V Tr₁ Tr₂ R₁ R₂ Out m₁ m₂} {Ω : Type}
  [Fintype Salt] [Nonempty Salt] [∀ i, Fintype (spec.range i)] [∀ i, Nonempty (spec.range i)]
  [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)]

variable (F) in
/-- The transcript inputs of a view with an early opening are in order for a cache `K`: those of
the first two stages are (`ViewClean`), and for all trees and all salts the inputs of the third
stage are distinct, none is an input of an earlier stage, and one that `K` holds holds the first
root (`rootOf`). -/
structure ViewClean₃ (rootOf : spec.domain τ → R₁) (v : V) (K : spec.Log) : Prop where
  clean : ViewClean F.toFSFormat₂ rootOf v K
  nodup₃ : ∀ t₁ t₂ σ, (F.inputs₃ t₁ t₂ σ v).Nodup
  disj₁₃ : ∀ r₁ t₁ t₂ σ, ∀ t ∈ F.inputs₁ r₁ v, t ∉ F.inputs₃ t₁ t₂ σ v
  disj₂₃ : ∀ r₁ r₂ t₁ t₂ σ, ∀ t ∈ F.inputs₂ r₁ r₂ v, t ∉ F.inputs₃ t₁ t₂ σ v
  root₃ : ∀ t₁ t₂ σ, ∀ t ∈ F.inputs₃ t₁ t₂ σ v, (⟨τ, t⟩ : spec.Query) ∈ K.keys →
    rootOf t = F.root₁ t₁

/-- The view of an honest attempt with an early opening is rarely out of order. For every state
of the prover and every cache `K` within the budget `q`, the view of the consumed blocks of
three uniform tapes is not `ViewClean₃` for `K` with probability at most `σ`. For a prover
without a search whose inputs all hold the first root, `σ = 0`. -/
def OpenClean (P : FSProver₃ F Ω) (S : OpenRules Ω (spec.range τ)) (rootOf : spec.domain τ → R₁)
    (q : ι → ℕ) (σ : ℝ≥0∞) : Prop :=
  ∀ (ω : Ω) (K : spec.Log), (∀ j, K.count j ≤ q j) →
    (openTapes (spec.range τ) S.N₁ S.N₂ S.N₃).toOuterMeasure
      {b | ¬ViewClean₃ F rootOf (openViewOf P S ω b) K} ≤ σ

omit [Fintype Salt] [Nonempty Salt] in
/-- Two tree stages on a view that is in order for the cache fail with probability at most
`Pr[hit] + ε`: the first tree, hashed over fresh digests, has a root that a transcript entry of
the cache holds (a hit), or what follows fails. What follows runs on a cache whose leaf entries
are those of the first cache, and whose transcript entries are those of the first cache and of
the two stages. The chance of a hit is left as it is, for a first tree whose root is fresh only
on average over its leaf digests, as in the game without salts at level 0
(`FiatShamirPlainRoot.lean`). -/
theorem treeStages_fail_le_hit {α : Type}
    {F₂ : FSFormat₂ spec τ ℓ Salt Row V Tr₁ Tr₂ R₁ R₂ Out m₁ m₂} (hτℓ : τ ≠ ℓ)
    {qT₁ qT₂ : ι → ℕ}
    (hT₁ : ∀ d, (F₂.tree₁ d).QueryBound qT₁) (hTτ₁ : qT₁ τ = 0) (hTℓ₁ : qT₁ ℓ = 0)
    (hT₂ : ∀ d, (F₂.tree₂ d).QueryBound qT₂) (hTτ₂ : qT₂ τ = 0) (hTℓ₂ : qT₂ ℓ = 0)
    (rootOf : spec.domain τ → R₁) {q : ι → ℕ} {ε : ℝ≥0∞}
    (v : V) {L : spec.Log} (hL : ∀ j, L.count j ≤ q j) (hv : ViewClean F₂ rootOf v L)
    (k : (Fin m₁ → spec.range ℓ) → Tr₁ → (Fin m₂ → spec.range ℓ) → Tr₂ → ProgComp spec α)
    (hk : ∀ d₁ t₁ d₂ t₂ (L₃ : spec.Log), L₃.count ℓ ≤ q ℓ →
      (∀ t, (⟨τ, t⟩ : spec.Query) ∈ L₃.keys → (⟨τ, t⟩ : spec.Query) ∈ L.keys ∨
        t ∈ F₂.inputs₁ (F₂.root₁ t₁) v ∨ t ∈ F₂.inputs₂ (F₂.root₁ t₁) (F₂.root₂ t₂) v) →
      (¬∃ t, (⟨τ, t⟩ : spec.Query) ∈ L.keys ∧ rootOf t = F₂.root₁ t₁) →
      ((k d₁ t₁ d₂ t₂).run L₃).toOuterMeasure {none} ≤ ε) :
    ((treeStage ℓ F₂.tree₁ (F₂.tape₁ v) fun d₁ t₁ =>
      treeStage ℓ F₂.tree₂ (F₂.tape₂ v t₁) fun d₂ t₂ => k d₁ t₁ d₂ t₂).run L).toOuterMeasure
        {none} ≤
      ((uniform (Fin m₁ → spec.range ℓ)).bind fun d => (F₂.tree₁ d).runRandom L).toOuterMeasure
        {z | ∃ t, (⟨τ, t⟩ : spec.Query) ∈ L.keys ∧ rootOf t = F₂.root₁ z.1} + ε := by
  -- A hit: a transcript entry of the cache holds the first root.
  let Hit : Set (Tr₁ × spec.Log) :=
    {z | ∃ t, (⟨τ, t⟩ : spec.Query) ∈ L.keys ∧ rootOf t = F₂.root₁ z.1}
  -- Without a hit both tapes are installed.
  have hpt (d₁ : Fin m₁ → spec.range ℓ) (z₁ : Tr₁ × spec.Log)
      (hz₁ : z₁ ∈ ((F₂.tree₁ d₁).runRandom L).support) :
      ((ProgComp.installAll (F₂.tape₁ v z₁.1) z₁.2).elim (PMF.pure none)
        fun L₂ => (treeStage ℓ F₂.tree₂ (F₂.tape₂ v z₁.1) fun d₂ t₂ =>
          k d₁ z₁.1 d₂ t₂).run L₂).toOuterMeasure {none} ≤
        Hit.indicator (fun _ => 1) z₁ + ε := by
    by_cases hh : z₁ ∈ Hit
    · rw [Set.indicator_of_mem hh]
      exact (toOuterMeasure_apply_le_one _ _).trans le_self_add
    · obtain ⟨new₁, hnew₁, hcount₁⟩ := exists_append_of_mem_support (hT₁ d₁) hz₁
      have hfresh₁ : ∀ x ∈ (F₂.tape₁ v z₁.1).keys, x ∉ z₁.2.keys := by
        intro x hx hmem
        obtain ⟨t, ht, rfl⟩ := mem_of_mem_keys_tapeEntries hx
        rw [hnew₁, List.keys_append, List.mem_append] at hmem
        rcases hmem with hmem | hmem
        · have := count_pos_of_mem_keys hmem
          have := hcount₁ τ
          omega
        · exact hh ⟨t, hmem, hv.root₁ _ t ht hmem⟩
      have h₁ := ProgComp.installAll_of_fresh (entries := F₂.tape₁ v z₁.1)
        (nodupKeys_tapeEntries _ (hv.nodup₁ _)) hfresh₁
      rw [h₁, Set.indicator_of_notMem hh, zero_add]
      simp only [Option.elim]
      rw [run_treeStage]
      refine toOuterMeasure_bind_le fun d₂ _ => toOuterMeasure_bind_le fun z₂ hz₂ => ?_
      obtain ⟨new₂, hnew₂, hcount₂⟩ := exists_append_of_mem_support (hT₂ d₂) hz₂
      have hfresh₂ : ∀ x ∈ (F₂.tape₂ v z₁.1 z₂.1).keys, x ∉ z₂.2.keys := by
        intro x hx hmem
        obtain ⟨t, ht, rfl⟩ := mem_of_mem_keys_tapeEntries hx
        rw [hnew₂, List.keys_append, List.mem_append, List.keys_append, List.mem_append] at hmem
        rcases hmem with hmem | hmem | hmem
        · have := count_pos_of_mem_keys hmem
          have := hcount₂ τ
          omega
        · have hmem' : (⟨τ, t⟩ : spec.Query) ∈ (F₂.tape₁ v z₁.1).keys := by
            simpa [List.keys] using hmem
          obtain ⟨t', ht', he⟩ := mem_of_mem_keys_tapeEntries hmem'
          obtain rfl : t = t' := eq_of_heq (Sigma.mk.inj he).2
          exact hv.disj _ _ t ht' ht
        · rw [hnew₁, List.keys_append, List.mem_append] at hmem
          rcases hmem with hmem | hmem
          · have := count_pos_of_mem_keys hmem
            have := hcount₁ τ
            omega
          · exact hh ⟨t, hmem, hv.root₂ _ _ t ht hmem⟩
      have h₂ := ProgComp.installAll_of_fresh
        (entries := F₂.tape₂ v z₁.1 z₂.1)
        (nodupKeys_tapeEntries _ (hv.nodup₂ _ _)) hfresh₂
      rw [h₂]
      simp only [Option.elim]
      refine hk d₁ z₁.1 d₂ z₂.1 _ ?_ (fun t hmem => ?_) hh
      · have c₁ : OracleSpec.Log.count (F₂.tape₁ v z₁.1) ℓ = 0 :=
          count_tapeEntries_of_ne _ _ hτℓ
        have c₂ : OracleSpec.Log.count (F₂.tape₂ v z₁.1 z₂.1) ℓ = 0 :=
          count_tapeEntries_of_ne _ _ hτℓ
        rw [count_append, count_reverse, hnew₂, count_append, count_append, count_reverse,
          hnew₁, count_append, c₁, c₂]
        have := hcount₁ ℓ
        have := hcount₂ ℓ
        have := hL ℓ
        omega
      · rw [List.keys_append, List.mem_append, hnew₂, List.keys_append, List.mem_append,
          List.keys_append, List.mem_append] at hmem
        rcases hmem with hmem | hmem | hmem | hmem
        · have hmem' : (⟨τ, t⟩ : spec.Query) ∈ (F₂.tape₂ v z₁.1 z₂.1).keys := by
            simpa [List.keys] using hmem
          obtain ⟨t', ht', he⟩ := mem_of_mem_keys_tapeEntries hmem'
          obtain rfl : t = t' := eq_of_heq (Sigma.mk.inj he).2
          exact Or.inr (Or.inr ht')
        · have := count_pos_of_mem_keys hmem
          have := hcount₂ τ
          omega
        · have hmem' : (⟨τ, t⟩ : spec.Query) ∈ (F₂.tape₁ v z₁.1).keys := by
            simpa [List.keys] using hmem
          obtain ⟨t', ht', he⟩ := mem_of_mem_keys_tapeEntries hmem'
          obtain rfl : t = t' := eq_of_heq (Sigma.mk.inj he).2
          exact Or.inr (Or.inl ht')
        · rw [hnew₁, List.keys_append, List.mem_append] at hmem
          rcases hmem with hmem | hmem
          · have := count_pos_of_mem_keys hmem
            have := hcount₁ τ
            omega
          · exact Or.inl hmem
  have hle : ((treeStage ℓ F₂.tree₁ (F₂.tape₁ v) fun d₁ t₁ =>
      treeStage ℓ F₂.tree₂ (F₂.tape₂ v t₁) fun d₂ t₂ => k d₁ t₁ d₂ t₂).run L).toOuterMeasure
        {none} ≤
      expect ((uniform (Fin m₁ → spec.range ℓ)).bind fun d => (F₂.tree₁ d).runRandom L) fun z =>
        Hit.indicator (fun _ => 1) z + ε := by
    rw [run_treeStage, ← expect_indicator]
    rw [expect_bind, expect_bind]
    refine expect_mono fun d₁ _ => ?_
    rw [expect_bind]
    refine expect_mono fun z₁ hz₁ => ?_
    rw [expect_indicator]
    exact hpt d₁ z₁ hz₁
  refine hle.trans ?_
  rw [expect_add, expect_const, expect_indicator]

omit [Fintype Salt] [Nonempty Salt] in
/-- Two tree stages on a view that is in order for the cache fail with probability at most
`q τ * ρ + ε`: a transcript entry of the cache holds the first root, or what follows fails. What
follows runs on a cache whose leaf entries are those of the first cache, and whose transcript
entries are those of the first cache and of the two stages. -/
theorem treeStages_fail_le_of_clean {α : Type}
    {F₂ : FSFormat₂ spec τ ℓ Salt Row V Tr₁ Tr₂ R₁ R₂ Out m₁ m₂} (hτℓ : τ ≠ ℓ)
    {qT₁ qT₂ : ι → ℕ}
    (hT₁ : ∀ d, (F₂.tree₁ d).QueryBound qT₁) (hTτ₁ : qT₁ τ = 0) (hTℓ₁ : qT₁ ℓ = 0)
    (hT₂ : ∀ d, (F₂.tree₂ d).QueryBound qT₂) (hTτ₂ : qT₂ τ = 0) (hTℓ₂ : qT₂ ℓ = 0)
    (rootOf : spec.domain τ → R₁) {q : ι → ℕ} {ρ ε : ℝ≥0∞}
    (hroot : ∀ L : spec.Log, (∀ j, L.count j ≤ q j) → ∀ r₀ : R₁,
      ((uniform (Fin m₁ → spec.range ℓ)).bind fun d => (F₂.tree₁ d).runRandom L).toOuterMeasure
        {z | F₂.root₁ z.1 = r₀} ≤ ρ)
    (v : V) {L : spec.Log} (hL : ∀ j, L.count j ≤ q j) (hv : ViewClean F₂ rootOf v L)
    (k : (Fin m₁ → spec.range ℓ) → Tr₁ → (Fin m₂ → spec.range ℓ) → Tr₂ → ProgComp spec α)
    (hk : ∀ d₁ t₁ d₂ t₂ (L₃ : spec.Log), L₃.count ℓ ≤ q ℓ →
      (∀ t, (⟨τ, t⟩ : spec.Query) ∈ L₃.keys → (⟨τ, t⟩ : spec.Query) ∈ L.keys ∨
        t ∈ F₂.inputs₁ (F₂.root₁ t₁) v ∨ t ∈ F₂.inputs₂ (F₂.root₁ t₁) (F₂.root₂ t₂) v) →
      (¬∃ t, (⟨τ, t⟩ : spec.Query) ∈ L.keys ∧ rootOf t = F₂.root₁ t₁) →
      ((k d₁ t₁ d₂ t₂).run L₃).toOuterMeasure {none} ≤ ε) :
    ((treeStage ℓ F₂.tree₁ (F₂.tape₁ v) fun d₁ t₁ =>
      treeStage ℓ F₂.tree₂ (F₂.tape₂ v t₁) fun d₂ t₂ => k d₁ t₁ d₂ t₂).run L).toOuterMeasure
        {none} ≤ q τ * ρ + ε := by
  refine (treeStages_fail_le_hit hτℓ hT₁ hTτ₁ hTℓ₁ hT₂ hTτ₂ hTℓ₂ rootOf v hL hv k hk).trans
    (add_le_add ?_ le_rfl)
  refine (prior_hit_prob_le _ (fun z : Tr₁ × spec.Log => F₂.root₁ z.1) τ rootOf ρ
    (hroot L hL) L).trans ?_
  gcongr
  exact hL τ

/-- The two openings and the third stage between them fail with probability at most
`((m₁ + m₂) * c + C(m₁ + m₂, 2)) / |Salt|` on a cache with `c` entries of the leaf oracle that
holds no transcript input of the third stage: a salted column is in the cache, or two salted columns
are equal. -/
theorem openStage_open_fail_prob_le {α : Type}
    (henc : ∀ row, Function.Injective fun a => F.enc a row) (hτℓ : τ ≠ ℓ) (v : V)
    (rows : Fin (m₁ + m₂) → Row) (hrows₁ : F.openedRow₁ v = fun j _ => rows j)
    (hrows : F.openedRow v = fun j _ => rows j) (d : Fin (m₁ + m₂) → spec.range ℓ)
    (ts : (Fin (m₁ + m₂) → Option Salt) → List (spec.domain τ)) (bs : List (spec.range τ))
    (g : (Fin (m₁ + m₂) → Salt) → α) {L : spec.Log} {c : ℕ} (hL : L.count ℓ ≤ c)
    (hnodup : ∀ σ, (ts σ).Nodup)
    (hfresh : ∀ σ, ∀ t ∈ ts σ, (⟨τ, t⟩ : spec.Query) ∉ L.keys) :
    ((openStage F v d (fun σ => tapeEntries τ (ts σ) bs) fun s =>
        ProgComp.programAll
          (openedEntries F.enc (F.opened v \ F.opened₁ v)
            (fun j h => F.openedRow v j (Finset.mem_sdiff.mp h).1) s d)
          (ProgComp.pure (g s))).run L).toOuterMeasure {none} ≤
      (((m₁ + m₂) * c + (m₁ + m₂).choose 2 : ℕ) : ℝ≥0∞) / Fintype.card Salt := by
  refine le_trans ?_ (leafInputs_bad_prob_le F.enc henc rows hL)
  rw [openStage, run_draw, ← expect_indicator, ← expect_indicator, expect_bind]
  refine expect_mono fun s _ => ?_
  by_cases hs : Function.Injective (leafInputs F.enc rows s) ∧
      ∀ j, (⟨ℓ, leafInputs F.enc rows s j⟩ : spec.Query) ∉ L.keys
  · -- Good salts: the three lists of entries are installed in turn.
    refine le_of_eq_of_le ?_ zero_le
    have e₁ : openedEntries F.enc (F.opened₁ v) (F.openedRow₁ v) s d =
        openedEntries F.enc (F.opened₁ v) (fun j _ => rows j) s d :=
      openedEntries_congr F.enc rfl (fun j h _ => congrFun (congrFun hrows₁ j) h) s d
    have e₂ : openedEntries F.enc (F.opened v \ F.opened₁ v)
        (fun j h => F.openedRow v j (Finset.mem_sdiff.mp h).1) s d =
        openedEntries F.enc (F.opened v \ F.opened₁ v) (fun j _ => rows j) s d :=
      openedEntries_congr F.enc rfl (fun j h _ => congrFun (congrFun hrows j) _) s d
    have i₁ := installAll_openedEntries_of_fresh F.enc (d := d) hs.1 (r := L) (F.opened₁ v)
      fun j _ => hs.2 j
    have i₂ := ProgComp.installAll_of_fresh
      (entries := tapeEntries τ (ts (reveal (F.opened₁ v) s)) bs)
      (log := entriesAt ℓ (openedList (F.opened₁ v)) (leafInputs F.enc rows s) d ++ L)
      (nodupKeys_tapeEntries _ (hnodup _)) fun x hx hmem => by
        obtain ⟨t, ht, rfl⟩ := mem_of_mem_keys_tapeEntries hx
        rw [List.keys_append, List.mem_append] at hmem
        rcases hmem with hmem | hmem
        · obtain ⟨j, -, hj⟩ := mem_keys_entriesAt.mp hmem
          exact hτℓ (congrArg Sigma.fst hj).symm
        · exact hfresh _ t ht hmem
    have i₃ := installAll_openedEntries_of_fresh F.enc (d := d) hs.1
      (r := (tapeEntries τ (ts (reveal (F.opened₁ v) s)) bs).reverse ++
        (entriesAt ℓ (openedList (F.opened₁ v)) (leafInputs F.enc rows s) d ++ L))
      (F.opened v \ F.opened₁ v) fun j hj hmem => by
        rw [List.keys_append, List.mem_append, List.keys_append, List.mem_append] at hmem
        rcases hmem with hmem | hmem | hmem
        · have hmem' : (⟨ℓ, leafInputs F.enc rows s j⟩ : spec.Query) ∈
              (tapeEntries τ (ts (reveal (F.opened₁ v) s)) bs).keys := by
            simpa [List.keys] using hmem
          obtain ⟨t, -, ht⟩ := mem_of_mem_keys_tapeEntries hmem'
          exact hτℓ (congrArg Sigma.fst ht).symm
        · obtain ⟨j', hj', he⟩ := mem_keys_entriesAt.mp hmem
          obtain rfl : j' = j := hs.1 (eq_of_heq (Sigma.mk.inj he).2)
          exact (Finset.mem_sdiff.mp hj).2 (mem_openedList.mp hj')
        · exact hs.2 j hmem
    rw [e₁, e₂, ProgComp.run_programAll, i₁]
    dsimp only
    rw [ProgComp.run_programAll, i₂]
    dsimp only
    rw [ProgComp.run_programAll, i₃]
    simp [expect_pure, ProgComp.run]
  · rw [Set.indicator_of_mem (show s ∈ {s | ¬(Function.Injective (leafInputs F.enc rows s) ∧
      ∀ j, (⟨ℓ, leafInputs F.enc rows s j⟩ : spec.Query) ∉ L.keys)} from hs)]
    exact expect_le_one fun o _ => indicator_one_le_one _ o

/-- The simulator's attempt with an early opening on a view that is in order for the cache
fails with probability at most `Pr[hit] + ((m₁ + m₂) * q ℓ + C(m₁ + m₂, 2)) / |Salt|`: the first
tree, hashed over fresh digests, has a root that a transcript entry of the cache holds, or an
opening fails. The chance of a hit is left as it is. The trees ask neither the transcript oracle
nor the leaf oracle. -/
theorem fsPass₃_fail_le_hit
    (henc : ∀ row, Function.Injective fun a => F.enc a row) (hτℓ : τ ≠ ℓ) {qT₁ qT₂ : ι → ℕ}
    (hT₁ : ∀ d, (F.tree₁ d).QueryBound qT₁) (hTτ₁ : qT₁ τ = 0) (hTℓ₁ : qT₁ ℓ = 0)
    (hT₂ : ∀ d, (F.tree₂ d).QueryBound qT₂) (hTτ₂ : qT₂ τ = 0) (hTℓ₂ : qT₂ ℓ = 0)
    (rootOf : spec.domain τ → R₁) {q : ι → ℕ}
    (v : V) (rows : Fin (m₁ + m₂) → Row) (hrows₁ : F.openedRow₁ v = fun j _ => rows j)
    (hrows : F.openedRow v = fun j _ => rows j)
    {L : spec.Log} (hL : ∀ j, L.count j ≤ q j) (hv : ViewClean₃ F rootOf v L) :
    ((fsPass₃ F v).run L).toOuterMeasure {none} ≤
      ((uniform (Fin m₁ → spec.range ℓ)).bind fun d => (F.tree₁ d).runRandom L).toOuterMeasure
          {z | ∃ t, (⟨τ, t⟩ : spec.Query) ∈ L.keys ∧ rootOf t = F.root₁ z.1} +
        (((m₁ + m₂) * q ℓ + (m₁ + m₂).choose 2 : ℕ) : ℝ≥0∞) / Fintype.card Salt := by
  rw [fsPass₃]
  refine treeStages_fail_le_hit hτℓ hT₁ hTτ₁ hTℓ₁ hT₂ hTτ₂ hTℓ₂ rootOf v hL hv.clean
    _ fun d₁ t₁ d₂ t₂ L₃ hc hkeys hh => ?_
  exact openStage_open_fail_prob_le henc hτℓ v rows hrows₁ hrows _
    (fun σ => F.inputs₃ t₁ t₂ σ v) (F.coins₃ v) _ hc (fun σ => hv.nodup₃ t₁ t₂ σ)
    fun σ t ht hmem => by
      rcases hkeys t hmem with h | h | h
      · exact hh ⟨t, h, hv.root₃ t₁ t₂ σ t ht h⟩
      · exact hv.disj₁₃ _ t₁ t₂ σ t h ht
      · exact hv.disj₂₃ _ _ t₁ t₂ σ t h ht

/-- The simulator's attempt with an early opening on a view that is in order for the cache
fails with probability at most `q τ * ρ + ((m₁ + m₂) * q ℓ + C(m₁ + m₂, 2)) / |Salt|`: a
transcript entry of the cache holds the first root, or an opening fails. The trees ask neither
the transcript oracle nor the leaf oracle. -/
theorem fsPass₃_fail_le_of_clean
    (henc : ∀ row, Function.Injective fun a => F.enc a row) (hτℓ : τ ≠ ℓ) {qT₁ qT₂ : ι → ℕ}
    (hT₁ : ∀ d, (F.tree₁ d).QueryBound qT₁) (hTτ₁ : qT₁ τ = 0) (hTℓ₁ : qT₁ ℓ = 0)
    (hT₂ : ∀ d, (F.tree₂ d).QueryBound qT₂) (hTτ₂ : qT₂ τ = 0) (hTℓ₂ : qT₂ ℓ = 0)
    (rootOf : spec.domain τ → R₁) {q : ι → ℕ} {ρ : ℝ≥0∞}
    (hroot : ∀ L : spec.Log, (∀ j, L.count j ≤ q j) → ∀ r₀ : R₁,
      ((uniform (Fin m₁ → spec.range ℓ)).bind fun d => (F.tree₁ d).runRandom L).toOuterMeasure
        {z | F.root₁ z.1 = r₀} ≤ ρ)
    (v : V) (rows : Fin (m₁ + m₂) → Row) (hrows₁ : F.openedRow₁ v = fun j _ => rows j)
    (hrows : F.openedRow v = fun j _ => rows j)
    {L : spec.Log} (hL : ∀ j, L.count j ≤ q j) (hv : ViewClean₃ F rootOf v L) :
    ((fsPass₃ F v).run L).toOuterMeasure {none} ≤
      q τ * ρ + (((m₁ + m₂) * q ℓ + (m₁ + m₂).choose 2 : ℕ) : ℝ≥0∞) / Fintype.card Salt := by
  refine (fsPass₃_fail_le_hit henc hτℓ hT₁ hTτ₁ hTℓ₁ hT₂ hTτ₂ hTℓ₂ rootOf v rows hrows₁ hrows hL
    hv).trans (add_le_add ?_ le_rfl)
  refine (prior_hit_prob_le _ (fun z : Tr₁ × spec.Log => F.root₁ z.1) τ rootOf ρ
    (hroot L hL) L).trans ?_
  gcongr
  exact hL τ

/-- **The simulator's attempt with an early opening rarely fails.** If the view of an honest
attempt is out of order for a cache within `q` with probability at most `σ` (`OpenClean`), and
the first root on fresh digests equals a fixed value with probability at most `ρ`, then
`fsPass₃` on such a view fails with probability at most
`q τ * ρ + σ + ((m₁ + m₂) * q ℓ + C(m₁ + m₂, 2)) / |Salt|`. -/
theorem openPassFail_of_root (P : FSProver₃ F Ω) (S : OpenRules Ω (spec.range τ))
    (henc : ∀ row, Function.Injective fun a => F.enc a row) (hτℓ : τ ≠ ℓ) {qT₁ qT₂ : ι → ℕ}
    (hT₁ : ∀ d, (F.tree₁ d).QueryBound qT₁) (hTτ₁ : qT₁ τ = 0) (hTℓ₁ : qT₁ ℓ = 0)
    (hT₂ : ∀ d, (F.tree₂ d).QueryBound qT₂) (hTτ₂ : qT₂ τ = 0) (hTℓ₂ : qT₂ ℓ = 0)
    (rootOf : spec.domain τ → R₁) {q : ι → ℕ} {ρ σ : ℝ≥0∞}
    (hroot : ∀ L : spec.Log, (∀ j, L.count j ≤ q j) → ∀ r₀ : R₁,
      ((uniform (Fin m₁ → spec.range ℓ)).bind fun d => (F.tree₁ d).runRandom L).toOuterMeasure
        {z | F.root₁ z.1 = r₀} ≤ ρ)
    (hclean : OpenClean P S rootOf q σ) :
    OpenPassFail P S q (q τ * ρ + σ +
      (((m₁ + m₂) * q ℓ + (m₁ + m₂).choose 2 : ℕ) : ℝ≥0∞) / Fintype.card Salt) := by
  classical
  intro ω L hL
  have hpt : ∀ b : Tapes₃ (spec.range τ) S.N₁ S.N₂ S.N₃,
      ((fsPass₃ F (openViewOf P S ω b)).run L).toOuterMeasure {none} ≤
        ({b | ¬ViewClean₃ F rootOf (openViewOf P S ω b) L} :
          Set (Tapes₃ (spec.range τ) S.N₁ S.N₂ S.N₃)).indicator (fun _ => 1) b +
        (q τ * ρ + (((m₁ + m₂) * q ℓ + (m₁ + m₂).choose 2 : ℕ) : ℝ≥0∞) /
          Fintype.card Salt) := by
    intro b
    by_cases hv : ViewClean₃ F rootOf (openViewOf P S ω b) L
    · exact (fsPass₃_fail_le_of_clean henc hτℓ hT₁ hTτ₁ hTℓ₁ hT₂ hTτ₂ hTℓ₂ rootOf hroot _ _
        (funext₂ (P.openedRow₁_view ω _ _ _)) (funext₂ (P.openedRow_view ω _ _ _)) hL
        hv).trans le_add_self
    · rw [Set.indicator_of_mem (show b ∈ {b : Tapes₃ (spec.range τ) S.N₁ S.N₂ S.N₃ |
        ¬ViewClean₃ F rootOf (openViewOf P S ω b) L} from hv)]
      exact (toOuterMeasure_apply_le_one _ _).trans le_self_add
  have hσ := hclean ω L hL
  rw [← expect_indicator] at hσ
  rw [← expect_indicator, expect_bind]
  refine (expect_mono (g := fun b => ({b | ¬ViewClean₃ F rootOf (openViewOf P S ω b) L} :
      Set (Tapes₃ (spec.range τ) S.N₁ S.N₂ S.N₃)).indicator (fun _ => 1) b +
      (q τ * ρ + (((m₁ + m₂) * q ℓ + (m₁ + m₂).choose 2 : ℕ) : ℝ≥0∞) / Fintype.card Salt))
    fun b _ => ?_).trans ?_
  · rw [expect_indicator]
    exact hpt b
  · simp only [expect_add, expect_const]
    refine (add_le_add hσ le_rfl).trans (le_of_eq ?_)
    ring

/-- A fixed cache `K` rarely holds a salted column of a first opening that is followed by nothing:
with probability at most `((m₁ + m₂) * c + C(m₁ + m₂, 2)) / |Salt|` for `c` entries of the leaf
oracle in `K`, when `K` holds none of the entries `E`. -/
theorem openStage_junkHit_le (henc : ∀ row, Function.Injective fun a => F.enc a row) (v : V)
    (rows : Fin (m₁ + m₂) → Row) (hrows₁ : F.openedRow₁ v = fun j _ => rows j)
    (d : Fin (m₁ + m₂) → spec.range ℓ) (E : (Fin (m₁ + m₂) → Option Salt) → spec.Log)
    (L K : spec.Log) {c : ℕ} (hK : K.count ℓ ≤ c) (hE : ∀ σ, ∀ x ∈ (E σ).keys, x ∉ K.keys) :
    ((openStage F v d E fun _ => ProgComp.pure ()).run L).toOuterMeasure (junkHit L K) ≤
      (((m₁ + m₂) * c + (m₁ + m₂).choose 2 : ℕ) : ℝ≥0∞) / Fintype.card Salt := by
  classical
  refine le_trans ?_ (leafInputs_bad_prob_le F.enc henc rows hK)
  rw [openStage, run_draw, ← expect_indicator, ← expect_indicator, expect_bind]
  refine expect_mono fun s _ => ?_
  by_cases hs : Function.Injective (leafInputs F.enc rows s) ∧
      ∀ j, (⟨ℓ, leafInputs F.enc rows s j⟩ : spec.Query) ∉ K.keys
  · refine le_of_eq_of_le ?_ zero_le
    rw [expect_indicator, PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
    intro o ho hmem
    obtain ⟨y, hy, x, hx, hxL, hxK⟩ := hmem
    rw [ProgComp.run_programAll] at ho
    split at ho
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp ho
      simp at hy
    · rename_i L₂ h₁
      rw [ProgComp.run_programAll] at ho
      split at ho
      · obtain rfl := (PMF.mem_support_pure_iff _ _).mp ho
        simp at hy
      · rename_i L₃ h₂
        obtain rfl := (PMF.mem_support_pure_iff _ _).mp ho
        obtain rfl := Option.some.inj hy
        obtain ⟨-, -, rfl⟩ := ProgComp.fresh_of_installAll h₂
        obtain ⟨-, -, rfl⟩ := ProgComp.fresh_of_installAll h₁
        simp only [List.keys_append, List.mem_append] at hx
        rcases hx with hx | hx | hx
        · exact hE _ x (by simpa [List.keys] using hx) hxK
        · have hx' : x ∈ (openedEntries F.enc (F.opened₁ v) (fun j _ => rows j) s d).keys := by
            rw [← openedEntries_congr F.enc rfl
              (fun j h _ => congrFun (congrFun hrows₁ j) h) s d]
            simpa [List.keys] using hx
          rw [openedEntries_eq] at hx'
          obtain ⟨j, -, rfl⟩ := mem_keys_entriesAt.mp hx'
          exact hs.2 j hxK
        · exact hxL hx
  · rw [Set.indicator_of_mem (show s ∈ {s | ¬(Function.Injective (leafInputs F.enc rows s) ∧
      ∀ j, (⟨ℓ, leafInputs F.enc rows s j⟩ : spec.Query) ∉ K.keys)} from hs)]
    exact expect_le_one fun o _ => indicator_one_le_one _ o

/-- A fixed cache `K` holds an entry of a discarded attempt with an early opening whose view is in
order for `K` with probability at most
`Pr[new] + Pr[hit] + (ν₂ + ((m₁ + m₂) * qK ℓ + C(m₁ + m₂, 2)) / |Salt|)`, wherever the attempt
stopped: the first tree, hashed over fresh digests on `L`, adds an input that `K` holds or has a
root that a transcript entry of `K` holds, or `K` holds a new input of the second tree or a
salted column of the first opening. The two chances of the first tree are left as they are. -/
theorem fsJunk₃_junkHit_le_hit (henc : ∀ row, Function.Injective fun a => F.enc a row)
    {n₁ : ℕ} {qT₁ qT₂ qL qK : ι → ℕ}
    (hT₁ : ∀ d, (F.tree₁ d).QueryBound qT₁) (hT₂ : ∀ d, (F.tree₂ d).QueryBound qT₂)
    (rootOf : spec.domain τ → R₁) {ν₂ : ℝ≥0∞}
    (htree₂ : StageGuess ℓ F.tree₂
      (fun j => qL j + (qT₁ j + if j = τ then n₁ else 0)) qK ν₂)
    (v : V) (rows : Fin (m₁ + m₂) → Row) (hrows₁ : F.openedRow₁ v = fun j _ => rows j)
    (hb₁ : (F.coins₁ v).length ≤ n₁) (st : Option (ℕ ⊕ ℕ)) {L K : spec.Log}
    (hL : ∀ j, L.count j ≤ qL j) (hK : ∀ j, K.count j ≤ qK j)
    (hv : ViewClean₃ F rootOf v K) :
    ((fsJunk₃ F st v).run L).toOuterMeasure (junkHit L K) ≤
      ((uniform (Fin m₁ → spec.range ℓ)).bind fun d => (F.tree₁ d).runRandom L).toOuterMeasure
          {z | ∃ x ∈ z.2.keys, x ∉ L.keys ∧ x ∈ K.keys} +
        ((uniform (Fin m₁ → spec.range ℓ)).bind fun d => (F.tree₁ d).runRandom L).toOuterMeasure
          {z | ∃ t, (⟨τ, t⟩ : spec.Query) ∈ K.keys ∧ rootOf t = F.root₁ z.1} +
        (ν₂ + (((m₁ + m₂) * qK ℓ + (m₁ + m₂).choose 2 : ℕ) : ℝ≥0∞) / Fintype.card Salt) := by
  cases st with
  | some st =>
    exact (fsJunk₂_junkHit_le_hit hT₁ hT₂ rootOf htree₂ v hb₁ st hL hK
      hv.clean).trans (add_le_add le_rfl le_self_add)
  | none =>
    let Bad : Tr₁ → Prop := fun t₁ =>
      ∃ t, (⟨τ, t⟩ : spec.Query) ∈ K.keys ∧ rootOf t = F.root₁ t₁
    have hE₁ : ∀ t₁ : Tr₁, ∀ x ∈ (F.tape₁ v t₁).keys, x ∈ K.keys → Bad t₁ := by
      intro t₁ x hx hxK
      obtain ⟨t, ht, rfl⟩ := mem_of_mem_keys_tapeEntries hx
      exact ⟨t, hxK, hv.clean.root₁ _ t ht hxK⟩
    have hE₂ : ∀ (t₁ : Tr₁) (t₂ : Tr₂), ∀ x ∈ (F.tape₂ v t₁ t₂).keys, x ∈ K.keys → Bad t₁ := by
      intro t₁ t₂ x hx hxK
      obtain ⟨t, ht, rfl⟩ := mem_of_mem_keys_tapeEntries hx
      exact ⟨t, hxK, hv.clean.root₂ _ _ t ht hxK⟩
    have hE₃ : ∀ (t₁ : Tr₁) (t₂ : Tr₂) (σ : Fin (m₁ + m₂) → Option Salt),
        ∀ x ∈ (F.tape₃ v t₁ t₂ σ).keys, x ∈ K.keys → Bad t₁ := by
      intro t₁ t₂ σ x hx hxK
      obtain ⟨t, ht, rfl⟩ := mem_of_mem_keys_tapeEntries hx
      exact ⟨t, hxK, hv.root₃ _ _ _ t ht hxK⟩
    have hc₁ : ∀ (t₁ : Tr₁) (j : ι), OracleSpec.Log.count (F.tape₁ v t₁) j ≤
        if j = τ then n₁ else 0 := fun t₁ j => by
      refine (count_tapeEntries_le _ _ j).trans ?_
      split_ifs <;> omega
    have h := treeStage_junkHit_le hT₁ (E := F.tape₁ v)
      (k := fun d₁ t₁ => treeStage ℓ F.tree₂ (F.tape₂ v t₁) fun d₂ t₂ =>
        openStage F v (Fin.append d₁ d₂) (F.tape₃ v t₁ t₂) fun _ => ProgComp.pure ())
      hc₁ L K hL Bad
      (ε₂ := ν₂ + (((m₁ + m₂) * qK ℓ + (m₁ + m₂).choose 2 : ℕ) : ℝ≥0∞) / Fintype.card Salt)
      hE₁ (fun d₁ t₁ L₂ hL₂ hB => by
        have h₂ := treeStage_junkHit_le hT₂ (E := F.tape₂ v t₁)
          (k := fun d₂ t₂ =>
            openStage F v (Fin.append d₁ d₂) (F.tape₃ v t₁ t₂) fun _ => ProgComp.pure ())
          (e := fun j => if j = τ then (F.coins₂ v).length else 0)
          (fun t j => count_tapeEntries_le _ _ j) L₂ K hL₂ (fun _ => False)
          (ε₂ := (((m₁ + m₂) * qK ℓ + (m₁ + m₂).choose 2 : ℕ) : ℝ≥0∞) / Fintype.card Salt)
          (fun t₂ x hx hxK => hB (hE₂ t₁ t₂ x hx hxK))
          (fun d₂ t₂ L₃ _ _ => openStage_junkHit_le henc v rows hrows₁ _ _ L₃ K (hK ℓ)
            fun σ x hx hxK => hB (hE₃ t₁ t₂ σ x hx hxK))
        refine h₂.trans ?_
        simp only [Set.ofPred_false, measure_empty, add_zero]
        exact add_le_add (htree₂ L₂ K hL₂ hK) le_rfl)
    exact h

/-- A fixed cache `K` rarely holds an entry of a discarded attempt with an early opening whose
view is in order for `K`: with probability at most
`ν₁ + qK τ * ρ + (ν₂ + ((m₁ + m₂) * qK ℓ + C(m₁ + m₂, 2)) / |Salt|)`, wherever the attempt
stopped. The last term is for the salted columns that an attempt which fails after the first
opening leaves in the cache. -/
theorem fsJunk₃_junkHit_le_of_clean (henc : ∀ row, Function.Injective fun a => F.enc a row)
    {n₁ : ℕ} {qT₁ qT₂ qL qK : ι → ℕ}
    (hT₁ : ∀ d, (F.tree₁ d).QueryBound qT₁) (hT₂ : ∀ d, (F.tree₂ d).QueryBound qT₂)
    (rootOf : spec.domain τ → R₁) {ν₁ ν₂ ρ : ℝ≥0∞}
    (htree₁ : StageGuess ℓ F.tree₁ qL qK ν₁)
    (htree₂ : StageGuess ℓ F.tree₂
      (fun j => qL j + (qT₁ j + if j = τ then n₁ else 0)) qK ν₂)
    (hroot : ∀ L : spec.Log, (∀ j, L.count j ≤ qL j) → ∀ r₀ : R₁,
      ((uniform (Fin m₁ → spec.range ℓ)).bind fun d => (F.tree₁ d).runRandom L).toOuterMeasure
        {z | F.root₁ z.1 = r₀} ≤ ρ)
    (v : V) (rows : Fin (m₁ + m₂) → Row) (hrows₁ : F.openedRow₁ v = fun j _ => rows j)
    (hb₁ : (F.coins₁ v).length ≤ n₁) (st : Option (ℕ ⊕ ℕ)) {L K : spec.Log}
    (hL : ∀ j, L.count j ≤ qL j) (hK : ∀ j, K.count j ≤ qK j)
    (hv : ViewClean₃ F rootOf v K) :
    ((fsJunk₃ F st v).run L).toOuterMeasure (junkHit L K) ≤
      ν₁ + qK τ * ρ + (ν₂ + (((m₁ + m₂) * qK ℓ + (m₁ + m₂).choose 2 : ℕ) : ℝ≥0∞) /
        Fintype.card Salt) := by
  refine (fsJunk₃_junkHit_le_hit henc hT₁ hT₂ rootOf htree₂ v rows hrows₁ hb₁ st hL hK
    hv).trans (add_le_add (add_le_add (htree₁ L K hL hK) ?_) le_rfl)
  refine (prior_hit_prob_le _ (fun z : Tr₁ × spec.Log => F.root₁ z.1) τ rootOf ρ
    (hroot L hL) K).trans ?_
  gcongr
  exact hK τ

/-- **A discarded attempt with an early opening is hidden on average.** If the view of an
honest attempt is out of order for a cache within `qK` with probability at most `σ`
(`OpenClean`), then a fixed cache holds an entry of a discarded attempt with probability at most
`ν₁ + qK τ * ρ + (ν₂ + ((m₁ + m₂) * qK ℓ + C(m₁ + m₂, 2)) / |Salt|) + σ`, on average over the
blocks of the attempt. -/
theorem openJunkGuess_of_root (P : FSProver₃ F Ω) (S : OpenRules Ω (spec.range τ))
    (good : V → Bool) (henc : ∀ row, Function.Injective fun a => F.enc a row)
    {qT₁ qT₂ qL qK : ι → ℕ}
    (hT₁ : ∀ d, (F.tree₁ d).QueryBound qT₁) (hT₂ : ∀ d, (F.tree₂ d).QueryBound qT₂)
    (rootOf : spec.domain τ → R₁) {ν₁ ν₂ ρ σ : ℝ≥0∞}
    (htree₁ : StageGuess ℓ F.tree₁ qL qK ν₁)
    (htree₂ : StageGuess ℓ F.tree₂
      (fun j => qL j + (qT₁ j + if j = τ then S.N₁ else 0)) qK ν₂)
    (hroot : ∀ L : spec.Log, (∀ j, L.count j ≤ qL j) → ∀ r₀ : R₁,
      ((uniform (Fin m₁ → spec.range ℓ)).bind fun d => (F.tree₁ d).runRandom L).toOuterMeasure
        {z | F.root₁ z.1 = r₀} ≤ ρ)
    (hclean : OpenClean P S rootOf qK σ) :
    OpenJunkGuess P S good qL qK (ν₁ + qK τ * ρ +
      (ν₂ + (((m₁ + m₂) * qK ℓ + (m₁ + m₂).choose 2 : ℕ) : ℝ≥0∞) / Fintype.card Salt) +
        σ) := by
  classical
  intro ω L K hL hK
  have hpt : ∀ b : Tapes₃ (spec.range τ) S.N₁ S.N₂ S.N₃,
      (if good (openViewOf P S ω b) then 0
        else ((fsJunk₃ F (S.stopOf ω b) (openViewOf P S ω b)).run L).toOuterMeasure
          (junkHit L K)) ≤
        ({b | ¬ViewClean₃ F rootOf (openViewOf P S ω b) K} :
          Set (Tapes₃ (spec.range τ) S.N₁ S.N₂ S.N₃)).indicator (fun _ => 1) b +
        (ν₁ + qK τ * ρ + (ν₂ + (((m₁ + m₂) * qK ℓ + (m₁ + m₂).choose 2 : ℕ) : ℝ≥0∞) /
          Fintype.card Salt)) := by
    intro b
    split_ifs
    · exact zero_le
    by_cases hv : ViewClean₃ F rootOf (openViewOf P S ω b) K
    · exact (fsJunk₃_junkHit_le_of_clean henc hT₁ hT₂ rootOf htree₁ htree₂ hroot _ _
        (funext₂ (P.openedRow₁_view ω _ _ _)) (openViewOf_coins_length_le P S ω b).1 _ hL hK
        hv).trans le_add_self
    · rw [Set.indicator_of_mem (show b ∈ {b : Tapes₃ (spec.range τ) S.N₁ S.N₂ S.N₃ |
        ¬ViewClean₃ F rootOf (openViewOf P S ω b) K} from hv)]
      exact (toOuterMeasure_apply_le_one _ _).trans le_self_add
  have hσ := hclean ω K hK
  rw [← expect_indicator] at hσ
  refine (expect_mono fun b _ => hpt b).trans ?_
  simp only [expect_add, expect_const]
  refine (add_le_add hσ le_rfl).trans (le_of_eq ?_)
  ring

end Guess

end PQZcash.Hinoki.ZK
