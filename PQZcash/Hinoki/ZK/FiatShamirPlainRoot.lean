module

public import PQZcash.Hinoki.ZK.FiatShamirOpenRoot
public import PQZcash.Hinoki.ZK.FiatShamirPlainForget

@[expose] public section

/-!
# The programming inputs of the game without salts at level 0, from the first root

`fiatShamir_plain_forget_error_bound` takes four bounds as hypotheses. This file derives three
of them, `PlainPassFail` (through `PlainTreeFail`), `PlainSimFail` and `PlainJunkGuess`, from the
freshness of the first root, as `FiatShamirOpenRoot.lean` does for the salted game. The fourth,
`PlainColumnGuess`, is the guess of a closed column of the first tree given the view; it is a
property of the prover and stays an input.

With salts at level 0 the root of the first tree is fresh for every state: its leaf digests are
drawn by the attempt. Without salts the leaf digests `d₁` of the first tree are answers of the
leaf oracle at the columns, and the cache on which the first tree is hashed holds the plain columns
with these answers. For fixed `d₁` the root is not fresh, so `openJunkGuess_of_root` does not apply
to `plainFormat F d₁`. The root is fresh on average over `d₁`, and that is what this file uses:

* `runRandom_frame`: a computation that never asks the leaf oracle runs from a cache with extra
  leaf entries as it runs without them, with the extra entries kept under what it adds. So the
  first tree, hashed on the cache that holds the plain columns, has the law of its root and of its
  new entries on the cache without them (`runRandom_frame_fst`, `runRandom_frame_new_le`).
* `plainPass_fail_avg_le`: on a view in order for the cache, the attempt of `plainFormat F d₁` on
  the cache with leaf entries `E d₁` installed fails with probability at most
  `q τ * ρ + (m₂ * (q ℓ + m₁) + C(m₂, 2)) / |Salt|` on average over `d₁`.
* `plainTreeFail_of_root`, `plainSimFail_of_root`, `plainJunkGuess_of_root`: the three inputs.
  The plain columns themselves add a term for a column that the cache holds, or two equal columns,
  on average over the state (`plainColumns_mem_keys_prob_le`, `plainLeaves_fail_prob_le`).
* `fiatShamir_plain_root_error_bound`: `fiatShamir_plain_forget_error_bound` with these three
  inputs discharged. What remains is the interactive simulator (`hint`) and `PlainColumnGuess`.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open MeasureTheory
open scoped ENNReal

universe uι ud

/-! ## A run that never asks an oracle does not see its entries -/

section Frame

variable {ι : Type uι} {spec : OracleSpec.{uι, ud, 0} ι} [DecidableEq ι]
  [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)] {α : Type}

/-- The cache of a run that started from `N ++ L`, with the entries `E` put back between what the
run and `N` added and the cache `L`. -/
def frameLog (E L log : spec.Log) : spec.Log :=
  log.take (log.length - L.length) ++ (E ++ L)

/-- **A run that never asks an oracle does not see its entries.** If `A` never asks the oracle
`ℓ` (its budget there is `0`) and every entry of `E` is of `ℓ`, then a run of `A` from
`N ++ (E ++ L)` is a run from `N ++ L` with `E` put back under the new entries: the lookups of
`A` find the same answers in both caches. -/
theorem runRandom_frame {ℓ : ι} {A : MultiOracleComp spec α} {q : ι → ℕ} (hA : A.QueryBound q)
    (hq : q ℓ = 0) {E : spec.Log} (hE : ∀ x ∈ E.keys, x.1 = ℓ) (L N : spec.Log) :
    A.runRandom (N ++ (E ++ L)) =
      (A.runRandom (N ++ L)).map fun z => (z.1, frameLog E L z.2) := by
  induction hA generalizing N with
  | pure a q =>
    rw [MultiOracleComp.runRandom, MultiOracleComp.runRandom, PMF.pure_map]
    simp [frameLog]
  | @query i t k q _ ih =>
    have hi : i ≠ ℓ := by
      rintro rfl
      simp at hq
    have hq' : q ℓ = 0 := by rwa [Function.update_of_ne hi.symm] at hq
    have hE' : E.dlookup ⟨i, t⟩ = none :=
      List.dlookup_eq_none.mpr fun h => hi (hE _ h)
    have hlook : (N ++ (E ++ L)).dlookup ⟨i, t⟩ = (N ++ L).dlookup ⟨i, t⟩ := by
      simp only [List.dlookup_append, hE', Option.none_or]
    rw [MultiOracleComp.runRandom, MultiOracleComp.runRandom, hlook]
    cases (N ++ L).dlookup ⟨i, t⟩ with
    | some r => exact ih r hq' N
    | none =>
      dsimp only
      rw [PMF.map_bind]
      exact congrArg _ (funext fun r => ih r hq' (_ :: N))

/-- The result of a run that never asks the oracle `ℓ` has the same law on a cache with extra
entries of `ℓ`. -/
theorem runRandom_frame_fst {ℓ : ι} {A : MultiOracleComp spec α} {q : ι → ℕ}
    (hA : A.QueryBound q) (hq : q ℓ = 0) {E : spec.Log} (hE : ∀ x ∈ E.keys, x.1 = ℓ)
    (L : spec.Log) (P : α → Prop) :
    (A.runRandom (E ++ L)).toOuterMeasure {z | P z.1} =
      (A.runRandom L).toOuterMeasure {z | P z.1} := by
  have h := runRandom_frame hA hq hE L []
  simp only [List.nil_append] at h
  rw [h, PMF.toOuterMeasure_map_apply]
  rfl

/-- A run that never asks the oracle `ℓ` adds an input that a fixed cache `K` holds with no
greater probability on a cache with extra entries of `ℓ`. -/
theorem runRandom_frame_new_le {ℓ : ι} {A : MultiOracleComp spec α} {q : ι → ℕ}
    (hA : A.QueryBound q) (hq : q ℓ = 0) {E : spec.Log} (hE : ∀ x ∈ E.keys, x.1 = ℓ)
    (L K : spec.Log) :
    (A.runRandom (E ++ L)).toOuterMeasure
        {z | ∃ x ∈ z.2.keys, x ∉ (E ++ L).keys ∧ x ∈ K.keys} ≤
      (A.runRandom L).toOuterMeasure {z | ∃ x ∈ z.2.keys, x ∉ L.keys ∧ x ∈ K.keys} := by
  have h := runRandom_frame hA hq hE L []
  simp only [List.nil_append] at h
  rw [h, PMF.toOuterMeasure_map_apply]
  refine measure_mono fun z hz => ?_
  obtain ⟨x, hx, hxEL, hxK⟩ := hz
  have hxL : x ∉ L.keys := fun hmem => hxEL (by simp [List.keys_append, hmem])
  refine ⟨x, ?_, hxL, hxK⟩
  simp only [frameLog, List.keys_append, List.mem_append] at hx
  rcases hx with hx | hx | hx
  · rw [List.keys, List.mem_map] at hx ⊢
    obtain ⟨e, he, rfl⟩ := hx
    exact ⟨e, List.mem_of_mem_take he, rfl⟩
  · exact absurd (by simp [List.keys_append, hx]) hxEL
  · exact absurd hx hxL

end Frame

/-! ## The first tree on average over its digests -/

section Root

variable {ι : Type uι} {spec : OracleSpec.{uι, ud, 0} ι} {τ ℓ : ι}
  {Salt Row V Tr₁ Tr₂ R₁ R₂ Out : Type} {m₁ m₂ : ℕ}
  {F : FSFormat₃ spec τ ℓ Salt Row V Tr₁ Tr₂ R₁ R₂ Out m₁ m₂} {Ω : Type}
  [Fintype Salt] [Nonempty Salt] [∀ i, Fintype (spec.range i)] [∀ i, Nonempty (spec.range i)]
  [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)]

omit [Fintype Salt] [Nonempty Salt] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)] [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] in
/-- A view in order for a cache in `F` is in order for it in `plainFormat F d₁`: the transcript
inputs of `plainFormat F d₁` are those of `F`, with no salt in the third stage. -/
theorem ViewClean₃.plain {rootOf : spec.domain τ → R₁} {v : V} {K : spec.Log}
    (h : ViewClean₃ F rootOf v K) (d₁ : Fin m₁ → spec.range ℓ) :
    ViewClean₃ (plainFormat F d₁) rootOf v K where
  clean := ⟨h.clean.nodup₁, h.clean.nodup₂, h.clean.disj, h.clean.root₁, h.clean.root₂⟩
  nodup₃ t₁ t₂ _ := h.nodup₃ t₁ t₂ _
  disj₁₃ r₁ t₁ t₂ _ := h.disj₁₃ r₁ t₁ t₂ _
  disj₂₃ r₁ r₂ t₁ t₂ _ := h.disj₂₃ r₁ r₂ t₁ t₂ _
  root₃ t₁ t₂ _ := h.root₃ t₁ t₂ _

omit [Fintype Salt] [Nonempty Salt] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)] [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] in
/-- A view in order for a cache is in order for the cache with extra entries of oracles other
than the transcript oracle: the order reads only the transcript entries. -/
theorem ViewClean₃.append {rootOf : spec.domain τ → R₁} {v : V} {K N : spec.Log}
    (h : ViewClean₃ F rootOf v K) (hN : ∀ x ∈ N.keys, x.1 ≠ τ) :
    ViewClean₃ F rootOf v (N ++ K) := by
  have hmem : ∀ t, (⟨τ, t⟩ : spec.Query) ∈ (N ++ K).keys → (⟨τ, t⟩ : spec.Query) ∈ K.keys := by
    intro t ht
    rw [List.keys_append, List.mem_append] at ht
    rcases ht with ht | ht
    · exact absurd rfl (hN _ ht)
    · exact ht
  exact ⟨⟨h.clean.nodup₁, h.clean.nodup₂, h.clean.disj,
    fun r₁ t ht hK => h.clean.root₁ r₁ t ht (hmem t hK),
    fun r₁ r₂ t ht hK => h.clean.root₂ r₁ r₂ t ht (hmem t hK)⟩,
    h.nodup₃, h.disj₁₃, h.disj₂₃, fun t₁ t₂ σ t ht hK => h.root₃ t₁ t₂ σ t ht (hmem t hK)⟩

omit [∀ i, Fintype (spec.range i)] [∀ i, Nonempty (spec.range i)]
  [∀ i, DecidableEq (spec.domain i)] in
/-- Entries all of one oracle `ℓ`, at most `m` of them, add at most `m` to the count of `ℓ` and
nothing to the others. -/
theorem count_le_of_keys {E : spec.Log} {m : ℕ} (hE : ∀ x ∈ E.keys, x.1 = ℓ)
    (hEc : E.count ℓ ≤ m) (j : ι) : E.count j ≤ if j = ℓ then m else 0 := by
  split_ifs with hj
  · exact hj ▸ hEc
  · refine (List.countP_eq_zero.mpr fun e he hej => hj ?_).le
    have := hE e.1 (List.mem_keys_of_mem he)
    simp only [decide_eq_true_eq] at hej
    exact hej ▸ this

/-- **The attempt of `plainFormat F d₁` rarely fails, on average over `d₁`.** On a view that is
in order for a cache `L` within `q`, install the entries `E d₁` of the leaf oracle (at most `m₁`)
and run `fsPass₃` of `plainFormat F d₁`. On average over uniform `d₁` this fails with probability
at most `q τ * ρ + (m₂ * (q ℓ + m₁) + C(m₂, 2)) / |Salt|` (with `0 + m₂` for `m₂`), where `ρ`
bounds the chance that the first root on fresh digests equals a fixed value: the first tree never
asks the leaf oracle, so its root on the cache with `E d₁` has its law on `L`
(`runRandom_frame_fst`), and it is fresh because `d₁` is. A failed installation counts as `0`. -/
theorem plainPass_fail_avg_le
    (henc : ∀ row, Function.Injective fun a => F.enc a row) (hτℓ : τ ≠ ℓ) {qT₁ qT₂ : ι → ℕ}
    (hT₁ : ∀ d, (F.tree₁ d).QueryBound qT₁) (hTτ₁ : qT₁ τ = 0) (hTℓ₁ : qT₁ ℓ = 0)
    (hT₂ : ∀ d, (F.tree₂ d).QueryBound qT₂) (hTτ₂ : qT₂ τ = 0) (hTℓ₂ : qT₂ ℓ = 0)
    (rootOf : spec.domain τ → R₁) {q : ι → ℕ} {ρ : ℝ≥0∞}
    (hroot : ∀ L : spec.Log, (∀ j, L.count j ≤ q j) → ∀ r₀ : R₁,
      ((uniform (Fin m₁ → spec.range ℓ)).bind fun d => (F.tree₁ d).runRandom L).toOuterMeasure
        {z | F.root₁ z.1 = r₀} ≤ ρ)
    (v : V) (rows : Fin (0 + m₂) → Row)
    (hrows : ∀ d₁, (plainFormat F d₁).openedRow v = fun j _ => rows j)
    (E : (Fin m₁ → spec.range ℓ) → spec.Log) (hE : ∀ d, ∀ x ∈ (E d).keys, x.1 = ℓ)
    (hEc : ∀ d, (E d).count ℓ ≤ m₁)
    {L : spec.Log} (hL : ∀ j, L.count j ≤ q j) (hv : ViewClean₃ F rootOf v L) :
    expect (uniform (Fin m₁ → spec.range ℓ)) (fun d₁ =>
      (ProgComp.installAll (E d₁) L).elim 0 fun L' =>
        ((fsPass₃ (plainFormat F d₁) v).run L').toOuterMeasure {none}) ≤
      q τ * ρ + (((0 + m₂) * (q ℓ + m₁) + (0 + m₂).choose 2 : ℕ) : ℝ≥0∞) /
        Fintype.card Salt := by
  classical
  let Hit : Set (Tr₁ × spec.Log) :=
    {z | ∃ t, (⟨τ, t⟩ : spec.Query) ∈ L.keys ∧ rootOf t = F.root₁ z.1}
  have hpt : ∀ d₁, (ProgComp.installAll (E d₁) L).elim 0 (fun L' =>
      ((fsPass₃ (plainFormat F d₁) v).run L').toOuterMeasure {none}) ≤
      ((F.tree₁ d₁).runRandom L).toOuterMeasure Hit +
        (((0 + m₂) * (q ℓ + m₁) + (0 + m₂).choose 2 : ℕ) : ℝ≥0∞) / Fintype.card Salt := by
    intro d₁
    cases hI : ProgComp.installAll (E d₁) L with
    | none => exact zero_le
    | some L' =>
      obtain ⟨-, -, rfl⟩ := ProgComp.fresh_of_installAll hI
      dsimp only [Option.elim]
      have hE' : ∀ x ∈ (E d₁).reverse.keys, x.1 = ℓ := fun x hx =>
        hE d₁ x (by simpa [List.keys] using hx)
      have hL' : ∀ j, OracleSpec.Log.count ((E d₁).reverse ++ L) j ≤
          q j + if j = ℓ then m₁ else 0 := by
        intro j
        rw [count_append, count_reverse]
        have := count_le_of_keys (hE d₁) (hEc d₁) j
        have := hL j
        omega
      have hv' : ViewClean₃ (plainFormat F d₁) rootOf v ((E d₁).reverse ++ L) :=
        (hv.plain d₁).append fun x hx => by rw [hE' x hx]; exact hτℓ.symm
      have h := fsPass₃_fail_le_hit (F := plainFormat F d₁) henc hτℓ (fun _ => hT₁ d₁) hTτ₁
        hTℓ₁ hT₂ hTτ₂ hTℓ₂ rootOf v rows (funext₂ fun j h => absurd h (Finset.notMem_empty j))
        (hrows d₁) hL' hv'
      refine h.trans (add_le_add (le_of_eq ?_) (le_of_eq ?_))
      · rw [show (fun d : Fin 0 → spec.range ℓ =>
            ((plainFormat F d₁).tree₁ d).runRandom ((E d₁).reverse ++ L)) =
            fun _ => (F.tree₁ d₁).runRandom ((E d₁).reverse ++ L) from rfl, PMF.bind_const]
        have hset : {z : Tr₁ × spec.Log | ∃ t, (⟨τ, t⟩ : spec.Query) ∈
            ((E d₁).reverse ++ L).keys ∧ rootOf t = (plainFormat F d₁).root₁ z.1} =
            {z | (fun t₁ => ∃ t, (⟨τ, t⟩ : spec.Query) ∈ L.keys ∧ rootOf t = F.root₁ t₁)
              z.1} := by
          ext z
          simp only [Set.mem_ofPred_eq, List.keys_append, List.mem_append]
          refine exists_congr fun t => and_congr_left fun _ => or_iff_right fun ht => ?_
          exact hτℓ (hE' _ ht)
        exact (congrArg (fun s => ((F.tree₁ d₁).runRandom ((E d₁).reverse ++ L)).toOuterMeasure
          s) hset).trans (runRandom_frame_fst (hT₁ d₁) hTℓ₁ hE' L
            fun t₁ => ∃ t, (⟨τ, t⟩ : spec.Query) ∈ L.keys ∧ rootOf t = F.root₁ t₁)
      · simp
  refine (expect_mono fun d₁ _ => hpt d₁).trans ?_
  rw [expect_add, expect_const]
  refine add_le_add ?_ le_rfl
  have he : (expect (uniform (Fin m₁ → spec.range ℓ)) fun d₁ =>
      ((F.tree₁ d₁).runRandom L).toOuterMeasure Hit) =
      ((uniform (Fin m₁ → spec.range ℓ)).bind fun d => (F.tree₁ d).runRandom L).toOuterMeasure
        Hit := by
    rw [← expect_indicator, expect_bind]
    simp only [expect_indicator]
  rw [he]
  refine (prior_hit_prob_le _ (fun z : Tr₁ × spec.Log => F.root₁ z.1) τ rootOf ρ
    (hroot L hL) L).trans ?_
  gcongr
  exact hL τ

/-! ## The three inputs -/

omit [Fintype Salt] [Nonempty Salt] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)] [∀ i, DecidableEq (spec.domain i)] in
/-- The entries at some positions of the leaf oracle are entries of the leaf oracle, as many as
the positions. -/
theorem entriesAt_keys_count {n : ℕ} (J : List (Fin n)) (x : Fin n → spec.domain ℓ)
    (d : Fin n → spec.range ℓ) :
    (∀ y ∈ (entriesAt ℓ J x d).keys, y.1 = ℓ) ∧
      OracleSpec.Log.count (entriesAt ℓ J x d) ℓ = J.length := by
  refine ⟨fun y hy => ?_, by simp [count_entriesAt]⟩
  obtain ⟨j, -, rfl⟩ := mem_keys_entriesAt.mp hy
  rfl

omit [Fintype Salt] [Nonempty Salt] [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] in
/-- The expectation over a draw of the plain game: over the state and the tapes, then over the
digests of the first tree. -/
theorem expect_plainDraw (S : OpenRules Ω (spec.range τ)) (μ : PMF Ω)
    (f : Ω × Tapes₃ (spec.range τ) S.N₁ S.N₂ S.N₃ × (Fin m₁ → spec.range ℓ) → ℝ≥0∞) :
    expect (plainDraw S μ) f = expect (openDraw S μ) fun x =>
      expect (uniform (Fin m₁ → spec.range ℓ)) fun d => f (x.1, x.2, d) := by
  rw [plainDraw, expect_bind]
  simp only [expect_map]

omit [Fintype Salt] [Nonempty Salt] [∀ i, DecidableEq (spec.domain i)] in
/-- On average over the state and the tapes, the view of an attempt is out of order for a fixed
cache within `q` with probability at most `σ` (`OpenClean`). -/
theorem openClean_expect_le (P : FSProver₃ F Ω) (S : OpenRules Ω (spec.range τ)) (μ : PMF Ω)
    (rootOf : spec.domain τ → R₁) {q : ι → ℕ} {σ : ℝ≥0∞} (hclean : OpenClean P S rootOf q σ)
    {K : spec.Log} (hK : ∀ j, K.count j ≤ q j) :
    expect (openDraw S μ) (fun x =>
      ({x | ¬ViewClean₃ F rootOf (openViewOf P S x.1 x.2) K} :
        Set (Ω × Tapes₃ (spec.range τ) S.N₁ S.N₂ S.N₃)).indicator (fun _ => 1) x) ≤ σ := by
  rw [openDraw, expect_bind]
  refine (expect_mono fun ω _ => ?_).trans_eq (expect_const _ σ)
  rw [expect_map]
  refine le_of_eq_of_le ?_ (hclean ω K hK)
  rw [← expect_indicator]
  rfl

omit [Fintype Salt] [Nonempty Salt] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)] [∀ i, DecidableEq (spec.domain i)] in
/-- **The plain columns of the state are rarely in a fixed cache.** Some column of the first tree
has its leaf input in a cache with `k` leaf entries with probability at most `m₁ * k * δv`, where
`δv` bounds the chance that one input is a given value. -/
theorem plainColumns_mem_keys_prob_le (μ : PMF Ω) (x : Ω → Fin m₁ → spec.domain ℓ) {δv : ℝ≥0∞}
    (hv : ∀ j y, μ.toOuterMeasure {ω | x ω j = y} ≤ δv) (K : spec.Log) {k : ℕ}
    (hK : K.count ℓ ≤ k) :
    μ.toOuterMeasure {ω | ∃ j, (⟨ℓ, x ω j⟩ : spec.Query) ∈ K.keys} ≤ m₁ * k * δv := by
  have hsub : {ω | ∃ j, (⟨ℓ, x ω j⟩ : spec.Query) ∈ K.keys} ⊆
      ⋃ j ∈ (Finset.univ : Finset (Fin m₁)), {ω | (⟨ℓ, x ω j⟩ : spec.Query) ∈ K.keys} := by
    rintro ω ⟨j, hj⟩
    exact Set.mem_biUnion (Finset.mem_univ j) hj
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  calc ∑ j : Fin m₁, μ.toOuterMeasure {ω | (⟨ℓ, x ω j⟩ : spec.Query) ∈ K.keys}
      ≤ ∑ _j : Fin m₁, (k : ℝ≥0∞) * δv := Finset.sum_le_sum fun j _ =>
        (plainLeaf_mem_keys_prob_le μ (fun ω => x ω j) (hv j) K).trans
          (mul_le_mul_left (by exact_mod_cast hK) _)
    _ = m₁ * k * δv := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

omit [Fintype Salt] [Nonempty Salt] in
/-- Programming entries and then running `k` hits a fixed cache `K` only if `K` holds one of the
entries, or the run of `k` on the cache with the entries installed hits `K`. -/
theorem programAll_junkHit_le (E : spec.Log) (k : ProgComp spec Unit) (L K : spec.Log) :
    ((ProgComp.programAll E k).run L).toOuterMeasure (junkHit L K) ≤
      ({K' : spec.Log | ∃ x ∈ E.keys, x ∈ K'.keys}).indicator (fun _ => 1) K +
        (ProgComp.installAll E L).elim 0 fun L' => (k.run L').toOuterMeasure (junkHit L' K) := by
  rw [ProgComp.run_programAll]
  cases hI : ProgComp.installAll E L with
  | none =>
    refine le_of_eq_of_le ?_ zero_le
    rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
    intro o ho hmem
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp ho
    obtain ⟨y, hy, -⟩ := hmem
    exact absurd hy (by simp)
  | some L' =>
    dsimp only [Option.elim]
    obtain ⟨-, -, rfl⟩ := ProgComp.fresh_of_installAll hI
    by_cases hK : ∃ x ∈ E.keys, x ∈ K.keys
    · rw [Set.indicator_of_mem (show K ∈ {K' : spec.Log | ∃ x ∈ E.keys, x ∈ K'.keys} from hK)]
      exact (toOuterMeasure_apply_le_one _ _).trans le_self_add
    · refine (measure_mono fun o ho => ?_).trans le_add_self
      obtain ⟨y, hy, x, hx, hxL, hxK⟩ := ho
      refine ⟨y, hy, x, hx, fun hmem => ?_, hxK⟩
      rw [List.keys_append, List.mem_append] at hmem
      rcases hmem with hmem | hmem
      · exact hK ⟨x, by simpa [List.keys] using hmem, hxK⟩
      · exact hxL hmem

/-- **`PlainTreeFail` from the first root.** If the view of an honest attempt is out of order for
a cache within `q` with probability at most `σ` (`OpenClean`, for `F`), and the first root on
fresh digests equals a fixed value with probability at most `ρ`, then once the plain columns are
installed the rest of a programmed attempt fails with probability at most
`q τ * ρ + (m₂ * (q ℓ + m₁) + C(m₂, 2)) / |Salt| + σ` on average over the draw. The root of the
first tree is fresh because its digests `d₁` are drawn with the attempt
(`plainPass_fail_avg_le`). -/
theorem plainTreeFail_of_root (leaf₀ : Row → spec.domain ℓ) (P : FSProver₃ F Ω)
    (S : OpenRules Ω (spec.range τ)) (μ : PMF Ω)
    (henc : ∀ row, Function.Injective fun a => F.enc a row) (hτℓ : τ ≠ ℓ) {qT₁ qT₂ : ι → ℕ}
    (hT₁ : ∀ d, (F.tree₁ d).QueryBound qT₁) (hTτ₁ : qT₁ τ = 0) (hTℓ₁ : qT₁ ℓ = 0)
    (hT₂ : ∀ d, (F.tree₂ d).QueryBound qT₂) (hTτ₂ : qT₂ τ = 0) (hTℓ₂ : qT₂ ℓ = 0)
    (rootOf : spec.domain τ → R₁) {q : ι → ℕ} {ρ σ : ℝ≥0∞}
    (hroot : ∀ L : spec.Log, (∀ j, L.count j ≤ q j) → ∀ r₀ : R₁,
      ((uniform (Fin m₁ → spec.range ℓ)).bind fun d => (F.tree₁ d).runRandom L).toOuterMeasure
        {z | F.root₁ z.1 = r₀} ≤ ρ)
    (hclean : OpenClean P S rootOf q σ) :
    PlainTreeFail leaf₀ P S μ q (q τ * ρ +
      (((0 + m₂) * (q ℓ + m₁) + (0 + m₂).choose 2 : ℕ) : ℝ≥0∞) / Fintype.card Salt + σ) := by
  classical
  intro L hL
  rw [expect_plainDraw]
  have hpt : ∀ x : Ω × Tapes₃ (spec.range τ) S.N₁ S.N₂ S.N₃,
      (expect (uniform (Fin m₁ → spec.range ℓ)) fun d =>
        (ProgComp.installAll (plainEntries leaf₀ (P.rows₁ x.1) d) L).elim 0 fun L' =>
          ((fsPass₃ (plainFormat F d) (openViewOf P S x.1 x.2)).run L').toOuterMeasure {none}) ≤
      ({x | ¬ViewClean₃ F rootOf (openViewOf P S x.1 x.2) L} :
        Set (Ω × Tapes₃ (spec.range τ) S.N₁ S.N₂ S.N₃)).indicator (fun _ => 1) x +
        (q τ * ρ + (((0 + m₂) * (q ℓ + m₁) + (0 + m₂).choose 2 : ℕ) : ℝ≥0∞) /
          Fintype.card Salt) := by
    intro x
    by_cases hv : ViewClean₃ F rootOf (openViewOf P S x.1 x.2) L
    · refine le_trans ?_ le_add_self
      exact plainPass_fail_avg_le henc hτℓ hT₁ hTτ₁ hTℓ₁ hT₂ hTτ₂ hTℓ₂ rootOf hroot _
        (Fin.append (Fin.elim0 : Fin 0 → Row) (P.rows₂ x.1 (S.cut₁ x.1 x.2)))
        (fun d₁ => funext₂ ((plainProver P d₁).openedRow_view x.1 _ _ _))
        (fun d => plainEntries leaf₀ (P.rows₁ x.1) d)
        (fun d => (entriesAt_keys_count _ _ d).1)
        (fun d => ((entriesAt_keys_count _ _ d).2.trans (List.length_finRange)).le) hL hv
    · rw [Set.indicator_of_mem (show x ∈ {x : Ω × Tapes₃ (spec.range τ) S.N₁ S.N₂ S.N₃ |
        ¬ViewClean₃ F rootOf (openViewOf P S x.1 x.2) L} from hv)]
      refine le_trans (expect_le_one fun d _ => ?_) le_self_add
      cases ProgComp.installAll (plainEntries leaf₀ (P.rows₁ x.1) d) L with
      | none => exact zero_le
      | some L' => exact toOuterMeasure_apply_le_one _ _
  refine (expect_mono fun x _ => hpt x).trans ?_
  rw [expect_add, expect_const, add_comm]
  exact add_le_add le_rfl (openClean_expect_le P S μ rootOf hclean hL)

/-- **`PlainSimFail` from the first root.** The simulator's attempt on a passing view programs the
opened plain columns and runs `fsPass₃` of `plainFormat F d₁`. On average over the draw it fails
with probability at most `ε₀ + (q τ * ρ + (m₂ * (q ℓ + m₁) + C(m₂, 2)) / |Salt| + σ)`: an opened
column is in the cache or equals another column (`hrows`, on average over the state; see
`plainLeaves_fail_prob_le`), the view is out of order (`OpenClean`), or the rest fails
(`plainPass_fail_avg_le`). -/
theorem plainSimFail_of_root (leaf₀ : Row → spec.domain ℓ) (P : FSProver₃ F Ω)
    (S : OpenRules Ω (spec.range τ)) (good : V → Bool) (μ : PMF Ω)
    (henc : ∀ row, Function.Injective fun a => F.enc a row) (hτℓ : τ ≠ ℓ) {qT₁ qT₂ : ι → ℕ}
    (hT₁ : ∀ d, (F.tree₁ d).QueryBound qT₁) (hTτ₁ : qT₁ τ = 0) (hTℓ₁ : qT₁ ℓ = 0)
    (hT₂ : ∀ d, (F.tree₂ d).QueryBound qT₂) (hTτ₂ : qT₂ τ = 0) (hTℓ₂ : qT₂ ℓ = 0)
    (rootOf : spec.domain τ → R₁) {q : ι → ℕ} {ε₀ ρ σ : ℝ≥0∞}
    (hrows : ∀ L : spec.Log, (∀ j, L.count j ≤ q j) →
      μ.toOuterMeasure {ω | ¬(Function.Injective (fun j => leaf₀ (P.rows₁ ω j)) ∧
        ∀ j, (⟨ℓ, leaf₀ (P.rows₁ ω j)⟩ : spec.Query) ∉ L.keys)} ≤ ε₀)
    (hroot : ∀ L : spec.Log, (∀ j, L.count j ≤ q j) → ∀ r₀ : R₁,
      ((uniform (Fin m₁ → spec.range ℓ)).bind fun d => (F.tree₁ d).runRandom L).toOuterMeasure
        {z | F.root₁ z.1 = r₀} ≤ ρ)
    (hclean : OpenClean P S rootOf q σ) :
    PlainSimFail leaf₀ P S good μ q (ε₀ + (q τ * ρ +
      (((0 + m₂) * (q ℓ + m₁) + (0 + m₂).choose 2 : ℕ) : ℝ≥0∞) / Fintype.card Salt + σ)) := by
  classical
  intro L hL
  rw [expect_plainDraw]
  let bad : Set Ω := {ω | ¬(Function.Injective (fun j => leaf₀ (P.rows₁ ω j)) ∧
    ∀ j, (⟨ℓ, leaf₀ (P.rows₁ ω j)⟩ : spec.Query) ∉ L.keys)}
  let A : ℝ≥0∞ := q τ * ρ +
    (((0 + m₂) * (q ℓ + m₁) + (0 + m₂).choose 2 : ℕ) : ℝ≥0∞) / Fintype.card Salt
  have hpt : ∀ x : Ω × Tapes₃ (spec.range τ) S.N₁ S.N₂ S.N₃,
      (expect (uniform (Fin m₁ → spec.range ℓ)) fun d =>
        if good (openViewOf P S x.1 x.2) then
          ((plainPass F leaf₀ (openViewOf P S x.1 x.2) d).run L).toOuterMeasure {none}
        else 0) ≤
      bad.indicator (fun _ => 1) x.1 +
        (({x | ¬ViewClean₃ F rootOf (openViewOf P S x.1 x.2) L} :
          Set (Ω × Tapes₃ (spec.range τ) S.N₁ S.N₂ S.N₃)).indicator (fun _ => 1) x + A) := by
    intro x
    -- Per digests: the opened columns fail to install only on `bad`.
    have hd : ∀ d, (if good (openViewOf P S x.1 x.2) then
        ((plainPass F leaf₀ (openViewOf P S x.1 x.2) d).run L).toOuterMeasure {none} else 0) ≤
        bad.indicator (fun _ => 1) x.1 +
          (ProgComp.installAll (plainOpenedEntries F leaf₀ (openViewOf P S x.1 x.2) d) L).elim 0
            fun L' => ((fsPass₃ (plainFormat F d) (openViewOf P S x.1 x.2)).run L').toOuterMeasure
              {none} := by
      intro d
      split_ifs
      · rw [plainPass, ProgComp.run_programAll]
        cases hI : ProgComp.installAll (plainOpenedEntries F leaf₀ (openViewOf P S x.1 x.2) d)
          L with
        | none =>
          have hb : x.1 ∈ bad := by
            rintro ⟨hinj, hfresh⟩
            rw [plainOpenedEntries_openViewOf, ProgComp.installAll_of_fresh
              (nodupKeys_entriesAt hinj (show (plainOpenedList F (openViewOf P S x.1 x.2)).Nodup
                from (List.nodup_finRange _).filter _))
              fun y hy hyL => by
                obtain ⟨j, -, rfl⟩ := mem_keys_entriesAt.mp hy
                exact hfresh j hyL] at hI
            exact absurd hI (by simp)
          rw [Set.indicator_of_mem hb]
          exact (toOuterMeasure_apply_le_one _ _).trans le_self_add
        | some L' => exact le_add_self
      · exact zero_le
    refine (expect_mono fun d _ => hd d).trans ?_
    rw [expect_add, expect_const]
    refine add_le_add le_rfl ?_
    by_cases hv : ViewClean₃ F rootOf (openViewOf P S x.1 x.2) L
    · refine le_trans ?_ le_add_self
      refine plainPass_fail_avg_le henc hτℓ hT₁ hTτ₁ hTℓ₁ hT₂ hTτ₂ hTℓ₂ rootOf hroot _
        (Fin.append (Fin.elim0 : Fin 0 → Row) (P.rows₂ x.1 (S.cut₁ x.1 x.2)))
        (fun d₁ => funext₂ ((plainProver P d₁).openedRow_view x.1 _ _ _))
        (fun d => plainOpenedEntries F leaf₀ (openViewOf P S x.1 x.2) d) (fun d => ?_)
        (fun d => ?_) hL hv
      · rw [plainOpenedEntries_openViewOf]
        exact (entriesAt_keys_count _ _ d).1
      · rw [plainOpenedEntries_openViewOf, (entriesAt_keys_count _ _ d).2, plainOpenedList]
        exact (List.length_filter_le _ _).trans (List.length_finRange).le
    · rw [Set.indicator_of_mem (show x ∈ {x : Ω × Tapes₃ (spec.range τ) S.N₁ S.N₂ S.N₃ |
        ¬ViewClean₃ F rootOf (openViewOf P S x.1 x.2) L} from hv)]
      refine le_trans (expect_le_one fun d _ => ?_) le_self_add
      cases ProgComp.installAll (plainOpenedEntries F leaf₀ (openViewOf P S x.1 x.2) d) L with
      | none => exact zero_le
      | some L' => exact toOuterMeasure_apply_le_one _ _
  refine (expect_mono fun x _ => hpt x).trans ?_
  rw [expect_add, expect_add, expect_const]
  refine add_le_add ?_ ?_
  · rw [openDraw, expect_bind]
    refine le_of_eq_of_le ?_ (hrows L hL)
    rw [← expect_indicator]
    refine congrArg _ (funext fun ω => ?_)
    rw [expect_map]
    exact expect_const _ (bad.indicator (fun _ => 1) ω)
  · rw [add_comm]
    exact add_le_add le_rfl (openClean_expect_le P S μ rootOf hclean hL)

/-- **`PlainJunkGuess` from the first root.** A fixed cache `K` within `qK` holds an entry of a
failed programmed attempt with probability at most
`ε₀ + (ν₁ + qK τ * ρ + (ν₂ + (m₂ * qK ℓ + C(m₂, 2)) / |Salt|) + σ)` on average over the draw:
`K` holds a plain column (`hrowsK`, on average over the state; see `plainColumns_mem_keys_prob_le`),
the view is out of order for `K` (`OpenClean`), the first tree adds an input that `K` holds or has a
root that a transcript entry of `K` holds (`ν₁`, `qK τ * ρ`, on average over its digests `d₁`,
through `runRandom_frame_new_le` and `runRandom_frame_fst`), or `K` holds a new input of the
second tree or a salted column (`fsJunk₃_junkHit_le_hit`). The budget of the second tree counts the
`m₁` plain columns. -/
theorem plainJunkGuess_of_root (leaf₀ : Row → spec.domain ℓ) (P : FSProver₃ F Ω)
    (S : OpenRules Ω (spec.range τ)) (good : V → Bool) (μ : PMF Ω)
    (henc : ∀ row, Function.Injective fun a => F.enc a row) {qT₁ qT₂ qL qK : ι → ℕ}
    (hT₁ : ∀ d, (F.tree₁ d).QueryBound qT₁) (hTℓ₁ : qT₁ ℓ = 0)
    (hT₂ : ∀ d, (F.tree₂ d).QueryBound qT₂) (rootOf : spec.domain τ → R₁)
    {ε₀ ν₁ ν₂ ρ σ : ℝ≥0∞}
    (hrowsK : ∀ K : spec.Log, (∀ j, K.count j ≤ qK j) →
      μ.toOuterMeasure {ω | ∃ j, (⟨ℓ, leaf₀ (P.rows₁ ω j)⟩ : spec.Query) ∈ K.keys} ≤ ε₀)
    (htree₁ : StageGuess ℓ F.tree₁ qL qK ν₁)
    (htree₂ : StageGuess ℓ F.tree₂ (fun j => (qL j + if j = ℓ then m₁ else 0) +
      (qT₁ j + if j = τ then S.N₁ else 0)) qK ν₂)
    (hroot : ∀ L : spec.Log, (∀ j, L.count j ≤ qL j) → ∀ r₀ : R₁,
      ((uniform (Fin m₁ → spec.range ℓ)).bind fun d => (F.tree₁ d).runRandom L).toOuterMeasure
        {z | F.root₁ z.1 = r₀} ≤ ρ)
    (hclean : OpenClean P S rootOf qK σ) :
    PlainJunkGuess leaf₀ P S good μ qL qK (ε₀ + (ν₁ + qK τ * ρ +
      (ν₂ + (((0 + m₂) * qK ℓ + (0 + m₂).choose 2 : ℕ) : ℝ≥0∞) / Fintype.card Salt) + σ)) := by
  classical
  intro L K hL hK
  rw [expect_plainDraw]
  let rowsIn : Set Ω := {ω | ∃ j, (⟨ℓ, leaf₀ (P.rows₁ ω j)⟩ : spec.Query) ∈ K.keys}
  let B : ℝ≥0∞ := ν₁ + qK τ * ρ +
    (ν₂ + (((0 + m₂) * qK ℓ + (0 + m₂).choose 2 : ℕ) : ℝ≥0∞) / Fintype.card Salt)
  let New : Set (Tr₁ × spec.Log) := {z | ∃ x ∈ z.2.keys, x ∉ L.keys ∧ x ∈ K.keys}
  let Bad : Set (Tr₁ × spec.Log) :=
    {z | ∃ t, (⟨τ, t⟩ : spec.Query) ∈ K.keys ∧ rootOf t = F.root₁ z.1}
  have hpt : ∀ x : Ω × Tapes₃ (spec.range τ) S.N₁ S.N₂ S.N₃,
      (expect (uniform (Fin m₁ → spec.range ℓ)) fun d =>
        if good (openViewOf P S x.1 x.2) then 0 else
          ((ProgComp.programAll (plainEntries leaf₀ (P.rows₁ x.1) d)
            (fsJunk₃ (plainFormat F d) (S.stopOf x.1 x.2)
              (openViewOf P S x.1 x.2))).run L).toOuterMeasure (junkHit L K)) ≤
      rowsIn.indicator (fun _ => 1) x.1 +
        (({x | ¬ViewClean₃ F rootOf (openViewOf P S x.1 x.2) K} :
          Set (Ω × Tapes₃ (spec.range τ) S.N₁ S.N₂ S.N₃)).indicator (fun _ => 1) x + B) := by
    intro x
    let v := openViewOf P S x.1 x.2
    have hd : ∀ d, (if good v then 0 else
        ((ProgComp.programAll (plainEntries leaf₀ (P.rows₁ x.1) d)
          (fsJunk₃ (plainFormat F d) (S.stopOf x.1 x.2) v)).run L).toOuterMeasure
            (junkHit L K)) ≤
        rowsIn.indicator (fun _ => 1) x.1 +
          (ProgComp.installAll (plainEntries leaf₀ (P.rows₁ x.1) d) L).elim 0 fun L' =>
            ((fsJunk₃ (plainFormat F d) (S.stopOf x.1 x.2) v).run L').toOuterMeasure
              (junkHit L' K) := by
      intro d
      split_ifs
      · exact zero_le
      refine (programAll_junkHit_le _ _ L K).trans (add_le_add ?_ le_rfl)
      by_cases hk : ∃ y ∈ (plainEntries leaf₀ (P.rows₁ x.1) d).keys, y ∈ K.keys
      · obtain ⟨y, hy, hyK⟩ := hk
        obtain ⟨j, -, rfl⟩ := mem_keys_entriesAt.mp hy
        rw [Set.indicator_of_mem (show x.1 ∈ rowsIn from ⟨j, hyK⟩)]
        exact indicator_one_le_one _ _
      · rw [Set.indicator_of_notMem (show K ∉ {K' : spec.Log |
          ∃ y ∈ (plainEntries leaf₀ (P.rows₁ x.1) d).keys, y ∈ K'.keys} from hk)]
        exact zero_le
    refine (expect_mono fun d _ => hd d).trans ?_
    rw [expect_add, expect_const]
    refine add_le_add le_rfl ?_
    by_cases hv : ViewClean₃ F rootOf v K
    · refine le_trans ?_ le_add_self
      -- Per digests: the first tree on the cache with the plain columns, then the rest.
      have hpd : ∀ d, (ProgComp.installAll (plainEntries leaf₀ (P.rows₁ x.1) d) L).elim 0
          (fun L' => ((fsJunk₃ (plainFormat F d) (S.stopOf x.1 x.2) v).run L').toOuterMeasure
            (junkHit L' K)) ≤
          ((F.tree₁ d).runRandom L).toOuterMeasure New +
            ((F.tree₁ d).runRandom L).toOuterMeasure Bad +
            (ν₂ + (((0 + m₂) * qK ℓ + (0 + m₂).choose 2 : ℕ) : ℝ≥0∞) / Fintype.card Salt) := by
        intro d
        cases hI : ProgComp.installAll (plainEntries leaf₀ (P.rows₁ x.1) d) L with
        | none => exact zero_le
        | some L' =>
          obtain ⟨-, -, rfl⟩ := ProgComp.fresh_of_installAll hI
          dsimp only [Option.elim]
          have hE' : ∀ y ∈ (plainEntries leaf₀ (P.rows₁ x.1) d).reverse.keys, y.1 = ℓ :=
            fun y hy => (entriesAt_keys_count _ _ d).1 y
              (by simpa [List.keys, plainEntries] using hy)
          have hL' : ∀ j, OracleSpec.Log.count ((plainEntries leaf₀ (P.rows₁ x.1) d).reverse ++ L)
              j ≤ qL j + if j = ℓ then m₁ else 0 := by
            intro j
            rw [count_append, count_reverse]
            have hpe := entriesAt_keys_count (ℓ := ℓ) (List.finRange m₁)
              (fun j => leaf₀ (P.rows₁ x.1 j)) d
            have := count_le_of_keys (E := plainEntries leaf₀ (P.rows₁ x.1) d) hpe.1
              (hpe.2.trans List.length_finRange).le j
            have := hL j
            omega
          have h := fsJunk₃_junkHit_le_hit (F := plainFormat F d) henc (fun _ => hT₁ d) hT₂
            rootOf htree₂ v (Fin.append (Fin.elim0 : Fin 0 → Row) (P.rows₂ x.1 (S.cut₁ x.1 x.2)))
            (funext₂ fun j h => absurd h (Finset.notMem_empty j))
            (openViewOf_coins_length_le P S x.1 x.2).1 (S.stopOf x.1 x.2) hL' hK (hv.plain d)
          rw [show (fun d' : Fin 0 → spec.range ℓ => ((plainFormat F d).tree₁ d').runRandom
              ((plainEntries leaf₀ (P.rows₁ x.1) d).reverse ++ L)) =
              fun _ => (F.tree₁ d).runRandom ((plainEntries leaf₀ (P.rows₁ x.1) d).reverse ++ L)
              from rfl, PMF.bind_const] at h
          refine h.trans (add_le_add (add_le_add ?_ (le_of_eq ?_)) le_rfl)
          · exact runRandom_frame_new_le (hT₁ d) hTℓ₁ hE' L K
          · exact runRandom_frame_fst (hT₁ d) hTℓ₁ hE' L
              fun t₁ => ∃ t, (⟨τ, t⟩ : spec.Query) ∈ K.keys ∧ rootOf t = F.root₁ t₁
      refine (expect_mono fun d _ => hpd d).trans ?_
      rw [expect_add, expect_add, expect_const]
      have hex : ∀ T : Set (Tr₁ × spec.Log), (expect (uniform (Fin m₁ → spec.range ℓ)) fun d =>
          ((F.tree₁ d).runRandom L).toOuterMeasure T) =
          ((uniform (Fin m₁ → spec.range ℓ)).bind fun d =>
            (F.tree₁ d).runRandom L).toOuterMeasure T := fun T => by
        rw [← expect_indicator, expect_bind]
        simp only [expect_indicator]
      rw [hex, hex]
      refine add_le_add (add_le_add (htree₁ L K hL hK) ?_) le_rfl
      refine (prior_hit_prob_le _ (fun z : Tr₁ × spec.Log => F.root₁ z.1) τ rootOf ρ
        (hroot L hL) K).trans ?_
      gcongr
      exact hK τ
    · rw [Set.indicator_of_mem (show x ∈ {x : Ω × Tapes₃ (spec.range τ) S.N₁ S.N₂ S.N₃ |
        ¬ViewClean₃ F rootOf (openViewOf P S x.1 x.2) K} from hv)]
      refine le_trans (expect_le_one fun d _ => ?_) le_self_add
      cases ProgComp.installAll (plainEntries leaf₀ (P.rows₁ x.1) d) L with
      | none => exact zero_le
      | some L' => exact toOuterMeasure_apply_le_one _ _
  refine (expect_mono fun x _ => hpt x).trans ?_
  rw [expect_add, expect_add, expect_const]
  refine add_le_add ?_ ?_
  · rw [openDraw, expect_bind]
    refine le_of_eq_of_le ?_ (hrowsK K hK)
    rw [← expect_indicator]
    refine congrArg _ (funext fun ω => ?_)
    rw [expect_map]
    exact expect_const _ (rowsIn.indicator (fun _ => 1) ω)
  · rw [add_comm]
    exact add_le_add le_rfl (openClean_expect_le P S μ rootOf hclean hK)

/-- `PlainPassFail` within a budget holds within any smaller one. -/
theorem PlainPassFail.mono {leaf₀ : Row → spec.domain ℓ} {P : FSProver₃ F Ω}
    {S : OpenRules Ω (spec.range τ)} {good : V → Bool} {μ : PMF Ω} {q q' : ι → ℕ} {ε : ℝ≥0∞}
    (h : PlainPassFail leaf₀ P S good μ q ε) (hq : ∀ j, q' j ≤ q j) :
    PlainPassFail leaf₀ P S good μ q' ε :=
  fun L hL => h L fun j => (hL j).trans (hq j)

omit [Fintype Salt] [Nonempty Salt] [∀ i, DecidableEq (spec.domain i)] in
/-- `PlainColumnGuess` within a budget holds within any smaller one. -/
theorem PlainColumnGuess.mono {leaf₀ : Row → spec.domain ℓ} {P : FSProver₃ F Ω}
    {S : OpenRules Ω (spec.range τ)} {good : V → Bool} {μ : PMF Ω} {q q' : ι → ℕ} {ε : ℝ≥0∞}
    (h : PlainColumnGuess leaf₀ P S good μ q ε) (hq : ∀ j, q' j ≤ q j) :
    PlainColumnGuess leaf₀ P S good μ q' ε :=
  fun G hG => h G fun ω b K hg hK j => (hG ω b K hg hK j).trans (hq j)

/-- `PlainJunkGuess` within two budgets holds within any smaller ones. -/
theorem PlainJunkGuess.mono {leaf₀ : Row → spec.domain ℓ} {P : FSProver₃ F Ω}
    {S : OpenRules Ω (spec.range τ)} {good : V → Bool} {μ : PMF Ω} {qL qK qL' qK' : ι → ℕ}
    {ε : ℝ≥0∞} (h : PlainJunkGuess leaf₀ P S good μ qL qK ε) (hL : ∀ j, qL' j ≤ qL j)
    (hK : ∀ j, qK' j ≤ qK j) : PlainJunkGuess leaf₀ P S good μ qL' qK' ε :=
  fun L K hL' hK' => h L K (fun j => (hL' j).trans (hL j)) fun j => (hK' j).trans (hK j)

/-- **Fiat–Shamir with retries keeps zero knowledge when the first tree has no salts, from the
first root.** `fiatShamir_plain_forget_error_bound` with `PlainPassFail`, `PlainSimFail` and
`PlainJunkGuess` discharged. Let `f = plainFootprint qT₁ qT₂ τ ℓ m₁ m₂ N₁ N₂ N₃` be what one
attempt adds, `qB` a budget at least `q₁ + (c - 1) * f` (a cache before the last attempt) and `qK`
one at least `q₁ + f + q₃` (a later query). The real game and `fsPlainSimGame` are within
`c * εint + (Λ + c * εB) + (c * εB + c * ε₁ + c * (εg + εd))`, where

* `Λ = (c m₂ (q₁ ℓ + q₃ ℓ) + C(c m₂, 2) + C(c, 2) m₂² + c c m₂ m₁) / |Salt|` hides the salted
  columns;
* `εB = m₁ qB ℓ δv + C(m₁, 2) δp + (qB τ ρ(qB) + (m₂ (qB ℓ + m₁) + C(m₂, 2)) / |Salt| + σ(qB))`:
  a programmed attempt fails, at its plain columns or after them (`plainTreeFail_of_root`);
* `ε₁` is the same at the budget `q₁`: the simulator's attempt fails (`plainSimFail_of_root`);
* `εd = m₁ qK ℓ δv + (ν₁ + qK τ ρ(qB) + (ν₂ + (m₂ qK ℓ + C(m₂, 2)) / |Salt|) + σ(qK))`: a later
  query finds an entry of a failed attempt (`plainJunkGuess_of_root`).

`δv` bounds the chance that the leaf input of one plain column is a given value and `δp` that two
are equal, over the state. `ρ q` bounds the chance that the first root on fresh digests, on a
cache within `q`, equals a fixed value; `σ q` that an honest view is out of order for a cache
within `q` (`OpenClean`); `ν₁`, `ν₂` that a cache within `qK` holds a new input of a tree
(`StageGuess`; the second tree's budget counts the `m₁` plain columns). What stays an input is the
interactive simulator `hint` (`εint`) and the guess of a closed plain column given the view,
`PlainColumnGuess` (`εg`). -/
theorem fiatShamir_plain_root_error_bound (leaf₀ : Row → spec.domain ℓ) (P : FSProver₃ F Ω)
    (S : OpenRules Ω (spec.range τ)) (c : ℕ) (μ : PMF Ω) (sim : PMF (Option V))
    (good : V → Bool)
    (hgood : ∀ ω b₁ b₂ b₃, good (P.view ω b₁ b₂ b₃) = true →
      S.go₁ ω b₁ = true ∧ S.go₂ ω b₁ b₂ = true)
    {εint : ℝ≥0∞} (hint : EventClose ((openView P S μ).map (forgetView good)) sim εint)
    (henc : ∀ row, Function.Injective fun a => F.enc a row) (hτℓ : τ ≠ ℓ) {qT₁ qT₂ : ι → ℕ}
    (hT₁ : ∀ d, (F.tree₁ d).QueryBound qT₁) (hTτ₁ : qT₁ τ = 0) (hTℓ₁ : qT₁ ℓ = 0)
    (hT₂ : ∀ d, (F.tree₂ d).QueryBound qT₂) (hTτ₂ : qT₂ τ = 0) (hTℓ₂ : qT₂ ℓ = 0)
    {δv δp : ℝ≥0∞} (hv : ∀ j y, μ.toOuterMeasure {ω | leaf₀ (P.rows₁ ω j) = y} ≤ δv)
    (hp : ∀ i j, i ≠ j →
      μ.toOuterMeasure {ω | leaf₀ (P.rows₁ ω i) = leaf₀ (P.rows₁ ω j)} ≤ δp)
    (rootOf : spec.domain τ → R₁) (ρ σ : (ι → ℕ) → ℝ≥0∞)
    (hroot : ∀ (q : ι → ℕ) (L : spec.Log), (∀ j, L.count j ≤ q j) → ∀ r₀ : R₁,
      ((uniform (Fin m₁ → spec.range ℓ)).bind fun d => (F.tree₁ d).runRandom L).toOuterMeasure
        {z | F.root₁ z.1 = r₀} ≤ ρ q)
    (hclean : ∀ q, OpenClean P S rootOf q (σ q))
    {q₁ q₃ qB qK : ι → ℕ}
    (hqB : ∀ j, q₁ j + (c - 1) * plainFootprint qT₁ qT₂ τ ℓ m₁ m₂ S.N₁ S.N₂ S.N₃ j ≤ qB j)
    (hqK : ∀ j, q₁ j + plainFootprint qT₁ qT₂ τ ℓ m₁ m₂ S.N₁ S.N₂ S.N₃ j + q₃ j ≤ qK j)
    {ν₁ ν₂ εg : ℝ≥0∞}
    (htree₁ : StageGuess ℓ F.tree₁ qB qK ν₁)
    (htree₂ : StageGuess ℓ F.tree₂ (fun j => (qB j + if j = ℓ then m₁ else 0) +
      (qT₁ j + if j = τ then S.N₁ else 0)) qK ν₂)
    (hrow : PlainColumnGuess leaf₀ P S good μ qK εg)
    {Aux β : Type} {pre : MultiOracleComp spec Aux}
    {post : Option Out → Aux → MultiOracleComp spec β}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃) :
    EventClose (fsPlainRealGame leaf₀ P S c μ good pre post)
      (fsPlainSimGame F leaf₀ c sim pre post)
      (c * εint +
        ((((c * m₂ * (q₁ ℓ + q₃ ℓ) + (c * m₂).choose 2 + c.choose 2 * (m₂ * m₂) +
            c * c * m₂ * m₁ : ℕ) : ℝ≥0∞) / Fintype.card Salt +
          c * ((m₁ * qB ℓ * δv + m₁.choose 2 * δp) + (qB τ * ρ qB +
            (((0 + m₂) * (qB ℓ + m₁) + (0 + m₂).choose 2 : ℕ) : ℝ≥0∞) / Fintype.card Salt +
            σ qB))) +
          (c * ((m₁ * qB ℓ * δv + m₁.choose 2 * δp) + (qB τ * ρ qB +
              (((0 + m₂) * (qB ℓ + m₁) + (0 + m₂).choose 2 : ℕ) : ℝ≥0∞) / Fintype.card Salt +
              σ qB)) +
            c * ((m₁ * q₁ ℓ * δv + m₁.choose 2 * δp) + (q₁ τ * ρ q₁ +
              (((0 + m₂) * (q₁ ℓ + m₁) + (0 + m₂).choose 2 : ℕ) : ℝ≥0∞) / Fintype.card Salt +
              σ q₁)) +
            c * (εg + (m₁ * qK ℓ * δv + (ν₁ + qK τ * ρ qB +
              (ν₂ + (((0 + m₂) * qK ℓ + (0 + m₂).choose 2 : ℕ) : ℝ≥0∞) / Fintype.card Salt) +
              σ qK)))))) := by
  have hrows : ∀ q : ι → ℕ, ∀ L : spec.Log, (∀ j, L.count j ≤ q j) →
      μ.toOuterMeasure {ω | ¬(Function.Injective (fun j => leaf₀ (P.rows₁ ω j)) ∧
        ∀ j, (⟨ℓ, leaf₀ (P.rows₁ ω j)⟩ : spec.Query) ∉ L.keys)} ≤
        m₁ * q ℓ * δv + m₁.choose 2 * δp := fun q L hL =>
    plainLeaves_fail_prob_le μ (fun ω j => leaf₀ (P.rows₁ ω j)) hv hp L (hL ℓ)
  have hprogB := plainPassFail_of_split leaf₀ P S good μ hgood hτℓ hT₁ hTτ₁ hTℓ₁ hT₂ hTτ₂ hTℓ₂
    (hrows qB) (plainTreeFail_of_root leaf₀ P S μ henc hτℓ hT₁ hTτ₁ hTℓ₁ hT₂ hTτ₂ hTℓ₂ rootOf
      (hroot qB) (hclean qB))
  have hsimf := plainSimFail_of_root leaf₀ P S good μ henc hτℓ hT₁ hTτ₁ hTℓ₁ hT₂ hTτ₂ hTℓ₂
    rootOf (hrows q₁) (hroot q₁) (hclean q₁)
  have hdis := plainJunkGuess_of_root leaf₀ P S good μ henc hT₁ hTℓ₁ hT₂ rootOf
    (fun K hK => plainColumns_mem_keys_prob_le μ (fun ω j => leaf₀ (P.rows₁ ω j)) hv K (hK ℓ))
    htree₁ htree₂ (hroot qB) (hclean qK)
  exact fiatShamir_plain_forget_error_bound leaf₀ P S c μ sim good hgood hint henc hτℓ hT₁ hTτ₁
    hTℓ₁ hT₂ hTτ₂ hTℓ₂ (PlainPassFail.mono hprogB hqB) hsimf (PlainColumnGuess.mono hrow hqK)
    (PlainJunkGuess.mono hdis hqB hqK) hpre hpost

end Root

end PQZcash.Hinoki.ZK
