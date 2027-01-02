module

public import PQZcash.Hinoki.ZK.RealPassPallasMini
public import PQZcash.Hinoki.ZK.RecoveryRomWorkPlainMini

@[expose] public section

/-!
# The hashed prover with searches publishes a proof, at the two miniatures

`NovelCheckMini.NvWorkPlainStatement` and `PallasNvMini.PmWorkPlainStatement`
(`RecoveryRomWorkPlainMini.lean`) are the random-oracle endpoint with proofs of work at two
miniatures with six searches. They say that the simulator with searches returns a view on
some randomness and that the real game is close to the simulated game. Neither says that the
real game hands a proof to the observer. This file proves that it does, with a value.

## Results

* `RealPass.weaveSim_pass_prob_ge`: the simulator with searches `weaveSim` returns a view
  with probability at least `a * b`, if the simulator without searches does with probability
  at least `a` and no search reaches its cap with probability at least `b`. The tapes of the
  searches are independent of the randomness of the attempt without searches.
* `RealPass.blake2sOpenWorkBound_eq`: `blake2sOpenWorkBound` is `blake2sOpenBound` plus `c`
  times four seed terms. `RealPass.blake2sSeedOpenWorkBound_one_le`: for one attempt and an
  observer that asks nothing, the distance of the endpoint with searches is at most
  `(N + 70 + 5 * N ^ 2) / 2 ^ 256`, with `N` the blocks of the three stages.
* `NovelCheckMini.nv_work_publish_prob_ge`, `PallasNvMini.pm_work_publish_prob_ge`: for every
  cap `c` and every first phase of the observer, the hashed prover with searches publishes
  with probability at least `1 - s ^ c - ε`, where `s` is the probability that one attempt of
  the simulator with searches returns nothing and `ε` is the distance of the endpoint.
* `NovelCheckMini.nv_work_publish_prob_one_ge`: with one attempt and an observer that asks
  nothing, at least `(1 / 2) ^ 6`. `PallasNvMini.pm_work_publish_prob_one_ge`: at least
  `(1 / 2) ^ 19`.
* `NovelCheckMini.exists_nv_rom_full_work_plain_rust_run_publishing_successOnly_finite_security`
  and `PallasNvMini.exists_pm_rom_full_work_plain_rust_run_publishing_successOnly_finite_security`:
  the statements of `RecoveryRomWorkPlainMini.lean` with these facts added.

## What is degenerate

These are consistency checks: the endpoint with searches compares two games that publish. The
values are not passing probabilities. `(1 / 2) ^ 5` and `(1 / 2) ^ 18` for one simulated
attempt are the bounds of `RealPassMini.lean` and `RealPassPallasMini.lean` times `1 / 2`,
where `1 / 2` stands for the probability `1 - 6 / 2 ^ 8` at least that none of the six
searches reaches its cap. The sizes are not those of Recovery, the six searches are not at
sites of the Rust, and what else is degenerate is listed at the two instances. Nothing here
is about the geometry of Recovery: there the passing probability of an attempt is
`Recovery.recovery_sites_pallas_rom_exhaustion_prob_le`, which is conditional.
-/

namespace PQZcash.Hinoki.ZK

namespace RealPass

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open MeasureTheory
open scoped ENNReal

/-! ## An event and its complement -/

section Compl

variable {α : Type}

/-- If `a` plus the probability of `S` is at most `1`, the complement of `S` has probability
at least `a`. -/
theorem le_compl_of_add_le_one (p : PMF α) (S : Set α) {a : ℝ≥0∞}
    (h : a + p.toOuterMeasure S ≤ 1) : a ≤ p.toOuterMeasure Sᶜ := by
  have hS : p.toOuterMeasure S ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (le_add_self.trans h)
  rw [← prob_add_compl p S, add_comm] at h
  exact (ENNReal.add_le_add_iff_left hS).mp h

/-- If the complement of `S` has probability at least `a`, then `a` plus the probability of
`S` is at most `1`. -/
theorem add_le_one_of_le_compl (p : PMF α) (S : Set α) {a : ℝ≥0∞}
    (h : a ≤ p.toOuterMeasure Sᶜ) : a + p.toOuterMeasure S ≤ 1 := by
  rw [← prob_add_compl p S, add_comm]
  gcongr

end Compl

/-! ## The simulator with searches -/

section Weave

variable {h₁ h₂ : ℕ} (st₁ st₂ st₃ : List (WStep Block))

/-- **The simulator with searches returns a view with probability at least `a * b`**, if the
simulator `sim` without searches returns a view with probability at least `a` (`ha`) and the
searches of the three schedules reach no cap with probability at least `b` (`hb`). The two
events are independent: `weaveSim` reads the randomness of `sim` and three tapes of blocks.
Conditional on `hn₁`, `hn₂`, `hn₃`, `hK₁`, `hK₂`, `hK₃` as in `weaveSim_fail_prob_le`, which
is the sum form of this bound. -/
theorem weaveSim_pass_prob_ge {n₁ n₂ n₃ : ℕ} (hn₁ : coinCount st₁ = n₁)
    (hn₂ : coinCount st₂ = n₂) (hn₃ : coinCount st₃ = n₃) (K₁ K₂ K₃ : ℕ)
    (hK₁ : searchBlocks st₁ ≤ K₁) (hK₂ : searchBlocks st₂ ≤ K₂) (hK₃ : searchBlocks st₃ ≤ K₃)
    {R' : Type} [Fintype R'] [Nonempty R'] (sim : R' → Option (Blake2sView₃ h₁ h₂))
    {a b : ℝ≥0∞} (ha : a + ((uniform R').map sim).toOuterMeasure {none} ≤ 1)
    (hb : b + (overflowBound st₁ + (overflowBound st₂ + overflowBound st₃)) ≤ 1) :
    a * b + ((uniform (R' × Tapes₃ Block K₁ K₂ K₃)).map
      (weaveSim st₁ st₂ st₃ n₁ n₂ n₃ sim)).toOuterMeasure {none} ≤ 1 := by
  rw [PMF.toOuterMeasure_map_apply, ← prodLaw_uniform]
  rw [PMF.toOuterMeasure_map_apply] at ha
  refine add_le_one_of_le_compl _ _ (mul_le_prodLaw_prob _ _ _ (sim ⁻¹' {none})ᶜ
    (le_compl_of_add_le_one _ _ ha) fun r hr => ?_)
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hr
  have hov := weaveView_none_prob_le (h₁ := h₁) (h₂ := h₂) st₁ st₂ st₃ hn₁ hn₂ hn₃ K₁ K₂ K₃
    hK₁ hK₂ hK₃ v
  rw [PMF.toOuterMeasure_map_apply, openTapes_eq_uniform] at hov
  have hset : {u : Tapes₃ Block K₁ K₂ K₃ |
      (r, u) ∈ (weaveSim st₁ st₂ st₃ n₁ n₂ n₃ sim ⁻¹' {none})ᶜ} =
      ((fun u : Tapes₃ Block K₁ K₂ K₃ => weaveView st₁ st₂ st₃ n₁ n₂ n₃
        (List.ofFn u.1, List.ofFn u.2.1, List.ofFn u.2.2) v) ⁻¹' {none})ᶜ := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_preimage, Set.mem_singleton_iff,
      weaveSim, hv, Option.bind_some]
  rw [hset]
  exact le_compl_of_add_le_one _ _ ((add_le_add le_rfl hov).trans hb)

end Weave

/-! ## The distance for one attempt -/

section Numbers

/-- **The bound of the endpoint with searches is that of the endpoint without them plus `c`
times four seed terms**: `blake2sSeedBound` twice on the cache before the last attempt, once
on the queries of the first phase, and once on all queries outside one attempt. -/
theorem blake2sOpenWorkBound_eq (h₁ h₂ N₁ N₂ N₃ c : ℕ) (q₁ q₃ : Blake2sOracle → ℕ)
    (εint : ℝ≥0∞) :
    blake2sOpenWorkBound h₁ h₂ N₁ N₂ N₃ c q₁ q₃ εint =
      blake2sOpenBound h₁ h₂ N₁ N₂ N₃ c q₁ q₃ εint +
        c * (2 * blake2sSeedBound (N₁ + N₂ + N₃)
            (q₁ .transcript + (c - 1) * blake2sOpenFoot h₁ h₂ N₁ N₂ N₃ .transcript) +
          blake2sSeedBound (N₁ + N₂ + N₃) (q₁ .transcript) +
          blake2sSeedBound (N₁ + N₂ + N₃)
            (q₁ .transcript + blake2sOpenFoot h₁ h₂ N₁ N₂ N₃ .transcript + q₃ .transcript)) := by
  unfold blake2sOpenWorkBound blake2sOpenBound
  dsimp only
  ring

/-- **The bound of the endpoint with searches for one attempt and an observer that asks
nothing**, with trees of height `1`: at most `(N + 68 + 5 * N ^ 2) / 2 ^ 256`, where
`N = N₁ + N₂ + N₃` is the number of blocks of the three stages. -/
theorem blake2sOpenWorkBound_one_le (N₁ N₂ N₃ : ℕ) :
    blake2sOpenWorkBound 1 1 N₁ N₂ N₃ 1 (fun _ => 0) (fun _ => 0) 0 ≤
      ((N₁ + N₂ + N₃ + 68 + 5 * (N₁ + N₂ + N₃) ^ 2 : ℕ) : ℝ≥0∞) / 2 ^ 256 := by
  rw [blake2sOpenWorkBound_eq]
  refine (add_le_add (blake2sOpenBound_one_le N₁ N₂ N₃) le_rfl).trans (le_of_eq ?_)
  simp only [blake2sSeedBound, blake2sOpenFoot_transcript, Nat.sub_self, zero_mul, add_zero,
    zero_add, Nat.cast_zero, Nat.cast_one, one_mul, div_eq_mul_inv]
  push_cast
  ring

/-- The distance of the assembled endpoint with searches and derived salts, for one attempt
and an observer that asks nothing, is at most `(N + 70 + 5 * N ^ 2) / 2 ^ 256`. -/
theorem blake2sSeedOpenWorkBound_one_le (N₁ N₂ N₃ : ℕ) :
    blake2sSaltSeedBound 1 1 1 (fun _ => 0) (fun _ => 0) +
        blake2sOpenWorkBound 1 1 N₁ N₂ N₃ 1 (fun _ => 0) (fun _ => 0) 0 ≤
      ((N₁ + N₂ + N₃ + 70 + 5 * (N₁ + N₂ + N₃) ^ 2 : ℕ) : ℝ≥0∞) / 2 ^ 256 := by
  refine (add_le_add blake2sSaltSeedBound_one_le (blake2sOpenWorkBound_one_le N₁ N₂ N₃)).trans
    (le_of_eq ?_)
  rw [← ENNReal.add_div]
  congr 1
  push_cast
  ring

/-- The same as a power of `1 / 2`: at most `(1 / 2) ^ k` when
`N + 70 + 5 * N ^ 2 ≤ 2 ^ (256 - k)`. -/
theorem blake2sSeedOpenWorkBound_one_le_half_pow (N₁ N₂ N₃ k : ℕ) (hk : k ≤ 256)
    (h : N₁ + N₂ + N₃ + 70 + 5 * (N₁ + N₂ + N₃) ^ 2 ≤ 2 ^ (256 - k)) :
    blake2sSaltSeedBound 1 1 1 (fun _ => 0) (fun _ => 0) +
      blake2sOpenWorkBound 1 1 N₁ N₂ N₃ 1 (fun _ => 0) (fun _ => 0) 0 ≤ (1 / 2) ^ k :=
  (blake2sSeedOpenWorkBound_one_le N₁ N₂ N₃).trans (natCast_div_le_half_pow _ k hk h)

/-- `1 / 2 + 6 / 2 ^ 8 ≤ 1`: the six searches of a miniature reach no cap with probability at
least `1 / 2`. -/
theorem half_add_six_le_one : (1 / 2 : ℝ≥0∞) + 6 * ((2 : ℝ≥0∞) ^ 8)⁻¹ ≤ 1 := by
  have h : (6 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 8)⁻¹ ≤ 1 / 2 := by
    rw [← div_eq_mul_inv, ENNReal.div_le_iff (by norm_num) (by norm_num), one_div, mul_comm,
      ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]
    norm_num
  exact (add_le_add le_rfl h).trans (le_of_eq (ENNReal.add_halves 1))

/-- With at most `2 ^ 66` blocks in the three stages, `N + 70 + 5 * N ^ 2 ≤ 2 ^ (256 - k)`
for `k ≤ 120`. -/
theorem blocks_le_of_le {N k : ℕ} (hN : N ≤ 2 ^ 66) (hk : k ≤ 120) :
    N + 70 + 5 * N ^ 2 ≤ 2 ^ (256 - k) :=
  calc N + 70 + 5 * N ^ 2 ≤ 2 ^ 66 + 70 + 5 * (2 ^ 66) ^ 2 := by gcongr
    _ ≤ 2 ^ 136 := by norm_num
    _ ≤ 2 ^ (256 - k) := Nat.pow_le_pow_right (by norm_num) (by omega)

end Numbers

end RealPass

namespace NovelCheckMini

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp PQZcash.Fields LinearMap Module Fold Peel
  Level Disclosures LayoutS Schedule Checks Recovery CompactS RustDecoder NovelCoins GoodProb
  GoodCheck Novel BlockField RealPass
open MeasureTheory
open scoped ENNReal

/-! ## The miniature for a table model, with six searches -/

section Instance

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Why : Type}

variable (k : F128) (basis dual : Fin 128 → F128) (rho : F128)

local notation "𝒫" => (TablesMini.compiled (Fp := Fp) (Fq2 := Fq2) (Hd := Bool)
  (Pins := NvPins) k basis dual rho)

local notation "𝒮" => (TablesMini.source (Fp := Fp) (Fq2 := Fq2) (Hd := Bool)
  (Pins := NvPins) k)

local notation "𝒞" => (TablesMini.committed (Fp := Fp) (Fq2 := Fq2))

local notation "ℬ" => (TablesMini.base (Fp := Fp) (Fq2 := Fq2) (Hd := Bool)
  (Pins := NvPins))

local notation "ℰ" => (rustDecoder (Fp := Fp) (Fq2 := Fq2) (nvReading 11) (fun _ => 0)
  Novel.beta128 8 1 1 4 4 nv_queries_le nv_queries_le TablesMini.profile)

local notation "𝒦" => (rustCode (Hd := Bool) (G := nvG 11) Novel.beta128 8 1 1 4 4
  nv_queries_le nv_queries_le)

local notation "𝒟" => (nvDataLayout TablesMini.profile 1 11 nv_dataWords_le)

local notation "ℒ" =>
  (RecoveryRomMini.miniWorkChains (HeaderReading.nh (nvReading 11) + Decoder.np ℰ + 13) 5 12)

variable {Aux γ : Type}

/-- The probability that one attempt of the simulator with searches of the miniature returns
nothing: the fraction of the randomness of `workSimView₃` on which it is `none`. -/
noncomputable def nvWorkSimFailProb (Why : Type) (x : F128) : ℝ≥0∞ :=
  ((uniform (SimRand (nvS 11) ℰ × Tapes₃ Block (2 ^ 14) (2 ^ 6) (2 ^ 6))).map
    (workSimView₃ (P := 𝒫) ℰ Why 𝒟 (nvPiv 11) nvSer nvSer
      (stage₁ (nvG 11) 4 4 ((nvReading 11).nh + (ℰ).np)) (stage₂ (nvG 11) 4)
      (stage₃ (nvG 11) 4 4) (ℒ).st₁.steps (ℒ).st₂.steps (ℒ).st₃.steps
      (wideSlices (P := 𝒫) ℰ Why 𝒟
        (rustCode_reads (nvReading 11) (fun _ => (0 : Fq2)) Novel.beta128 8 1 1 4 4
          nv_queries_le nv_queries_le TablesMini.profile))
      (stop₂ (nvG 11) 1) (stop₃ (nvG 11) 4 4 1) (2 ^ 14) (2 ^ 6) (2 ^ 6)
      x)).toOuterMeasure {none}

/-- **One attempt of the simulator with searches of the miniature returns a view with
probability at least `(1 / 2) ^ 5`**, for every statement:
`(1 / 2) ^ 3 * (1 / 2) * (1 / 2) + nvWorkSimFailProb ≤ 1`. The attempt without searches
keeps something with probability at least `(1 / 2) ^ 4` (`nv_romFailProb_add_le_one`), and
the six searches reach no cap with probability at least `1 / 2`
(`miniWorkChains_overflow_le`), independently. -/
theorem nv_workSimFailProb_add_le_one (x : F128) :
    (1 / 2 : ℝ≥0∞) ^ 3 * (1 / 2) * (1 / 2) +
      nvWorkSimFailProb (Fp := Fp) (Fq2 := Fq2) k basis dual rho Why x ≤ 1 := by
  obtain ⟨c₁, c₂, c₃⟩ := nv_coinCount (Fp := Fp) (Fq2 := Fq2)
  obtain ⟨s₁, s₂, s₃⟩ :=
    RecoveryRomMini.miniWorkChains_searchBlocks ((nvReading 11).nh + (ℰ).np + 13) 5 12
      (nv_n₁_le (Fp := Fp) (Fq2 := Fq2)) (by decide) (by decide)
  refine weaveSim_pass_prob_ge (ℒ).st₁.steps (ℒ).st₂.steps (ℒ).st₃.steps c₁ c₂ c₃ (2 ^ 14)
    (2 ^ 6) (2 ^ 6) s₁ s₂ s₃ _ ?_
    ((add_le_add le_rfl (RecoveryRomMini.miniWorkChains_overflow_le _ _ _)).trans
      half_add_six_le_one)
  have h := nv_romFailProb_add_le_one (Fp := Fp) (Fq2 := Fq2) (Why := Why) k basis dual rho x
  rw [← nv_sqSimView₃_none_prob] at h
  exact h

/-- The probability that the hashed prover with searches of the miniature hands a proof to
the observer within `c` attempts: the probability of `some true` in the real game
`fsOpenSeededGame` of `NvWorkPlainStatement`, for the first phase `pre` of the observer and
the second phase that returns whether it got a proof. -/
noncomputable def nvWorkPublishProb (Why : Type) (x w : F128)
    (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 1 + 2 ^ 1)) → List Digest) (c : ℕ)
    (pre : Blake2sComp Aux) : ℝ≥0∞ :=
  (fsOpenSeededGame (κ := Blake2sOracle.rowSalts) (Sd := Digest × Digest)
    (twoSeedInput (saltBlocks 1)) (saltBlocks 1 + saltBlocks 1) (blake2sSaltExpand 1 1)
    (workProver₃ (P := 𝒫) ℰ Why 𝒟 (nvPiv 11) 𝒮 𝒞 ℬ (TablesMini.Sat k dual) (ℒ).rules
      paths₁ paths₂ nvSer nvSer 𝒦 (stage₁ (nvG 11) 4 4 ((nvReading 11).nh + (ℰ).np))
      (stage₂ (nvG 11) 4) (stage₃ (nvG 11) 4 4) (ℒ).st₁.steps (ℒ).st₂.steps (ℒ).st₃.steps
      x w)
    (weaveRules (ℒ).st₁.steps (ℒ).st₂.steps (ℒ).st₃.steps
      (sqRules₃ (P := 𝒫) ℰ Why 𝒟 (nvPiv 11) 𝒮 𝒞 ℬ (TablesMini.Sat k dual)
        (stage₁ (nvG 11) 4 4 ((nvReading 11).nh + (ℰ).np)) (stage₂ (nvG 11) 4)
        (stage₃ (nvG 11) 4 4) x w (stop₂ (nvG 11) 1) (stop₃ (nvG 11) 4 4 1))
      (2 ^ 14) (2 ^ 6) (2 ^ 6)) c
    ((prodLaw (tapes (ℰ).laws (schedule TablesMini.profile)).prover
      (uniform ((nvS 11).PadIdx → F128))).map fun ω => ((ω, default), default, default))
    (workGood (ℒ).st₁.steps (ℒ).st₂.steps (ℒ).st₃.steps
      (stage₁ (nvG 11) 4 4 ((nvReading 11).nh + (ℰ).np)).sum (stage₂ (nvG 11) 4).sum
      (stage₃ (nvG 11) 4 4).sum (2 ^ 14) (2 ^ 6) (2 ^ 6) (romGood₃ 1 1)) pre
    fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some true}

/-- **The hashed prover with searches of the miniature publishes within `c` attempts with
probability at least `1 - nvWorkSimFailProb ^ c - ε`**, where `ε` is
`blake2sSaltSeedBound + blake2sOpenWorkBound`, for every cap `c` and every first phase of the
observer with budget `q₁`. The observer asks nothing after the proof. This is the bound of
`nv_rom_full_work_plain_rust_run_successOnly_finite_security` at the event that the observer
got a proof. -/
theorem nv_work_publish_prob_ge
    (Dl : DualBasis 128 (fun x i => Trace.tr 128 (dual i * x)) basis dual rho) {x w : F128}
    (hsat : TablesMini.Sat k dual x w)
    (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 1 + 2 ^ 1)) → List Digest) (c : ℕ)
    {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux} (hpre : pre.QueryBound q₁) :
    1 ≤ nvWorkPublishProb (Fp := Fp) (Fq2 := Fq2) k basis dual rho Why x w paths₁ paths₂ c
        pre +
      (nvWorkSimFailProb (Fp := Fp) (Fq2 := Fq2) k basis dual rho Why x ^ c +
        (blake2sSaltSeedBound 1 1 c q₁ (fun _ => 0) +
          blake2sOpenWorkBound 1 1
            ((stage₁ (nvG 11) 4 4 ((nvReading 11).nh + (ℰ).np)).sum + 2 ^ 14)
            ((stage₂ (nvG 11) 4).sum + 2 ^ 6) ((stage₃ (nvG 11) 4 4).sum + 2 ^ 6) c q₁
            (fun _ => 0) 0)) :=
  fsOpenSeededGame_publish_prob_ge _ _ _ _ _ c _ _ pre _
    (nv_rom_full_work_plain_rust_run_successOnly_finite_security (Fp := Fp) (Fq2 := Fq2)
      (Why := Why) k basis dual rho Dl hsat paths₁ paths₂ c hpre
      (post := fun o _ => MultiOracleComp.pure o.isSome) (q₃ := fun _ => 0)
      fun _ _ => QueryBound.pure _ _).2.2.2

omit [Fintype Fp] [Fintype Fq2] in
/-- The three stages of the miniature with searches have few blocks:
`N + 70 + 5 * N ^ 2 ≤ 2 ^ (256 - 6)` for their number `N`. -/
theorem nv_work_blocks_le :
    (stage₁ (nvG 11) 4 4 ((nvReading 11).nh + (ℰ).np)).sum + 2 ^ 14 +
        ((stage₂ (nvG 11) 4).sum + 2 ^ 6) + ((stage₃ (nvG 11) 4 4).sum + 2 ^ 6) + 70 +
      5 * ((stage₁ (nvG 11) 4 4 ((nvReading 11).nh + (ℰ).np)).sum + 2 ^ 14 +
        ((stage₂ (nvG 11) 4).sum + 2 ^ 6) + ((stage₃ (nvG 11) 4 4).sum + 2 ^ 6)) ^ 2 ≤
      2 ^ (256 - 6) := by
  obtain ⟨h₁, h₂, h₃⟩ := nv_stage_sums ((nvReading 11).nh + (ℰ).np)
  have hn : (nvReading 11).nh + (ℰ).np ≤ 2 ^ 32 := by
    simp only [Decoder.np, rustDecoder, nvReading]
    decide
  refine blocks_le_of_le ?_ (by norm_num)
  rw [h₁, h₂, h₃]
  -- `omega`, not `norm_num`: the kernel overflows its stack on the proof of `norm_num` here.
  omega

/-- **With one attempt and an observer that asks nothing, the hashed prover with searches of
the miniature publishes with probability at least `(1 / 2) ^ 6`.** One attempt of the
simulator with searches returns a view with probability at least `(1 / 2) ^ 5`
(`nv_workSimFailProb_add_le_one`), and the distance of the endpoint is at most `(1 / 2) ^ 6`
(`blake2sSeedOpenWorkBound_one_le_half_pow`). -/
theorem nv_work_publish_prob_one_ge
    (Dl : DualBasis 128 (fun x i => Trace.tr 128 (dual i * x)) basis dual rho) {x w : F128}
    (hsat : TablesMini.Sat k dual x w)
    (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 1 + 2 ^ 1)) → List Digest) :
    (1 / 2 : ℝ≥0∞) ^ 6 ≤ nvWorkPublishProb (Fp := Fp) (Fq2 := Fq2) k basis dual rho Why x w
      paths₁ paths₂ 1 (MultiOracleComp.pure ()) := by
  refine publish_prob_ge_of_pass ?_
    (nv_work_publish_prob_ge k basis dual rho Dl hsat paths₁ paths₂ 1
      (QueryBound.pure () fun _ => 0))
    (blake2sSeedOpenWorkBound_one_le_half_pow _ _ _ 6 (by decide)
      (nv_work_blocks_le (Fp := Fp) (Fq2 := Fq2)))
  rw [half_pow_add_half_pow, pow_succ, pow_succ]
  exact nv_workSimFailProb_add_le_one k basis dual rho x

/-- The statement that the hashed prover with searches of the miniature publishes, for a
basis, a pair, a cap and a first phase of the observer. One attempt of the simulator with
searches returns a view with probability at least `(1 / 2) ^ 5`. Within `c` attempts the
hashed prover hands a proof to the observer with probability at least
`1 - nvWorkSimFailProb ^ c - ε`, for the distance `ε` of the endpoint. With one attempt and
an observer that asks nothing it does so with probability at least `(1 / 2) ^ 6`. -/
def NvWorkPublishStatement (Why : Type) (x w : F128)
    (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 1 + 2 ^ 1)) → List Digest) (c : ℕ)
    (q₁ : Blake2sOracle → ℕ) (pre : Blake2sComp Aux) : Prop :=
  (1 / 2 : ℝ≥0∞) ^ 3 * (1 / 2) * (1 / 2) +
    nvWorkSimFailProb (Fp := Fp) (Fq2 := Fq2) k basis dual rho Why x ≤ 1 ∧
  1 ≤ nvWorkPublishProb (Fp := Fp) (Fq2 := Fq2) k basis dual rho Why x w paths₁ paths₂ c pre +
    (nvWorkSimFailProb (Fp := Fp) (Fq2 := Fq2) k basis dual rho Why x ^ c +
      (blake2sSaltSeedBound 1 1 c q₁ (fun _ => 0) +
        blake2sOpenWorkBound 1 1
          ((stage₁ (nvG 11) 4 4 ((nvReading 11).nh + (ℰ).np)).sum + 2 ^ 14)
          ((stage₂ (nvG 11) 4).sum + 2 ^ 6) ((stage₃ (nvG 11) 4 4).sum + 2 ^ 6) c q₁
          (fun _ => 0) 0)) ∧
  (1 / 2 : ℝ≥0∞) ^ 6 ≤ nvWorkPublishProb (Fp := Fp) (Fq2 := Fq2) k basis dual rho Why x w
    paths₁ paths₂ 1 (MultiOracleComp.pure ())

end Instance

section Exists

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Why Aux γ : Type}

/-- **The endpoint with proofs of work at the miniature, and a hashed prover that publishes.**
`NvWorkPlainStatement` with `NvWorkPublishStatement` added: for the same basis and pair, the real
game `fsOpenSeededGame` of the endpoint, with its six searches, hands a proof to an observer who
reports whether it got one, with probability at least `1 - nvWorkSimFailProb ^ c - ε` within `c`
attempts, where `nvWorkSimFailProb ≤ 1 - (1 / 2) ^ 5` and `ε` is
`blake2sSaltSeedBound + blake2sOpenWorkBound`, and with probability at least `(1 / 2) ^ 6` with one
attempt and an observer that asks nothing. So the comparison of the endpoint with searches is not
one between two games that publish nothing. It is a consistency check: the values are those of the
miniature, and what is degenerate is listed at
`nv_rom_full_work_plain_rust_run_successOnly_finite_security`. -/
theorem exists_nv_rom_full_work_plain_rust_run_publishing_successOnly_finite_security
    (k : F128)
    (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 1 + 2 ^ 1)) → List Digest) (c : ℕ)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃) :
    ∃ (basis dual : Fin 128 → F128) (rho x w : F128), TablesMini.Sat k dual x w ∧
      NvWorkPlainStatement (Fp := Fp) (Fq2 := Fq2) k basis dual rho Why x w paths₁ paths₂ c q₁
        q₃ pre post ∧
      NvWorkPublishStatement (Fp := Fp) (Fq2 := Fq2) k basis dual rho Why x w paths₁ paths₂ c
        q₁ pre := by
  obtain ⟨basis, dual, rho, Dl, hd⟩ := exists_dualBasis F128.card
  obtain ⟨x, w, hsat⟩ := TablesMini.sat_exists k dual rho (hd 1) Dl.tr_rho
  exact ⟨basis, dual, rho, x, w, hsat,
    nv_rom_full_work_plain_rust_run_successOnly_finite_security k basis dual rho Dl hsat paths₁
      paths₂ c hpre hpost,
    nv_workSimFailProb_add_le_one k basis dual rho x,
    nv_work_publish_prob_ge k basis dual rho Dl hsat paths₁ paths₂ c hpre,
    nv_work_publish_prob_one_ge k basis dual rho Dl hsat paths₁ paths₂⟩

end Exists

end NovelCheckMini

namespace PallasNvMini

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp PQZcash.Fields Schedule Checks LayoutS
  Disclosures Interactive CompactS Recovery RustDecoder NovelCheckMini RealPass
open MeasureTheory
open scoped ENNReal

attribute [local instance] PallasMini.fact_prime

/-! ## The instance with the Pallas side modelled, with six searches -/

section Instance

variable {Why : Type} (basis : Fin 128 → F128) (g : F128ˣ) (dual : Fin 128 → F128) (rho : F128)

local notation "𝒫" => (PallasRunMini.compiled (Hd := Bool) (Pins := PmPins) basis g dual rho)

local notation "𝔄" => (PallasRunMini.pallas (Hd := Bool) (Pins := PmPins) basis)

local notation "𝒮" => (PallasRunMini.source (Hd := Bool) (Pins := PmPins) basis g)

local notation "ℋ" => (Bridge.rows 𝒫 (Pallas.bridge 𝒫 𝔄))

local notation "ℰ" => (rustDecoder (Fp := PallasRunMini.F) (Fq2 := Fp64.Fq2) pmReading
  (fun _ => 0) Novel.beta128 8 1 1 4 4 nv_queries_le nv_queries_le PallasRunMini.profile)

local notation "𝒦" => (rustCode (Hd := Bool) (G := nvG 45) Novel.beta128 8 1 1 4 4
  nv_queries_le nv_queries_le)

local notation "𝒟" => (nvDataLayout PallasRunMini.profile 166 45 pm_dataWords_le)

local notation "ℒ" =>
  (RecoveryRomMini.miniWorkChains (HeaderReading.nh pmReading + Decoder.np ℰ + 13) 5 12)

variable {Aux γ : Type}

/-- The probability that one attempt of the simulator with searches of the instance returns
nothing: the fraction of the randomness of `workSimView₃` on which it is `none`. -/
noncomputable def pmWorkSimFailProb (Why : Type) (x : Unit) : ℝ≥0∞ :=
  ((uniform (SimRand (nvS 45) ℰ × Tapes₃ Block (2 ^ 14) (2 ^ 6) (2 ^ 6))).map
    (workSimView₃ (P := 𝒫) ℰ Why 𝒟 (nvPiv 45) pmSer pmSer
      (stage₁ (nvG 45) 4 4 (pmReading.nh + (ℰ).np)) (stage₂ (nvG 45) 4)
      (stage₃ (nvG 45) 4 4) (ℒ).st₁.steps (ℒ).st₂.steps (ℒ).st₃.steps
      (wideSlices (P := 𝒫) ℰ Why 𝒟
        (rustCode_reads pmReading (fun _ => (0 : Fp64.Fq2)) Novel.beta128 8 1 1 4 4
          nv_queries_le nv_queries_le PallasRunMini.profile))
      (stop₂ (nvG 45) 1) (stop₃ (nvG 45) 4 4 1) (2 ^ 14) (2 ^ 6) (2 ^ 6)
      x)).toOuterMeasure {none}

set_option maxRecDepth 8192 in
/-- **One attempt of the simulator with searches of the instance returns a view with
probability at least `(1 / 2) ^ 18`**, for every statement:
`(1 / 2) ^ 16 * (1 / 2) * (1 / 2) + pmWorkSimFailProb ≤ 1`. The attempt without searches
keeps something with probability at least `(1 / 2) ^ 17` (`pm_romFailProb_add_le_one`), and
the six searches reach no cap with probability at least `1 / 2`, independently. The sum form
`weaveSim_fail_prob_le` gives nothing here, since `6 / 2 ^ 8` is more than `(1 / 2) ^ 17`. -/
theorem pm_workSimFailProb_add_le_one (x : Unit) :
    (1 / 2 : ℝ≥0∞) ^ 16 * (1 / 2) * (1 / 2) + pmWorkSimFailProb basis g dual rho Why x ≤ 1 := by
  obtain ⟨c₁, c₂, c₃⟩ := pm_coinCount
  obtain ⟨s₁, s₂, s₃⟩ :=
    RecoveryRomMini.miniWorkChains_searchBlocks (pmReading.nh + (ℰ).np + 13) 5 12 pm_n₁_le
      (by decide) (by decide)
  refine weaveSim_pass_prob_ge (ℒ).st₁.steps (ℒ).st₂.steps (ℒ).st₃.steps c₁ c₂ c₃ (2 ^ 14)
    (2 ^ 6) (2 ^ 6) s₁ s₂ s₃ _ ?_
    ((add_le_add le_rfl (RecoveryRomMini.miniWorkChains_overflow_le _ _ _)).trans
      half_add_six_le_one)
  have h := pm_romFailProb_add_le_one (Why := Why) basis g dual rho x
  rw [← pm_sqSimView₃_none_prob] at h
  exact h

/-- The probability that the hashed prover with searches of the instance hands a proof to
the observer within `c` attempts: the probability of `some true` in the real game
`fsOpenSeededGame` of `PmWorkPlainStatement`, for the first phase `pre` of the observer and
the second phase that returns whether it got a proof. -/
noncomputable def pmWorkPublishProb (Why : Type) (x : Unit) (w : Fin 8 × Fin 8)
    (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 1 + 2 ^ 1)) → List Digest) (c : ℕ)
    (pre : Blake2sComp Aux) : ℝ≥0∞ :=
  (fsOpenSeededGame (κ := Blake2sOracle.rowSalts) (Sd := Digest × Digest)
    (twoSeedInput (saltBlocks 1)) (saltBlocks 1 + saltBlocks 1) (blake2sSaltExpand 1 1)
    (workProver₃ (P := 𝒫) ℰ Why 𝒟 (nvPiv 45) 𝒮 (ℋ).committed ((ℋ).model 𝒫)
      PallasRunMini.Sat (ℒ).rules paths₁ paths₂ pmSer pmSer 𝒦
      (stage₁ (nvG 45) 4 4 (pmReading.nh + (ℰ).np)) (stage₂ (nvG 45) 4)
      (stage₃ (nvG 45) 4 4) (ℒ).st₁.steps (ℒ).st₂.steps (ℒ).st₃.steps x w)
    (weaveRules (ℒ).st₁.steps (ℒ).st₂.steps (ℒ).st₃.steps
      (sqRules₃ (P := 𝒫) ℰ Why 𝒟 (nvPiv 45) 𝒮 (ℋ).committed ((ℋ).model 𝒫)
        PallasRunMini.Sat (stage₁ (nvG 45) 4 4 (pmReading.nh + (ℰ).np)) (stage₂ (nvG 45) 4)
        (stage₃ (nvG 45) 4 4) x w (stop₂ (nvG 45) 1) (stop₃ (nvG 45) 4 4 1))
      (2 ^ 14) (2 ^ 6) (2 ^ 6)) c
    ((prodLaw (tapes (ℰ).laws (schedule PallasRunMini.profile)).prover
      (uniform ((nvS 45).PadIdx → F128))).map fun ω => ((ω, default), default, default))
    (workGood (ℒ).st₁.steps (ℒ).st₂.steps (ℒ).st₃.steps
      (stage₁ (nvG 45) 4 4 (pmReading.nh + (ℰ).np)).sum (stage₂ (nvG 45) 4).sum
      (stage₃ (nvG 45) 4 4).sum (2 ^ 14) (2 ^ 6) (2 ^ 6) (romGood₃ 1 1)) pre
    fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some true}

set_option maxRecDepth 4096 in
/-- **The hashed prover with searches of the instance publishes within `c` attempts with
probability at least `1 - pmWorkSimFailProb ^ c - ε`**, where `ε` is
`blake2sSaltSeedBound + blake2sOpenWorkBound`, for every cap `c` and every first phase of the
observer with budget `q₁`. The observer asks nothing after the proof. -/
theorem pm_work_publish_prob_ge
    (Dl : DualBasis 128 (fun x i => Trace.tr 128 (dual i * x)) basis dual rho) {x : Unit}
    {w : Fin 8 × Fin 8} (hsat : PallasRunMini.Sat x w)
    (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 1 + 2 ^ 1)) → List Digest) (c : ℕ)
    {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux} (hpre : pre.QueryBound q₁) :
    1 ≤ pmWorkPublishProb basis g dual rho Why x w paths₁ paths₂ c pre +
      (pmWorkSimFailProb basis g dual rho Why x ^ c +
        (blake2sSaltSeedBound 1 1 c q₁ (fun _ => 0) +
          blake2sOpenWorkBound 1 1 ((stage₁ (nvG 45) 4 4 (pmReading.nh + (ℰ).np)).sum + 2 ^ 14)
            ((stage₂ (nvG 45) 4).sum + 2 ^ 6) ((stage₃ (nvG 45) 4 4).sum + 2 ^ 6) c q₁
            (fun _ => 0) 0)) :=
  fsOpenSeededGame_publish_prob_ge _ _ _ _ _ c _ _ pre _
    (pm_rom_full_work_plain_rust_run_successOnly_finite_security (Why := Why) basis g dual rho
      Dl hsat paths₁ paths₂ c hpre (post := fun o _ => MultiOracleComp.pure o.isSome)
      (q₃ := fun _ => 0) fun _ _ => QueryBound.pure _ _).2.2

/-- The three stages of the instance with searches have few blocks:
`N + 70 + 5 * N ^ 2 ≤ 2 ^ (256 - 19)` for their number `N`. -/
theorem pm_work_blocks_le :
    (stage₁ (nvG 45) 4 4 (pmReading.nh + (ℰ).np)).sum + 2 ^ 14 +
        ((stage₂ (nvG 45) 4).sum + 2 ^ 6) + ((stage₃ (nvG 45) 4 4).sum + 2 ^ 6) + 70 +
      5 * ((stage₁ (nvG 45) 4 4 (pmReading.nh + (ℰ).np)).sum + 2 ^ 14 +
        ((stage₂ (nvG 45) 4).sum + 2 ^ 6) + ((stage₃ (nvG 45) 4 4).sum + 2 ^ 6)) ^ 2 ≤
      2 ^ (256 - 19) := by
  obtain ⟨h₁, h₂, h₃⟩ := pm_sizes
  refine blocks_le_of_le ?_ (by norm_num)
  rw [UInt64.size] at h₁ h₂ h₃
  linarith

/-- **With one attempt and an observer that asks nothing, the hashed prover with searches of
the instance publishes with probability at least `(1 / 2) ^ 19`.** One attempt of the
simulator with searches returns a view with probability at least `(1 / 2) ^ 18`
(`pm_workSimFailProb_add_le_one`), and the distance of the endpoint is at most
`(1 / 2) ^ 19`. -/
theorem pm_work_publish_prob_one_ge
    (Dl : DualBasis 128 (fun x i => Trace.tr 128 (dual i * x)) basis dual rho) {x : Unit}
    {w : Fin 8 × Fin 8} (hsat : PallasRunMini.Sat x w)
    (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 1 + 2 ^ 1)) → List Digest) :
    (1 / 2 : ℝ≥0∞) ^ 19 ≤ pmWorkPublishProb basis g dual rho Why x w paths₁ paths₂ 1
      (MultiOracleComp.pure ()) := by
  refine publish_prob_ge_of_pass ?_
    (pm_work_publish_prob_ge basis g dual rho Dl hsat paths₁ paths₂ 1
      (QueryBound.pure () fun _ => 0))
    (blake2sSeedOpenWorkBound_one_le_half_pow _ _ _ 19 (by decide) pm_work_blocks_le)
  rw [half_pow_add_half_pow, pow_succ, pow_succ]
  exact pm_workSimFailProb_add_le_one basis g dual rho x

/-- The statement that the hashed prover with searches of the instance publishes, for a
basis, a pair, a cap and a first phase of the observer. One attempt of the simulator with
searches returns a view with probability at least `(1 / 2) ^ 18`. Within `c` attempts the
hashed prover hands a proof to the observer with probability at least
`1 - pmWorkSimFailProb ^ c - ε`, for the distance `ε` of the endpoint. With one attempt and
an observer that asks nothing it does so with probability at least `(1 / 2) ^ 19`. -/
def PmWorkPublishStatement (Why : Type) (x : Unit) (w : Fin 8 × Fin 8)
    (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 1 + 2 ^ 1)) → List Digest) (c : ℕ)
    (q₁ : Blake2sOracle → ℕ) (pre : Blake2sComp Aux) : Prop :=
  (1 / 2 : ℝ≥0∞) ^ 16 * (1 / 2) * (1 / 2) + pmWorkSimFailProb basis g dual rho Why x ≤ 1 ∧
  1 ≤ pmWorkPublishProb basis g dual rho Why x w paths₁ paths₂ c pre +
    (pmWorkSimFailProb basis g dual rho Why x ^ c +
      (blake2sSaltSeedBound 1 1 c q₁ (fun _ => 0) +
        blake2sOpenWorkBound 1 1 ((stage₁ (nvG 45) 4 4 (pmReading.nh + (ℰ).np)).sum + 2 ^ 14)
          ((stage₂ (nvG 45) 4).sum + 2 ^ 6) ((stage₃ (nvG 45) 4 4).sum + 2 ^ 6) c q₁
          (fun _ => 0) 0)) ∧
  (1 / 2 : ℝ≥0∞) ^ 19 ≤ pmWorkPublishProb basis g dual rho Why x w paths₁ paths₂ 1
    (MultiOracleComp.pure ())

end Instance

section Exists

variable {Why Aux γ : Type}

set_option maxRecDepth 4096 in
/-- **The endpoint with proofs of work and the Pallas side modelled, and a hashed prover that
publishes.** `PmWorkPlainStatement` with `PmWorkPublishStatement` added: for the same basis and
pair, the real game `fsOpenSeededGame` of the endpoint, with its six searches, hands a proof to an
observer who reports whether it got one, with probability at least `1 - pmWorkSimFailProb ^ c - ε`
within `c` attempts, where `pmWorkSimFailProb ≤ 1 - (1 / 2) ^ 18` and `ε` is
`blake2sSaltSeedBound + blake2sOpenWorkBound`, and with probability at least `(1 / 2) ^ 19` with one
attempt and an observer that asks nothing. It is a consistency check: the values are those of the
instance, and what is degenerate is listed at
`pm_rom_full_work_plain_rust_run_successOnly_finite_security`. -/
theorem exists_pm_rom_full_work_plain_rust_run_publishing_successOnly_finite_security
    (g : F128ˣ)
    (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 1 + 2 ^ 1)) → List Digest) (c : ℕ)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃) :
    ∃ (basis dual : Fin 128 → F128) (rho : F128) (x : Unit) (w : Fin 8 × Fin 8),
      PallasRunMini.Sat x w ∧
        PmWorkPlainStatement basis g dual rho Why x w paths₁ paths₂ c q₁ q₃ pre post ∧
        PmWorkPublishStatement basis g dual rho Why x w paths₁ paths₂ c q₁ pre := by
  obtain ⟨basis, dual, rho, Dl, -⟩ := exists_dualBasis F128.card
  exact ⟨basis, dual, rho, (), (2, 3), PallasRunMini.sat_two_three,
    pm_rom_full_work_plain_rust_run_successOnly_finite_security basis g dual rho Dl
      PallasRunMini.sat_two_three paths₁ paths₂ c hpre hpost,
    pm_workSimFailProb_add_le_one basis g dual rho (),
    pm_work_publish_prob_ge basis g dual rho Dl PallasRunMini.sat_two_three paths₁ paths₂ c
      hpre,
    pm_work_publish_prob_one_ge basis g dual rho Dl PallasRunMini.sat_two_three paths₁ paths₂⟩

end Exists

end PallasNvMini

end PQZcash.Hinoki.ZK
