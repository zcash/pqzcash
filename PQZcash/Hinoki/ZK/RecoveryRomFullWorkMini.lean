module

public import PQZcash.Hinoki.ZK.RecoveryRomFullWork
public import PQZcash.Hinoki.ZK.RecoveryRomFullRust
public import PQZcash.Hinoki.ZK.RecoveryRomWorkComplete
public import PQZcash.Hinoki.ZK.SearchTapeOverflow

@[expose] public section

/-!
# The assembled endpoint with proofs of work is not vacuous

`Recovery.recovery_model_rom_full_work_rust_run_successOnly_finite_security`
(`RecoveryRomFullWork.lean`) is the random-oracle endpoint over the five chains of the Rust
with searches, with the coins of the opening read as the Rust reads them. This file proves
every hypothesis of it at the miniature of `RecoveryRomFullRust.lean`, for a layout with six
searches, and shows that the simulator with searches returns a view on some randomness. It is
a consistency check of the hypotheses.

## Results

* `RecoveryRomMini.miniWorkChains`: `rustWorkChains` with one squeeze in the witness-binding
  chain; a search and a squeeze in each of the circuit chain, the reduction chain and the
  ring-switch chain; and a search before the squeezes of each of the three stages of the
  opening chain. The search of the circuit chain has the circuit format and the test
  `circuitWorkOk`. The five others have the format of `grind` and a test of 2 bits.
  `miniWorkChains_valid` proves its laws.
* `RecoveryRomMini.miniWorkChains_overflow_lt_one`: the six searches reach a cap with
  probability at most `6 / 2 ^ 8`.
* `NovelCheckMini.exists_nv_workSimView₃_isSome`: the simulator with searches returns a view
  on some randomness.

## What is degenerate

The sizes are not those of Recovery, both positions of each level are opened, the binding points are
constants, and no value of the passing probability is proved here. And for the searches: there are
six, one in each chain or stage that has one in the Rust, not 414; their caps are the caps
`2 ^ bits * 8` of the model; the headers of the chains are empty but for the contexts that link
them; and each of the first four chains has one squeeze.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open scoped ENNReal

/-! ## Schedules that end with squeezes -/

section Schedule

variable {B : Type}

/-- A schedule of `m` squeezes has `m` `coin` rounds. -/
theorem coinCount_replicate_coin (m lead : ℕ) :
    coinCount (List.replicate m (WStep.coin lead : WStep B)) = m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.replicate_succ, coinCount, ih]

/-- A schedule of `m` squeezes has, besides the blocks of its `coin` rounds, the lead blocks
of each squeeze. -/
theorem searchBlocks_replicate_coin (m lead : ℕ) :
    searchBlocks (List.replicate m (WStep.coin lead : WStep B)) = lead * m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.replicate_succ, searchBlocks, ih, Nat.mul_succ, Nat.add_comm]

/-- A schedule of squeezes has no search that reaches a cap. -/
theorem overflowBound_replicate_coin [Fintype B] [Nonempty B] (m lead : ℕ) :
    overflowBound (List.replicate m (WStep.coin lead : WStep B)) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.replicate_succ, overflowBound, ih]

/-- A function to `Option` that is `none` with probability less than `1` has a value. -/
theorem exists_ne_none_of_prob_lt_one {α β : Type} (p : PMF α) (f : α → Option β)
    (h : (p.map f).toOuterMeasure {none} < 1) : ∃ a, f a ≠ none := by
  by_contra hn
  have e : f = Function.const α none := funext fun a => not_not.mp fun ha => hn ⟨a, ha⟩
  rw [e, PMF.map_const, PMF.toOuterMeasure_apply_singleton, PMF.pure_apply_self] at h
  exact lt_irrefl _ h

end Schedule

namespace RecoveryRomMini

/-- The layout of the miniature with searches: the five chains of `rustWorkChains`, no
statement bytes, no header but the contexts that link the chains, the message of a round
absorbed as one message, 32 bytes sampled in every round and 2 bits in every search of the
format of `grind`. A squeeze is the step `coin 2`: the digest of the state, the root of the
stream and block `0`. The first stage has one squeeze in the witness-binding chain; a search
of the circuit format and a squeeze in the circuit chain; a search and a squeeze in each of
the reduction chain and the ring-switch chain; and a search and `n₁` squeezes in the opening
chain. The second stage has a search and `n₂` squeezes, the third a search and `n₃`. The
search of the circuit chain is `work 2`, a squeeze of its seed, with the cap `2 ^ 10 * 8`.
The others are `work 0`, on a digest, with the cap `2 ^ 2 * 8`. -/
def miniWorkChains (n₁ n₂ n₃ : ℕ) : WorkChainLayout :=
  rustWorkChains [.coin 2] [.work 2 circuitWorkOk (2 ^ 10 * 8), .coin 2]
    [.work 0 (blake2sWorkOk 2) (2 ^ 2 * 8), .coin 2]
    [.work 0 (blake2sWorkOk 2) (2 ^ 2 * 8), .coin 2]
    (.work 0 (blake2sWorkOk 2) (2 ^ 2 * 8) :: List.replicate n₁ (.coin 2)) [] []
    (fun _ _ _ => []) (fun _ _ => []) (fun _ _ => []) (fun a => [a]) (fun _ => 32) (fun _ => 2)
    (fun _ => 0)
    { steps := .work 0 (blake2sWorkOk 2) (2 ^ 2 * 8) :: List.replicate n₂ (.coin 2),
      len := fun _ => 32, bits := fun _ => 2, blk := fun _ => 0 }
    { steps := .work 0 (blake2sWorkOk 2) (2 ^ 2 * 8) :: List.replicate n₃ (.coin 2),
      len := fun _ => 32, bits := fun _ => 2, blk := fun _ => 0 }

/-- The layout of the miniature with searches is valid. -/
theorem miniWorkChains_valid (n₁ n₂ n₃ : ℕ) : (miniWorkChains n₁ n₂ n₃).Valid :=
  rustWorkChains_valid _ _ _ _ _ [] [] _ _ _ _ _ _ _ _ _ (by simp) (by simp) (by simp) (by simp)
    (by simp) (fun a ha x hx => by rw [List.mem_singleton.1 hx]; exact ha) (fun _ => by norm_num)
    (fun _ => by norm_num) (fun _ => by norm_num)
    ⟨fun _ => by norm_num, fun _ => by norm_num, fun _ => by norm_num, fun _ => by norm_num⟩
    ⟨fun _ => by norm_num, fun _ => by norm_num, fun _ => by norm_num, fun _ => by norm_num⟩

/-- The `coin` rounds of the three stages of the layout: `n₁ + 4`, `n₂` and `n₃`. -/
theorem miniWorkChains_coinCount (n₁ n₂ n₃ : ℕ) :
    coinCount (miniWorkChains n₁ n₂ n₃).st₁.steps = n₁ + 4 ∧
      coinCount (miniWorkChains n₁ n₂ n₃).st₂.steps = n₂ ∧
      coinCount (miniWorkChains n₁ n₂ n₃).st₃.steps = n₃ := by
  simp [miniWorkChains, rustWorkChains, coinCount, coinCount_replicate_coin]

/-- The blocks of the three stages of the layout that are not blocks of `coin` rounds: at
most `2 ^ 14`, `2 ^ 6` and `2 ^ 6`, for at most `4041`, `15` and `15` squeezes of the opening
chain. A squeeze has two such blocks, the digest and the root. -/
theorem miniWorkChains_searchBlocks (n₁ n₂ n₃ : ℕ) (h₁ : n₁ ≤ 4041) (h₂ : n₂ ≤ 15)
    (h₃ : n₃ ≤ 15) :
    searchBlocks (miniWorkChains n₁ n₂ n₃).st₁.steps ≤ 2 ^ 14 ∧
      searchBlocks (miniWorkChains n₁ n₂ n₃).st₂.steps ≤ 2 ^ 6 ∧
      searchBlocks (miniWorkChains n₁ n₂ n₃).st₃.steps ≤ 2 ^ 6 := by
  simp only [miniWorkChains, rustWorkChains, List.cons_append, List.nil_append, searchBlocks,
    searchBlocks_replicate_coin]
  omega

/-- The six searches of the layout reach a cap with probability at most `6 / 2 ^ 8`: each has
the cap `D * 8` of the model, for a test that accepts with probability `1 / D`. -/
theorem miniWorkChains_overflow_le (n₁ n₂ n₃ : ℕ) :
    overflowBound (miniWorkChains n₁ n₂ n₃).st₁.steps +
        (overflowBound (miniWorkChains n₁ n₂ n₃).st₂.steps +
          overflowBound (miniWorkChains n₁ n₂ n₃).st₃.steps) ≤ 6 * ((2 : ℝ≥0∞) ^ 8)⁻¹ := by
  have hc := circuit_work_modelCap_prob_le 8
  have hb := blake2s_work_modelCap_prob_le (bits := 2) (by norm_num) 8
  have e : (6 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 8)⁻¹ =
      ((2 ^ 8)⁻¹ + ((2 ^ 8)⁻¹ + ((2 ^ 8)⁻¹ + (2 ^ 8)⁻¹))) + ((2 ^ 8)⁻¹ + (2 ^ 8)⁻¹) := by
    ring
  rw [e]
  simp only [miniWorkChains, rustWorkChains, List.cons_append, List.nil_append, overflowBound,
    overflowBound_replicate_coin, add_zero]
  exact add_le_add (add_le_add hc (add_le_add hb (add_le_add hb hb))) (add_le_add hb hb)

/-- The six searches of the layout reach a cap with probability less than `1`. -/
theorem miniWorkChains_overflow_lt_one (n₁ n₂ n₃ : ℕ) :
    overflowBound (miniWorkChains n₁ n₂ n₃).st₁.steps +
        (overflowBound (miniWorkChains n₁ n₂ n₃).st₂.steps +
          overflowBound (miniWorkChains n₁ n₂ n₃).st₃.steps) < 1 := by
  refine (miniWorkChains_overflow_le n₁ n₂ n₃).trans_lt ?_
  rw [← div_eq_mul_inv, ENNReal.div_lt_iff (by norm_num) (by norm_num)]
  norm_num

end RecoveryRomMini

namespace NovelCheckMini

open PQZcash.Fields LinearMap Module Fold Peel Level Disclosures LayoutS Schedule Checks
  Recovery CompactS RustDecoder NovelCoins GoodProb GoodCheck Novel BlockField

/-- The numbers of squeezes of the three stages of the miniature: `n + 17`, `5` and `12`. -/
theorem nv_stage_sums (n : ℕ) :
    (stage₁ (nvG 11) 4 4 n).sum = n + 17 ∧ (stage₂ (nvG 11) 4).sum = 5 ∧
      (stage₃ (nvG 11) 4 4).sum = 12 := by
  obtain ⟨h₁, h₂, h₃⟩ := nv_stages n
  rw [h₁, h₂, h₃]
  simp

section Instance

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Why : Type}

variable (k : F128) (basis dual : Fin 128 → F128) (rho : F128)

local notation "𝒫" => (TablesMini.compiled (Fp := Fp) (Fq2 := Fq2) (Hd := Bool)
  (Pins := NvPins) k basis dual rho)

local notation "ℰ" => (rustDecoder (Fp := Fp) (Fq2 := Fq2) (nvReading 11) (fun _ => 0)
  Novel.beta128 8 1 1 4 4 nv_queries_le nv_queries_le TablesMini.profile)

local notation "𝒟" => (nvDataLayout TablesMini.profile 1 11 nv_dataWords_le)

local notation "ℒ" =>
  (RecoveryRomMini.miniWorkChains (HeaderReading.nh (nvReading 11) + Decoder.np ℰ + 13) 5 12)

variable {Aux γ : Type}

omit [Fintype Fp] [Fintype Fq2] in
/-- The opening chain of the first stage of the miniature has at most `4041` squeezes. -/
theorem nv_n₁_le : (nvReading 11).nh + (ℰ).np + 13 ≤ 4041 := by
  simp only [Decoder.np, rustDecoder, nvReading]
  decide

omit [Fintype Fp] [Fintype Fq2] in
/-- The schedule of each stage of the layout of the miniature has one `coin` round for each
squeeze of the stage. -/
theorem nv_coinCount :
    coinCount (ℒ).st₁.steps = (stage₁ (nvG 11) 4 4 ((nvReading 11).nh + (ℰ).np)).sum ∧
      coinCount (ℒ).st₂.steps = (stage₂ (nvG 11) 4).sum ∧
      coinCount (ℒ).st₃.steps = (stage₃ (nvG 11) 4 4).sum := by
  obtain ⟨h₁, h₂, h₃⟩ := nv_stage_sums ((nvReading 11).nh + (ℰ).np)
  obtain ⟨c₁, c₂, c₃⟩ :=
    RecoveryRomMini.miniWorkChains_coinCount ((nvReading 11).nh + (ℰ).np + 13) 5 12
  exact ⟨c₁.trans h₁.symm, c₂.trans h₂.symm, c₃.trans h₃.symm⟩

/-- **The simulator with searches of the miniature returns a view on some randomness.** The
function `workSimView₃`, which the simulated game of the endpoint evaluates on each attempt,
is not the constant `none`: `sqSimView₃` returns a view on some randomness
(`exists_nv_sqSimView₃_isSome`), and for that view the tapes of the searches leave no woven
view with probability at most `6 / 2 ^ 8` (`weaveView_none_prob_le`,
`miniWorkChains_overflow_le`). Neither the randomness nor the tapes are exhibited. -/
theorem exists_nv_workSimView₃_isSome (x : F128) :
    ∃ ρ, (workSimView₃ (P := 𝒫) ℰ Why 𝒟 (nvPiv 11) nvSer nvSer
      (stage₁ (nvG 11) 4 4 ((nvReading 11).nh + (ℰ).np)) (stage₂ (nvG 11) 4)
      (stage₃ (nvG 11) 4 4) (ℒ).st₁.steps (ℒ).st₂.steps (ℒ).st₃.steps
      (wideSlices (P := 𝒫) ℰ Why 𝒟
        (rustCode_reads (nvReading 11) (fun _ => (0 : Fq2)) Novel.beta128 8 1 1 4 4
          nv_queries_le nv_queries_le TablesMini.profile))
      (stop₂ (nvG 11) 1) (stop₃ (nvG 11) 4 4 1) (2 ^ 14) (2 ^ 6) (2 ^ 6) x ρ).isSome =
        true := by
  obtain ⟨ρ, hρ⟩ := exists_nv_sqSimView₃_isSome (Fp := Fp) (Fq2 := Fq2) (Why := Why) k basis
    dual rho x
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hρ
  obtain ⟨c₁, c₂, c₃⟩ := nv_coinCount (Fp := Fp) (Fq2 := Fq2)
  obtain ⟨s₁, s₂, s₃⟩ :=
    RecoveryRomMini.miniWorkChains_searchBlocks ((nvReading 11).nh + (ℰ).np + 13) 5 12
      (nv_n₁_le (Fp := Fp) (Fq2 := Fq2)) (by decide) (by decide)
  obtain ⟨u, hu⟩ := exists_ne_none_of_prob_lt_one _ _
    ((weaveView_none_prob_le (h₁ := 1) (h₂ := 1) (ℒ).st₁.steps (ℒ).st₂.steps (ℒ).st₃.steps
      c₁ c₂ c₃ (2 ^ 14) (2 ^ 6) (2 ^ 6) s₁ s₂ s₃ v).trans_lt
      (RecoveryRomMini.miniWorkChains_overflow_lt_one _ _ _))
  refine ⟨(ρ, u), ?_⟩
  unfold workSimView₃ workSimViewChk₃ weaveSim
  unfold sqSimView₃ at hv
  rw [hv, Option.bind_some]
  exact Option.isSome_iff_ne_none.mpr hu

end Instance

end NovelCheckMini

end PQZcash.Hinoki.ZK
