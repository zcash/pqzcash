module

public import PQZcash.Hinoki.ZK.OpenWorkChains
public import PQZcash.Hinoki.ZK.OpenWorkRoundsDue

@[expose] public section

/-!
# Fiat–Shamir with proofs of work, for any round at which the prover sends

`OpenWorkChains.lean` proves the retry theorem with an early opening and proofs of work for the
prover with searches `weaveProver₃`, which sends its message at the gate of a `coin` step. This
file proves it for `weaveProverAt₃` (`OpenWorkRoundsDue.lean`), which sends at any rounds that
obey `DueLaws`. The order of the Rust, a message before the search that precedes its block of
the game, is the instance `firstAt` (`SearchTapeDue.lean`).

* `workGoodAt_go`: a passing view belongs to an attempt that went on after its first two
  stages.
* `blake2s_shape_weaveAt_seeded_open_run_forget_error_bound`: the game of the hashed prover is
  within the bound of `blake2s_shape_weave_seeded_open_run_forget_error_bound` of the simulated
  game, given the interactive statement of the prover without searches and the shape
  `OpenShape`.

## What is not proved here

The shape is a hypothesis; `WorkChainsFirst.lean` proves it for a layout with several chains.
The Recovery endpoints (`RecoveryRomFullWork.lean` and the files above it) are stated for
`weaveProver₃`; `RecoveryRomFirstWork.lean` states the endpoint of the table model for
`weaveProverAt₃` at the rounds `firstAt`.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp PQZcash.Fields CompPoly
open CompPoly.Bytes CompPoly.DelimitedCodec
open MeasureTheory
open scoped ENNReal

section Weave

variable {h₁ h₂ : ℕ} {Ω Aux β : Type} (due₁ due₂ due₃ : List Block → Bool)
  (st₁ st₂ st₃ : List (WStep Block)) (R R₀ : Rules₃)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
  (rows₁ : Ω → Fin (2 ^ h₁) → List F128) (rows₂ : Ω → List Block → Fin (2 ^ h₂) → List F128)
  (msg₁ : Ω → List Block → List UInt8) (msg₂ : Ω → List Block → List Block → List UInt8)
  (msg₃ : Ω → List Block → List Block → List Block → List UInt8)
  (opened₁ : Ω → List Block → List Block → Finset (Fin (2 ^ h₁ + 2 ^ h₂)))
  (opened : Ω → List Block → List Block → List Block → Finset (Fin (2 ^ h₁ + 2 ^ h₂)))

/-- A passing view of the prover with searches belongs to an attempt that went on after its
first two stages: these ended in order, and the attempt without searches went on. Conditional
on `hg` and `hgood₀`. -/
theorem workGoodAt_go {good₀ g : Blake2sView₃ h₁ h₂ → Bool}
    (hg : ∀ v b₁ b₂ b₃, g (weaveOfAt due₁ due₂ due₃ st₁ st₂ st₃ v b₁ b₂ b₃) = good₀ v)
    (S : OpenRules Ω Block) (K₁ K₂ K₃ : ℕ)
    (hgood₀ : ∀ ω c₁ c₂ c₃,
      good₀ ((rulesProver₃ R₀ h₁ h₂ paths₁ paths₂ rows₁ rows₂ msg₁ msg₂ msg₃ opened₁
        opened).view ω c₁ c₂ c₃) = true → S.go₁ ω c₁ = true ∧ S.go₂ ω c₁ c₂ = true)
    (ω : Ω) (b₁ b₂ b₃ : List Block)
    (hgd : workGoodAt due₁ due₂ due₃ st₁ st₂ st₃ S.N₁ S.N₂ S.N₃ K₁ K₂ K₃ g
      ((weaveProverAt₃ due₁ due₂ due₃ st₁ st₂ st₃ R paths₁ paths₂ rows₁ rows₂ msg₁ msg₂ msg₃ opened₁
        opened).view ω b₁ b₂ b₃) = true) :
    (weaveRulesAt due₁ due₂ due₃ st₁ st₂ st₃ S K₁ K₂ K₃).go₁ ω b₁ = true ∧
      (weaveRulesAt due₁ due₂ due₃ st₁ st₂ st₃ S K₁ K₂ K₃).go₂ ω b₁ b₂ = true := by
  have hst : stageOkAt due₁ st₁ S.N₁ K₁ b₁ = true ∧ stageOkAt due₂ st₂ S.N₂ K₂ b₂ = true ∧
      stageOkAt due₃ st₃ S.N₃ K₃ b₃ = true := by
    simp only [workGoodAt, Bool.and_eq_true] at hgd
    exact ⟨hgd.1.1.1, hgd.1.1.2, hgd.1.2⟩
  obtain ⟨o₁, o₂, o₃⟩ := hst
  replace hgd := (congrArg (workGoodAt due₁ due₂ due₃ st₁ st₂ st₃ S.N₁ S.N₂ S.N₃ K₁ K₂ K₃ g)
    (weaveProverAt₃_view due₁ due₂ due₃ st₁ st₂ st₃ R R₀ paths₁ paths₂ rows₁ rows₂ msg₁ msg₂ msg₃
      opened₁ opened ω b₁ b₂ b₃ (pendOf_of_stageOkAt o₁) (pendOf_of_stageOkAt o₂)
      (pendOf_of_stageOkAt o₃))).symm.trans hgd
  simp only [workGoodAt, Bool.and_eq_true] at hgd
  obtain ⟨g₁, g₂⟩ := hgood₀ ω _ _ _ ((hg _ _ _ _).symm.trans hgd.2)
  exact ⟨Bool.and_eq_true_iff.2 ⟨o₁, g₁⟩, Bool.and_eq_true_iff.2 ⟨o₂, g₂⟩⟩

/-- **Fiat–Shamir with retries, an early opening, derived salts and proofs of work, for a
prover that sends at any due rounds, from the interactive statement of the prover without
searches and the shape.** For rules `R`, schedules `st₁`, `st₂`, `st₃`, rounds `due₁`, `due₂`,
`due₃` that obey `DueLaws`, and stop rules `S` of the prover without searches: the game
`fsOpenSeededGame` of `weaveProverAt₃` with the stop rules `weaveRulesAt` is within
`blake2sSaltSeedBound h₁ h₂ c q₁ q₃ +
  blake2sOpenWorkBound h₁ h₂ (S.N₁ + K₁) (S.N₂ + K₂) (S.N₃ + K₃) c q₁ q₃ εint`
of the simulated game `fsOpenRunGame` on `weaveSimAt`. The bound is that of
`blake2s_shape_weave_seeded_open_run_forget_error_bound`, which is the case of the gates
(`gateAt`); with `firstAt` the prover sends its message before the search that precedes the
block of the game.

Conditional on `hS`, the shape of `weaveProverAt₃` in the format of `R`, for any input `winp`
of a search on the seed `blockSeed` (`WorkChainLayout.openShape_weaveAt` proves it for a layout
with several chains and any short framers); on `hg`, `hgood₀` and `hint`, for the prover
without searches in the format of any rules `R₀`; on the laws of the due rounds; and on the
budgets.

Not claimed: that the Rust sends at these rounds, and anything about the probability that an
attempt passes the public test `workGoodAt`. -/
theorem blake2s_shape_weaveAt_seeded_open_run_forget_error_bound (hD₁ : DueLaws st₁ due₁)
    (hD₂ : DueLaws st₂ due₂) (hD₃ : DueLaws st₃ due₃) (S : OpenRules Ω Block)
    (K₁ K₂ K₃ : ℕ) {rootOf : Context × List UInt8 → Digest} {Kx : Type}
    {winp : List UInt8 → Kx → Context × List UInt8} {kval : Kx → Prop}
    {seed₁ : Ω → List Block → Option (ℕ × Kx)}
    {seed₂ : Ω → List Block → List Block → Option (ℕ × Kx)}
    {seed₃ : Ω → List Block → List Block → List Block → Option (ℕ × Kx)}
    (hS : OpenShape
      (weaveProverAt₃ due₁ due₂ due₃ st₁ st₂ st₃ R paths₁ paths₂ rows₁ rows₂ msg₁ msg₂ msg₃ opened₁
        opened)
      (weaveRulesAt due₁ due₂ due₃ st₁ st₂ st₃ S K₁ K₂ K₃) rootOf blockSeed winp kval seed₁ seed₂
      seed₃)
    (c : ℕ) (μ : PMF Ω) {R' : Type} [Fintype R'] [Nonempty R']
    (sim : R' → Option (Blake2sView₃ h₁ h₂)) (good₀ g : Blake2sView₃ h₁ h₂ → Bool)
    (hg : ∀ v b₁ b₂ b₃, g (weaveOfAt due₁ due₂ due₃ st₁ st₂ st₃ v b₁ b₂ b₃) = good₀ v)
    (hgood₀ : ∀ ω c₁ c₂ c₃,
      good₀ ((rulesProver₃ R₀ h₁ h₂ paths₁ paths₂ rows₁ rows₂ msg₁ msg₂ msg₃ opened₁
        opened).view ω c₁ c₂ c₃) = true → S.go₁ ω c₁ = true ∧ S.go₂ ω c₁ c₂ = true)
    {εint : ℝ≥0∞}
    (hint : EventClose
      ((openView
        (rulesProver₃ R₀ h₁ h₂ paths₁ paths₂ rows₁ rows₂ msg₁ msg₂ msg₃ opened₁ opened) S
          μ).map (forgetView good₀)) ((uniform R').map sim) εint)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sProof₃ → Aux → Blake2sComp β}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃) :
    EventClose
      (fsOpenSeededGame (κ := Blake2sOracle.rowSalts) (Sd := Digest × Digest)
        (twoSeedInput (saltBlocks h₁)) (saltBlocks h₁ + saltBlocks h₂) (blake2sSaltExpand h₁ h₂)
        (weaveProverAt₃ due₁ due₂ due₃ st₁ st₂ st₃ R paths₁ paths₂ rows₁ rows₂ msg₁ msg₂ msg₃
          opened₁ opened)
        (weaveRulesAt due₁ due₂ due₃ st₁ st₂ st₃ S K₁ K₂ K₃) c μ
        (workGoodAt due₁ due₂ due₃ st₁ st₂ st₃ S.N₁ S.N₂ S.N₃ K₁ K₂ K₃ g) pre post)
      (fsOpenRunGame (blake2sLayoutFormat₃ (R.layout h₁ h₂) paths₁ paths₂) c
        (weaveSimAt due₁ due₂ due₃ st₁ st₂ st₃ S.N₁ S.N₂ S.N₃ (K₁ := K₁) (K₂ := K₂) (K₃ := K₃)
          sim) pre post)
      (blake2sSaltSeedBound h₁ h₂ c q₁ q₃ +
        blake2sOpenWorkBound h₁ h₂ (S.N₁ + K₁) (S.N₂ + K₂) (S.N₃ + K₃) c q₁ q₃ εint) :=
  (blake2s_seeded_open_error_bound (R.layout h₁ h₂) paths₁ paths₂ _ _ c _ _ hpre hpost).trans
    (blake2s_layout_fiatShamir_open_shape_run_forget_error_bound (R.layout h₁ h₂) paths₁ paths₂
      _ rootOf (weaveRulesAt due₁ due₂ due₃ st₁ st₂ st₃ S K₁ K₂ K₃) hS c μ _ _
      (workGoodAt_go due₁ due₂ due₃ st₁ st₂ st₃ R R₀ paths₁ paths₂ rows₁ rows₂ msg₁ msg₂ msg₃
        opened₁ opened hg S K₁ K₂ K₃ hgood₀)
      (hint_weaveAt due₁ due₂ due₃ st₁ st₂ st₃ R R₀ paths₁ paths₂ rows₁ rows₂ msg₁ msg₂ msg₃
        opened₁ opened hD₁ hD₂ hD₃ hg S K₁ K₂ K₃ μ sim hint) hpre hpost)

end Weave

end PQZcash.Hinoki.ZK
