module

public import PQZcash.Hinoki.ZK.RecoveryRomWork

@[expose] public section

/-!
# Proofs of work in any transcript layout: two work hashes, and the endpoint given the shape

The Rust has five transcripts, and its circuit transcript has a work hash of another format than
`grind` (`proof/reductions/sumcheck.rs:46-64`). This file has what does not depend on the layout:

* `workQuery₂`: the input of a work hash of either format, on a seed of 32 bytes. The kind
  `Sum.inl (bits, nonce)` is the input of `grind` (`transcript/mod.rs:85-94`,
  `blake2sWorkQuery`), and `Sum.inr nonce` the input of the work hash of the circuit proof
  (`Transcript.circuitWorkQuery`), which has no bits and another context.
* `seedQuery`: the input of a round that is made of an earlier block. Besides the two work
  hashes these are the two later calls of a squeeze: the root of the stream on the digest of
  the state, and a block of the stream on the root. `seedQuery_seed` and `seedQuery_index`
  are the two laws that `OpenShape` asks of the input of a search.
* `blake2s_layout_fiatShamir_open_shape_run_forget_error_bound`: the retry theorem with an early
  opening and proofs of work, for any input of a search, with the bound `blake2sOpenWorkBound`
  (`Blake2sOpenWork.lean`). The seed of a search is `blockSeed` of a block: the digest of `grind`
  and the 32 sampled bytes of the circuit proof are both the 32 bytes of the block of their
  round.
* `blake2s_shape_weave_seeded_open_run_forget_error_bound`: for any rules `R`, the prover with
  searches `weaveProver₃` in the format of `R` and the simulator of the searches, from the
  interactive statement of the prover without searches and the shape `OpenShape`.
* `Recovery.recovery_model_rom_shape_work_run_successOnly_finite_security`: the Recovery
  endpoint with searches in the format of any rules `R`, conditional on `hS`, the shape of
  `Recovery.workProver₃` in that format.

## Any rounds at which the prover sends

`workGoodAt_go` and `blake2s_shape_weaveAt_seeded_open_run_forget_error_bound` are the last two
results for the prover `weaveProverAt₃`, which sends at any rounds that obey `DueLaws`
(`SearchTape.lean`, `OpenWorkRounds.lean`). `workGood_go` and
`blake2s_shape_weave_seeded_open_run_forget_error_bound` are these at the gates. The Recovery
endpoint below is stated at the gates.

## What is not proved here

The shape `hS` is a hypothesis of this file. `WorkChainsShape.lean` proves it for a layout with
several chains and both work hashes (`WorkChainLayout.openShape`). The interactive statement, the
simulator of the searches and the bound do not depend on the layout.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp PQZcash.Fields CompPoly
open CompPoly.Bytes CompPoly.DelimitedCodec
open MeasureTheory
open scoped ENNReal

/-! ## Two formats of the work hash -/

/-- The input of a work hash on the seed `d`. For the kind `Sum.inl (bits, nonce)` it is the
input of `grind`, in the context of the opening work. For `Sum.inr nonce` it is the input of
the work hash of the circuit proof: the seed and the nonce in 8 bytes, in the context of the
circuit work. -/
def workQuery₂ (d : List UInt8) : (ℕ × ℕ) ⊕ ℕ → Context × List UInt8
  | .inl k => blake2sWorkQuery d k
  | .inr n => (.circuitWork, d ++ encodeU64 (UInt64.ofNat n).toNat)

/-- The bits and the nonce of a search fit their fields. -/
def WorkKVal₂ : (ℕ × ℕ) ⊕ ℕ → Prop
  | .inl k => Blake2sKVal k
  | .inr n => n < UInt64.size

/-- The input of a work hash of either format determines the seed. -/
theorem workQuery₂_seed {d d' : List UInt8} {k k' : (ℕ × ℕ) ⊕ ℕ}
    (h : workQuery₂ d k = workQuery₂ d' k') : d = d' := by
  rcases k with k | n <;> rcases k' with k' | n'
  · exact blake2sWorkQuery_seed h
  · exact absurd (Prod.mk.inj h).1 (by decide)
  · exact absurd (Prod.mk.inj h).1 (by decide)
  · exact (List.append_inj' (Prod.mk.inj h).2 (by simp)).1

/-- For a fixed seed it determines the format, the bits and the nonce, if they fit their
fields. -/
theorem workQuery₂_index {d : List UInt8} {k k' : (ℕ × ℕ) ⊕ ℕ} (hk : WorkKVal₂ k)
    (hk' : WorkKVal₂ k') (h : workQuery₂ d k = workQuery₂ d k') : k = k' := by
  rcases k with k | n <;> rcases k' with k' | n'
  · exact congrArg Sum.inl (blake2sWorkQuery_index hk hk' h)
  · exact absurd (Prod.mk.inj h).1 (by decide)
  · exact absurd (Prod.mk.inj h).1 (by decide)
  · have hn := (List.append_inj' (Prod.mk.inj h).2 (by simp)).2
    have h₂ : (UInt64.ofNat n).toNat = (UInt64.ofNat n').toNat :=
      toListLE_inj_of_lt (by exact (UInt64.ofNat n).toNat_lt)
        (by exact (UInt64.ofNat n').toNat_lt) hn
    rw [UInt64.toNat_ofNat_of_lt' hk, UInt64.toNat_ofNat_of_lt' hk'] at h₂
    exact congrArg Sum.inr h₂

/-! ## The rounds that are seeded by a block -/

/-- The kind of a round whose input is made of an earlier block. `work k` is a work hash of
the kind `k`, on a seed. `root` is the root of the stream of a squeeze, on the digest of the
state (`suite.rs:55`). `block i` is block `i` of the stream, on its root (`suite.rs:73-79`). -/
inductive SeedKind where
  | work (k : (ℕ × ℕ) ⊕ ℕ)
  | root
  | block (i : ℕ)

/-- The input of a round of the kind `k` on the 32 bytes `d` of an earlier block. -/
def seedQuery (d : List UInt8) : SeedKind → Context × List UInt8
  | .work k => workQuery₂ d k
  | .root => (.streamRoot, d)
  | .block i => (.streamBlock, d ++ toListLE 4 i)

/-- The bits and the nonce of a search fit their fields, and the index of a block of a stream
fits 4 bytes. -/
def SeedKVal : SeedKind → Prop
  | .work k => WorkKVal₂ k
  | .root => True
  | .block i => i < 2 ^ 32

/-- The context of a work hash is one of the two contexts of the work hashes. -/
theorem workQuery₂_fst (d : List UInt8) (k : (ℕ × ℕ) ⊕ ℕ) :
    (workQuery₂ d k).1 = .openingWork ∨ (workQuery₂ d k).1 = .circuitWork := by
  rcases k with k | n
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The input of a seeded round is not in the context of a chain. -/
theorem seedQuery_isChain (d : List UInt8) (k : SeedKind) :
    (seedQuery d k).1.isChain = false := by
  rcases k with k | _ | i
  · rcases workQuery₂_fst d k with h | h <;>
      (change (workQuery₂ d k).1.isChain = false; rw [h]; rfl)
  · rfl
  · rfl

/-- The input of a seeded round determines the block that it is made of. -/
theorem seedQuery_seed {d d' : List UInt8} {k k' : SeedKind}
    (h : seedQuery d k = seedQuery d' k') : d = d' := by
  have hc := congrArg Prod.fst h
  rcases k with k | _ | i <;> rcases k' with k' | _ | i'
  · exact workQuery₂_seed h
  · rcases workQuery₂_fst d k with h' | h' <;>
      exact absurd (h'.symm.trans hc) (by simp [seedQuery])
  · rcases workQuery₂_fst d k with h' | h' <;>
      exact absurd (h'.symm.trans hc) (by simp [seedQuery])
  · rcases workQuery₂_fst d' k' with h' | h' <;>
      exact absurd (hc.trans h') (by simp [seedQuery])
  · exact (Prod.mk.inj h).2
  · exact absurd hc (by simp [seedQuery])
  · rcases workQuery₂_fst d' k' with h' | h' <;>
      exact absurd (hc.trans h') (by simp [seedQuery])
  · exact absurd hc (by simp [seedQuery])
  · exact (List.append_inj' (Prod.mk.inj h).2 (by simp)).1

/-- For a fixed block it determines the kind, if the indices fit their fields. -/
theorem seedQuery_index {d : List UInt8} {k k' : SeedKind} (hk : SeedKVal k)
    (hk' : SeedKVal k') (h : seedQuery d k = seedQuery d k') : k = k' := by
  have hc := congrArg Prod.fst h
  rcases k with k | _ | i <;> rcases k' with k' | _ | i'
  · exact congrArg SeedKind.work (workQuery₂_index hk hk' h)
  · rcases workQuery₂_fst d k with h' | h' <;>
      exact absurd (h'.symm.trans hc) (by simp [seedQuery])
  · rcases workQuery₂_fst d k with h' | h' <;>
      exact absurd (h'.symm.trans hc) (by simp [seedQuery])
  · rcases workQuery₂_fst d k' with h' | h' <;>
      exact absurd (hc.trans h') (by simp [seedQuery])
  · rfl
  · exact absurd hc (by simp [seedQuery])
  · rcases workQuery₂_fst d k' with h' | h' <;>
      exact absurd (hc.trans h') (by simp [seedQuery])
  · exact absurd hc (by simp [seedQuery])
  · exact congrArg SeedKind.block (toListLE_inj_of_lt hk hk'
      (List.append_cancel_left (Prod.mk.inj h).2))

/-! ## The retry theorem for any input of a search -/

section Shape

variable {h₁ h₂ : ℕ} {Ω Aux β : Type}

/-- **Fiat–Shamir with retries, two trees, an early opening and proofs of work over BLAKE2s keeps
zero knowledge, for any transcript layout and any input of a search.** The input `winp` of a search
and the indices `kval` are parameters: `blake2sWorkQuery` and `Blake2sKVal` are one instance. The
seed of a search is `blockSeed` of the block of an earlier round. The error is
`blake2sOpenWorkBound`.

Conditional on `hS : OpenShape`, which has the laws of `winp`; on `hgood`; on `hint`; and on
the budgets. -/
theorem blake2s_layout_fiatShamir_open_shape_run_forget_error_bound (lay : Layout₃ h₁ h₂)
    (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
    (P : FSProver₃ (blake2sLayoutFormat₃ lay paths₁ paths₂) Ω)
    (rootOf : Context × List UInt8 → Digest) (S : OpenRules Ω Block) {Kx : Type}
    {winp : List UInt8 → Kx → Context × List UInt8} {kval : Kx → Prop}
    {seed₁ : Ω → List Block → Option (ℕ × Kx)}
    {seed₂ : Ω → List Block → List Block → Option (ℕ × Kx)}
    {seed₃ : Ω → List Block → List Block → List Block → Option (ℕ × Kx)}
    (hS : OpenShape P S rootOf blockSeed winp kval seed₁ seed₂ seed₃)
    (c : ℕ) (μ : PMF Ω) {R : Type} [Fintype R] [Nonempty R]
    (sim : R → Option (Blake2sView₃ h₁ h₂)) (good : Blake2sView₃ h₁ h₂ → Bool)
    (hgood : ∀ ω b₁ b₂ b₃,
      good (P.view ω b₁ b₂ b₃) = true → S.go₁ ω b₁ = true ∧ S.go₂ ω b₁ b₂ = true)
    {εint : ℝ≥0∞}
    (hint : EventClose ((openView P S μ).map (forgetView good)) ((uniform R).map sim) εint)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sProof₃ → Aux → Blake2sComp β}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃) :
    EventClose
      (fsOpenRealGame P S c μ good pre post)
      (fsOpenRunGame (blake2sLayoutFormat₃ lay paths₁ paths₂) c sim pre post)
      (blake2sOpenWorkBound h₁ h₂ S.N₁ S.N₂ S.N₃ c q₁ q₃ εint) := by
  have hT₁ := merkleLevels_queryBound h₁
  have hT₂ := merkleLevels_queryBound h₂
  have hcl (q : Blake2sOracle → ℕ) := openClean_of_shape P S hS (q := q) blockSeed_prob_le
  have hpass (q : Blake2sOracle → ℕ) := openPassFail_of_root P S
    (fun row => saltedLeafBytes_injective row) (by decide) hT₁ (by simp) (by simp) hT₂
    (by simp) (by simp) rootOf (q := q) (ρ := rootGuess h₁ (q .merkleNode))
    (fun L hL r₀ => merkleLevels_root_guess_le h₁ q L hL r₀) (hcl q)
  have key := fiatShamir_open_forget_error_bound P S c μ _ good hgood hint
    (fun row => saltedLeafBytes_injective row) (by decide) hT₁ (by simp) (by simp) hT₂ (by simp)
    (by simp) (hpass _) (hpass q₁)
    (openJunkGuess_of_root P S good (fun row => saltedLeafBytes_injective row) hT₁ hT₂ rootOf
      (merkleLevels_stageGuess h₁ _ _) (merkleLevels_stageGuess h₂ _ _)
      (fun L hL r₀ => merkleLevels_root_guess_le h₁ _ L hL r₀) (hcl _))
    hpre hpost
  rw [fsOpenSimGame_map_uniform] at key
  refine key.mono (le_of_eq ?_)
  simp only [blake2sOpenWorkBound, blake2sSeedBound, blake2sOpenFoot, card_digest, add_zero,
    Function.update_self, reduceCtorEq, ↓reduceIte]

end Shape

/-! ## The prover with searches, for any rounds at which it sends -/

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

/-! ## The prover with searches in the format of any rules -/

section Weave

variable {h₁ h₂ : ℕ} {Ω Aux β : Type} (st₁ st₂ st₃ : List (WStep Block)) (R R₀ : Rules₃)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
  (rows₁ : Ω → Fin (2 ^ h₁) → List F128) (rows₂ : Ω → List Block → Fin (2 ^ h₂) → List F128)
  (msg₁ : Ω → List Block → List UInt8) (msg₂ : Ω → List Block → List Block → List UInt8)
  (msg₃ : Ω → List Block → List Block → List Block → List UInt8)
  (opened₁ : Ω → List Block → List Block → Finset (Fin (2 ^ h₁ + 2 ^ h₂)))
  (opened : Ω → List Block → List Block → List Block → Finset (Fin (2 ^ h₁ + 2 ^ h₂)))

/-- A passing view of the prover with searches belongs to an attempt that went on after its
first two stages: these ended in order, and the attempt without searches went on. Conditional
on `hg` and `hgood₀`. -/
theorem workGood_go {good₀ g : Blake2sView₃ h₁ h₂ → Bool}
    (hg : ∀ v b₁ b₂ b₃, g (weaveOf st₁ st₂ st₃ v b₁ b₂ b₃) = good₀ v) (S : OpenRules Ω Block)
    (K₁ K₂ K₃ : ℕ)
    (hgood₀ : ∀ ω c₁ c₂ c₃,
      good₀ ((rulesProver₃ R₀ h₁ h₂ paths₁ paths₂ rows₁ rows₂ msg₁ msg₂ msg₃ opened₁
        opened).view ω c₁ c₂ c₃) = true → S.go₁ ω c₁ = true ∧ S.go₂ ω c₁ c₂ = true)
    (ω : Ω) (b₁ b₂ b₃ : List Block)
    (hgd : workGood st₁ st₂ st₃ S.N₁ S.N₂ S.N₃ K₁ K₂ K₃ g
      ((weaveProver₃ st₁ st₂ st₃ R paths₁ paths₂ rows₁ rows₂ msg₁ msg₂ msg₃ opened₁
        opened).view ω b₁ b₂ b₃) = true) :
    (weaveRules st₁ st₂ st₃ S K₁ K₂ K₃).go₁ ω b₁ = true ∧
      (weaveRules st₁ st₂ st₃ S K₁ K₂ K₃).go₂ ω b₁ b₂ = true := by
  rw [← workGoodAt_gateAt] at hgd
  have key := workGoodAt_go (gateAt st₁) (gateAt st₂) (gateAt st₃) st₁ st₂ st₃ R R₀ paths₁
    paths₂ rows₁ rows₂ msg₁ msg₂ msg₃ opened₁ opened (good₀ := good₀) (g := g) hg S K₁ K₂ K₃
    hgood₀ ω b₁ b₂ b₃ hgd
  rwa [weaveRulesAt_gateAt] at key

/-- **Fiat–Shamir with retries, an early opening, derived salts and proofs of work, in the
format of any rules, from the interactive statement of the prover without searches and the
shape.** For rules `R`, schedules `st₁`, `st₂`, `st₃` and stop rules `S` of the prover without
searches: the game `fsOpenSeededGame` of `weaveProver₃` with the stop rules `weaveRules` is
within
`blake2sSaltSeedBound h₁ h₂ c q₁ q₃ +
  blake2sOpenWorkBound h₁ h₂ (S.N₁ + K₁) (S.N₂ + K₂) (S.N₃ + K₃) c q₁ q₃ εint`
of the simulated game `fsOpenRunGame` on `weaveSim`.

Conditional on `hS`, the shape of `weaveProver₃` in the format of `R`, for any input `winp` of
a search on the seed `blockSeed`; on `hg`, `hgood₀` and `hint`, for the prover without
searches in the format of any rules `R₀`; and on the budgets. -/
theorem blake2s_shape_weave_seeded_open_run_forget_error_bound (S : OpenRules Ω Block)
    (K₁ K₂ K₃ : ℕ) {rootOf : Context × List UInt8 → Digest} {Kx : Type}
    {winp : List UInt8 → Kx → Context × List UInt8} {kval : Kx → Prop}
    {seed₁ : Ω → List Block → Option (ℕ × Kx)}
    {seed₂ : Ω → List Block → List Block → Option (ℕ × Kx)}
    {seed₃ : Ω → List Block → List Block → List Block → Option (ℕ × Kx)}
    (hS : OpenShape
      (weaveProver₃ st₁ st₂ st₃ R paths₁ paths₂ rows₁ rows₂ msg₁ msg₂ msg₃ opened₁ opened)
      (weaveRules st₁ st₂ st₃ S K₁ K₂ K₃) rootOf blockSeed winp kval seed₁ seed₂ seed₃)
    (c : ℕ) (μ : PMF Ω) {R' : Type} [Fintype R'] [Nonempty R']
    (sim : R' → Option (Blake2sView₃ h₁ h₂)) (good₀ g : Blake2sView₃ h₁ h₂ → Bool)
    (hg : ∀ v b₁ b₂ b₃, g (weaveOf st₁ st₂ st₃ v b₁ b₂ b₃) = good₀ v)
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
        (weaveProver₃ st₁ st₂ st₃ R paths₁ paths₂ rows₁ rows₂ msg₁ msg₂ msg₃ opened₁ opened)
        (weaveRules st₁ st₂ st₃ S K₁ K₂ K₃) c μ (workGood st₁ st₂ st₃ S.N₁ S.N₂ S.N₃ K₁ K₂ K₃ g) pre
        post)
      (fsOpenRunGame (blake2sLayoutFormat₃ (R.layout h₁ h₂) paths₁ paths₂) c
        (weaveSim st₁ st₂ st₃ S.N₁ S.N₂ S.N₃ (K₁ := K₁) (K₂ := K₂) (K₃ := K₃) sim) pre post)
      (blake2sSaltSeedBound h₁ h₂ c q₁ q₃ +
        blake2sOpenWorkBound h₁ h₂ (S.N₁ + K₁) (S.N₂ + K₂) (S.N₃ + K₃) c q₁ q₃ εint) := by
  rw [← weaveRulesAt_gateAt, ← weaveProverAt₃_gateAt] at hS
  have key := blake2s_shape_weaveAt_seeded_open_run_forget_error_bound (gateAt st₁) (gateAt st₂)
    (gateAt st₃) st₁ st₂ st₃ R R₀ paths₁ paths₂ rows₁ rows₂ msg₁ msg₂ msg₃ opened₁ opened
    (gateAt_laws st₁) (gateAt_laws st₂) (gateAt_laws st₃) S K₁ K₂ K₃ hS c μ sim good₀ g hg
    hgood₀ hint hpre hpost
  rwa [weaveProverAt₃_gateAt, weaveRulesAt_gateAt, workGoodAt_gateAt, weaveSimAt_gateAt] at key

end Weave

namespace Recovery

open Schedule LayoutS Disclosures Interactive CompactS Checks

section Endpoint

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd : Type} {p : Profile} {G : Geometry} {S : Placement G}
  {header : Stmt → HC → Hd} {k : ℕ}
  (E : Decoder p Fp Fq2 Stmt HC Hd header G (Fin k → Block)) (Why : Type)
  {P : Compiled p Fp Fq2 Stmt Hd (Fin G.pins → F128)}
  (D : LayoutS.DataLayout S (DataIdx p P.witnessWords)) (piv : Fin G.pins → S.PadIdx)
  {h₁ h₂ : ℕ}
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
  (ser serO : RoundMsg (Fin G.pins → F128) (Chunk (sorts Fp Fq2)) F128 → List UInt8)
  {Kc : ColumnCode F128 G Hd (Fin G.groups → Fin k → Block) (2 ^ h₁) (2 ^ h₂)}
  (ws₁ ws₂ ws₃ : List ℕ) {Aux β : Type} {Src : Source p Fp Fq2 Stmt Hd (Fin G.pins → F128)}

/-- **Zero knowledge of the designed prover with retries, in the random-oracle model, with proofs of
work, in the format of any rules, given the shape.** For every pair of `Sat`, rules `R` and
schedules `st₁`, `st₂`, `st₃`, the game `fsOpenSeededGame` of the hashed prover `workProver₃` in the
format of `R` is within `blake2sSaltSeedBound h₁ h₂ c q₁ q₃ + blake2sOpenWorkBound h₁ h₂ (ws₁.sum +
K₁) (ws₂.sum + K₂) (ws₃.sum + K₃) c q₁ q₃ 0` of the simulated game `fsOpenRunGame` on
`workSimView₃`. The queries are those of `R`, and a search asks any input `winp` on the seed
`blockSeed` (`workQuery₂` for the two work hashes of the Rust).

Conditional on `hS : OpenShape`, the shape of `workProver₃` in the format of `R` with the stop rules
`weaveRules`: main rounds hold the first root and have distinct inputs, and a round of a search asks
`winp` on the seed of an earlier block. `WorkChainLayout.openShape_weave` (`WorkChainsShape.lean`)
proves `hS` for a layout with several chains. Conditional also on the hypotheses about the model:
`TF`, `hK`, `hpos`, `hsq`, `hall`, `hq`, `hk`, `hws₁`, `hws₂`, `hws₃`, and the budgets.

Scope. The prover is the designed one with the placement S, not the Rust at the pinned
revision. The view is success-only: the statement is hiding given the public check, in the
random-oracle model, and says nothing about the probability that an attempt passes. This is
not a statement about the five chains of the Rust until `hS` is proved for a layout with
them. -/
theorem recovery_model_rom_shape_work_run_successOnly_finite_security (R : Rules₃)
    (st₁ st₂ st₃ : List (WStep Block)) (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin G.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀ (replay (Why := Why) P header) E.laws Sat)
    (hK : Kc.Reads E.frame) (hpos : Kc.EarlyPos) (hsq : SqueezePos E Kc ws₁ ws₂)
    (hall : ∀ x hd, ∃ f : Fin E.nh → Fin k → Block, header x (E.decH f) = hd)
    (hq : 0 < G.queries₁) (hk : ∀ w ∈ ws₁ ++ ws₂ ++ ws₃, w ≤ k)
    (hws₁ : ws₁.length = E.nh + E.np + (G.lanes₀ + 1)) (hws₂ : ws₂.length = 2)
    (hws₃ : ws₃.length = G.lanes₁ + 2) (d₂ d₃ : List Block → Bool) (K₁ K₂ K₃ : ℕ) {x : Stmt}
    {w : Wit} {rootOf : Context × List UInt8 → Digest} {Kx : Type}
    {winp : List UInt8 → Kx → Context × List UInt8} {kval : Kx → Prop}
    {seed₁ : ((ProverTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128)) ×
      (Fin (ws₁ ++ ws₂ ++ ws₃).length → Fin k → Block)) ×
        (Fin ws₂.sum → Block) × (Fin ws₃.sum → Block) → List Block → Option (ℕ × Kx)}
    {seed₂ : ((ProverTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128)) ×
      (Fin (ws₁ ++ ws₂ ++ ws₃).length → Fin k → Block)) ×
        (Fin ws₂.sum → Block) × (Fin ws₃.sum → Block) → List Block → List Block →
          Option (ℕ × Kx)}
    {seed₃ : ((ProverTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128)) ×
      (Fin (ws₁ ++ ws₂ ++ ws₃).length → Fin k → Block)) ×
        (Fin ws₂.sum → Block) × (Fin ws₃.sum → Block) → List Block → List Block →
          List Block → Option (ℕ × Kx)}
    (hS : OpenShape
      (workProver₃ E Why D piv Src Cm M₀ Sat R paths₁ paths₂ ser serO Kc ws₁ ws₂ ws₃ st₁ st₂
        st₃ x w)
      (weaveRules st₁ st₂ st₃ (sqRules₃ E Why D piv Src Cm M₀ Sat ws₁ ws₂ ws₃ x w d₂ d₃) K₁ K₂
        K₃) rootOf blockSeed winp kval seed₁ seed₂ seed₃)
    (hw : Sat x w) (c : ℕ) {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sProof₃ → Aux → Blake2sComp β}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃) :
    EventClose
      (fsOpenSeededGame (κ := Blake2sOracle.rowSalts) (Sd := Digest × Digest)
        (twoSeedInput (saltBlocks h₁)) (saltBlocks h₁ + saltBlocks h₂) (blake2sSaltExpand h₁ h₂)
        (workProver₃ E Why D piv Src Cm M₀ Sat R paths₁ paths₂ ser serO Kc ws₁ ws₂ ws₃ st₁ st₂
          st₃ x w)
        (weaveRules st₁ st₂ st₃ (sqRules₃ E Why D piv Src Cm M₀ Sat ws₁ ws₂ ws₃ x w d₂ d₃) K₁
          K₂ K₃) c
        (loopState
          (prodLaw (prodLaw (tapes E.laws (schedule p)).prover (uniform (S.PadIdx → F128)))
            (uniform (Fin (ws₁ ++ ws₂ ++ ws₃).length → Fin k → Block))) ws₂.sum ws₃.sum)
        (workGood st₁ st₂ st₃ ws₁.sum ws₂.sum ws₃.sum K₁ K₂ K₃ (romGood₃ h₁ h₂)) pre post)
      (fsOpenRunGame (blake2sLayoutFormat₃ (R.layout h₁ h₂) paths₁ paths₂) c
        (workSimView₃ E Why D piv ser serO ws₁ ws₂ ws₃ st₁ st₂ st₃ (wideSlices E Why D hK) d₂
          d₃ K₁ K₂ K₃ x) pre post)
      (blake2sSaltSeedBound h₁ h₂ c q₁ q₃ +
        blake2sOpenWorkBound h₁ h₂ (ws₁.sum + K₁) (ws₂.sum + K₂) (ws₃.sum + K₃) c q₁ q₃ 0) := by
  unfold workProver₃ workProverChk₃ workLoopProver₃ at hS ⊢
  exact blake2s_shape_weave_seeded_open_run_forget_error_bound st₁ st₂ st₃ R R paths₁ paths₂ _ _
    _ _ _ _ _ (sqRules₃ E Why D piv Src Cm M₀ Sat ws₁ ws₂ ws₃ x w d₂ d₃) K₁ K₂ K₃ hS c _
    (sqSimView₃ E Why D piv ser serO ws₁ ws₂ ws₃ (wideSlices E Why D hK) d₂ d₃ x)
    (romGood₃ h₁ h₂) (romGood₃ h₁ h₂) (fun _ _ _ _ => rfl)
    (fullProver₃_go E Why D piv paths₁ paths₂ ser serO ws₁ ws₂ ws₃ R Cm M₀ Sat hq d₂ d₃ x w)
    (fullProver₃_forget_close E Why D piv paths₁ paths₂ ser serO ws₁ ws₂ ws₃ R Cm M₀ Sat TF hK
      hpos hsq hall hq hk hws₁ hws₂ hws₃ d₂ d₃ hw)
    hpre hpost

end Endpoint

end Recovery

end PQZcash.Hinoki.ZK
