module

public import Mathlib.Data.List.GetD
public import Mathlib.Logic.Equiv.Sum
public import PQZcash.Hinoki.ZK.SaltSeedOpen
public import PQZcash.Hinoki.ZK.Blake2sOpenLayout

@[expose] public section

/-!
# The salts of BLAKE2s from one seed for each tree

`SaltSeedOpen.lean` proves, for any stream oracle and any expansion of its blocks to salts,
that the game in which an attempt derives its salts from a fresh secret seed is close to the
game with independent uniform salts (`fsOpenSeededGame_error_bound`). This file gives the
stream and the expansion of the Rust and proves the hypotheses of that theorem for them.

## The Rust

A commitment draws one seed of 32 bytes from the system generator (`pcs/beep/mod.rs:432-434`,
`:453-476`). The first tree is committed at `pcs/mod.rs:267`, before any transcript exists, and
the second at `pcs/beep/mod.rs:910`. The salt of column `j` of a tree is the 32 bytes at position
`32 * j` of the stream `suite::salts` under the seed of the tree (`suite.rs:25-27`,
`pcs/commitment.rs:105-107`, `:544-550`). A block of the stream is 32 bytes (`suite.rs:47-87`),
so the salt of column `j` is block `j`. An opening publishes salts and never the seed
(`pcs/commitment.rs:538-554`, `pcs/beep/mod.rs:953-955`).

## The model

The stream is the oracle `Blake2sOracle.rowSalts`: its input is a key of 32 bytes and a
block index, and its answer is a block of 32 bytes. Block `j` of a stream is the salt of column
`j` (`streamSalt`). A tree with `2 ^ h` columns reads `saltBlocks h = 2 ^ h` blocks. An attempt has
the seed pair `Digest × Digest` and asks `twoSeedInput`: the blocks of the first seed, then
those of the second.

## Results

* `map_uniform_comp_injective`: reading a uniform function at distinct places gives a uniform
  function.
* `blake2sSaltExpand_uniform`: the salts `blake2sSaltExpand` of uniform blocks are uniform. This
  is the hypothesis `hexp` of `fsOpenSeededGame_error_bound`.
* `blake2s_seeded_open_error_bound`: for every transcript layout and every prover of its format,
  the game with the salts of the two seeds is within `blake2sSaltSeedBound` of `fsOpenRealGame`.

`blake2sSaltSeedBound h₁ h₂ c q₁ q₃` is
`2 * c * ((q₁ κ + (c - 1) * nb) * 2 / 2 ^ 256 + 1 / 2 ^ 256) + c * (q₁ κ + q₃ κ) * 2 / 2 ^ 256`,
with `κ` the stream oracle and `nb = saltBlocks h₁ + saltBlocks h₂`. The first term counts, for
each attempt and twice, a seed of the attempt that is the key of an entry of the cache before
it (`q₁ κ` entries of the observer and `nb` of each earlier attempt, each against two seeds),
or the two seeds of the attempt being equal. The second counts a stream query of the observer,
before or after the proof, under a seed of an attempt.

## What is not covered

* An attempt of the model asks the stream for both trees at its start. The Rust draws the
  second seed and asks its stream at the second commitment, and never for an attempt that
  stopped before it. A statement for that order of the stream queries is not in Lean.
* The stream is idealized as a random function of the key and the block index, which the
  observer may ask under any key. The Rust hashes the label `Hinoki/S1/row-salts` under the key
  to a root, and derives block `i` from the root by one more hash (`Blake2s.lean`).
* The masking seed of the witness binding, the pads and the masks are also derived from seeds in
  the Rust (`pcs/beep/mod.rs:478-490`). They are prover randomness of the model, not salts.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp PQZcash.Fields CompPoly
open MeasureTheory
open scoped ENNReal

/-! ## Reading a uniform function at distinct places -/

section Restrict

variable {I J X Y : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Fintype X]
  [Nonempty X] [Fintype Y] [Nonempty Y]

/-- The first part of a uniform pair is uniform. -/
theorem map_uniform_fst : (uniform (X × Y)).map Prod.fst = uniform X := by
  have hc : ∀ a : X, (uniform Y).map (fun _ => a) = PMF.pure a := fun a =>
    PMF.map_const (uniform Y) a
  rw [uniform_prod, PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def, hc, PMF.bind_pure]

/-- **Reading a uniform function at distinct places gives a uniform function.** For an
injective `g`, the map `u ↦ u ∘ g` sends the uniform law on `I → X` to the uniform law on
`J → X`. -/
theorem map_uniform_comp_injective (g : J → I) (hg : Function.Injective g) :
    (uniform (I → X)).map (fun u => u ∘ g) = uniform (J → X) := by
  classical
  let e₀ : J ⊕ ↥(Set.range g)ᶜ ≃ I :=
    (Equiv.sumCongr (Equiv.ofInjective g hg) (Equiv.refl _)).trans
      (Equiv.Set.sumCompl (Set.range g))
  let E : (I → X) ≃ (J → X) × (↥(Set.range g)ᶜ → X) :=
    (Equiv.arrowCongr e₀.symm (Equiv.refl X)).trans (Equiv.sumArrowEquivProdArrow _ _ X)
  have hE : (fun u : I → X => u ∘ g) = Prod.fst ∘ E := by
    funext u j
    simp [E, e₀, Equiv.sumArrowEquivProdArrow, Equiv.arrowCongr]
  rw [hE, ← PMF.map_comp, map_uniform_equiv, map_uniform_fst]

end Restrict

/-! ## The stream of a tree and its salts -/

/-- The number of blocks of 32 bytes that hold the salts of a tree with `2 ^ h` columns: one for
each column. -/
def saltBlocks (h : ℕ) : ℕ := 2 ^ h

/-- The salt of column `j` of a tree, from the blocks of the stream of its seed: the 32 bytes at
position `32 * j`, which are block `j` (`pcs/commitment.rs:544-550`). -/
def streamSalt (B : ℕ → Block) (j : ℕ) : Digest := B j

/-- **The salts of the two trees from the blocks of their streams.** `B` holds the
`saltBlocks h₁` blocks of the first seed and then the blocks of the second. A block that is
missing reads as zero bytes. -/
def blake2sSaltExpand (h₁ h₂ : ℕ) (B : List Block) : Fin (2 ^ h₁ + 2 ^ h₂) → Digest :=
  Fin.addCases (fun a : Fin (2 ^ h₁) => streamSalt (fun i => B.getD i (Vector.replicate 32 0)) a)
    fun a : Fin (2 ^ h₂) =>
      streamSalt (fun i => B.getD (saltBlocks h₁ + i) (Vector.replicate 32 0)) a

/-- The salts of a tape of blocks are the blocks. -/
theorem blake2sSaltExpand_ofFn (h₁ h₂ : ℕ) (t : Fin (saltBlocks h₁ + saltBlocks h₂) → Block) :
    blake2sSaltExpand h₁ h₂ (List.ofFn t) = t := by
  funext j
  refine Fin.addCases (fun a => ?_) (fun a => ?_) j
  · have ha : (a : ℕ) < saltBlocks h₁ + saltBlocks h₂ := Nat.lt_add_right _ a.isLt
    simp only [blake2sSaltExpand, Fin.addCases_left, streamSalt]
    rw [List.getD_eq_getElem _ _ (by simpa using ha), List.getElem_ofFn]
    rfl
  · have ha : saltBlocks h₁ + (a : ℕ) < saltBlocks h₁ + saltBlocks h₂ :=
      Nat.add_lt_add_left a.isLt _
    simp only [blake2sSaltExpand, Fin.addCases_right, streamSalt]
    rw [List.getD_eq_getElem _ _ (by simpa using ha), List.getElem_ofFn]
    rfl

/-- **The salts of uniform blocks are uniform.** This is the hypothesis `hexp` of
`fsOpenSeededGame_error_bound` for the stream of the salts: a block is one salt, and two columns
read different blocks. -/
theorem blake2sSaltExpand_uniform (h₁ h₂ : ℕ) :
    (uniform (Fin (saltBlocks h₁ + saltBlocks h₂) → Block)).map
        (fun t => blake2sSaltExpand h₁ h₂ (List.ofFn t)) =
      uniform (Fin (2 ^ h₁ + 2 ^ h₂) → Digest) := by
  change (uniform (Fin (2 ^ h₁ + 2 ^ h₂) → Digest)).map
    (fun t => blake2sSaltExpand h₁ h₂ (List.ofFn t)) = _
  rw [show (fun t : Fin (2 ^ h₁ + 2 ^ h₂) → Digest => blake2sSaltExpand h₁ h₂ (List.ofFn t)) = id
    from funext (blake2sSaltExpand_ofFn h₁ h₂), PMF.map_id]

/-! ## The bound -/

/-- The error of deriving the salts of the two trees from two seeds over BLAKE2s, in closed
form, for `c` attempts and an observer with the budgets `q₁` and `q₃`. `nb` is the number of
stream blocks of one attempt. The first two terms are, for each attempt, the chance that one of
its two seeds is the key of a stream entry that the cache holds, or that its two seeds are
equal. The last is the chance that a stream query of the observer has a seed of an attempt as
its key. -/
noncomputable def blake2sSaltSeedBound (h₁ h₂ c : ℕ) (q₁ q₃ : Blake2sOracle → ℕ) : ℝ≥0∞ :=
  let nb := saltBlocks h₁ + saltBlocks h₂
  let δ : ℝ≥0∞ := 2 * (2 ^ 256)⁻¹
  let hit : ℝ≥0∞ := ((q₁ .rowSalts + (c - 1) * nb : ℕ) : ℝ≥0∞) * δ + (2 ^ 256)⁻¹
  c * hit + (c * hit + 0 +
    c * (((q₁ .rowSalts + q₃ .rowSalts : ℕ) : ℝ≥0∞) * δ))

section Instance

variable {h₁ h₂ : ℕ} {Ω Aux β : Type}

/-- **Salts from one seed for each tree, over BLAKE2s, for every transcript layout.** For a
prover `P` of the format of a layout and stop rules `S`, the game `fsOpenSeededGame` in which
each attempt draws two seeds, asks the stream oracle `Blake2sOracle.rowSalts` for the
blocks of both and uses the salts `blake2sSaltExpand` of these blocks is within
`blake2sSaltSeedBound` of `fsOpenRealGame`, the game with independent uniform salts. The observer
may ask the stream oracle, `q₁ .rowSalts` times before the proof and
`q₃ .rowSalts` times after it. Every hypothesis of `fsOpenSeededGame_error_bound` is
proved here.

The seeds are not published, and the simulator of the retry theorem draws no seed. An attempt
asks for the blocks of both seeds at its start; the Rust asks for those of the second seed at
the second commitment (module docstring). -/
theorem blake2s_seeded_open_error_bound (lay : Layout₃ h₁ h₂)
    (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
    (P : FSProver₃ (blake2sLayoutFormat₃ lay paths₁ paths₂) Ω) (S : OpenRules Ω Block) (c : ℕ)
    (μ : PMF Ω) (good : Blake2sView₃ h₁ h₂ → Bool) {q₁ q₃ : Blake2sOracle → ℕ}
    {pre : Blake2sComp Aux} {post : Option Blake2sProof₃ → Aux → Blake2sComp β}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃) :
    EventClose
      (fsOpenSeededGame (κ := Blake2sOracle.rowSalts) (Sd := Digest × Digest)
        (twoSeedInput (saltBlocks h₁)) (saltBlocks h₁ + saltBlocks h₂) (blake2sSaltExpand h₁ h₂)
        P S c μ good pre post)
      (fsOpenRealGame P S c μ good pre post) (blake2sSaltSeedBound h₁ h₂ c q₁ q₃) := by
  have hinj : (uniform (Digest × Digest)).toOuterMeasure
      {s | ¬ Function.Injective (twoSeedInput (saltBlocks h₁) s)} ≤ ((2 : ℝ≥0∞) ^ 256)⁻¹ :=
    (twoSeedInput_not_injective_prob_le (saltBlocks h₁)).trans_eq (by rw [card_digest])
  have hδ : ∀ t : Digest × ℕ, (uniform (Digest × Digest)).toOuterMeasure
      {s | ∃ i, twoSeedInput (saltBlocks h₁) s i = t} ≤ 2 * ((2 : ℝ≥0∞) ^ 256)⁻¹ := fun t =>
    (twoSeedInput_hit_prob_le (saltBlocks h₁) t).trans_eq (by rw [card_digest])
  exact fsOpenSeededGame_error_bound (κ := Blake2sOracle.rowSalts) P S c μ good hinj hδ
    (blake2sSaltExpand_uniform h₁ h₂) (by decide) (by decide) (merkleLevels_queryBound h₁)
    (by simp) (merkleLevels_queryBound h₂) (by simp) hpre hpost

end Instance

end PQZcash.Hinoki.ZK
