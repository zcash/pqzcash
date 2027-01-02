module

public import PQZcash.Hinoki.ZK.Blake2sPlainOpen
public import PQZcash.Hinoki.ZK.FiatShamirPlainSeed
public import PQZcash.Hinoki.ZK.FiatShamirPlainRoot
public import PQZcash.Hinoki.ZK.SaltSeedBlake2s
public import PQZcash.Hinoki.ZK.OpenWorkChains

@[expose] public section

/-!
# Zero knowledge over BLAKE2s when the first tree has no salts

The instance of `fiatShamir_plain_root_error_bound` at the format `blake2sPlainLayoutFormat₃`:
the leaves of the first tree are `plainLeafBytes` (`HinokiL1`, a column of 16 field elements in
256 bytes, no salt), those of the second `saltedLeafBytes`, the trees `merkleLevels`, and a
prover of the shape `OpenShape` with searches on the seed `blockSeed`. The salts of the second
tree come from one secret seed through the stream oracle `rowSalts`
(`plainSaltExpand`, `fsPlainSeededGame`).

## Results

* `blake2s_plain_seeded_close`: the game with derived salts is within `blake2sPlainSeedBound`
  of `fsPlainRealGame`.
* `blake2s_plain_shape_close`: for a prover of the shape `OpenShape`, `fsPlainRealGame` with the
  leaves `plainLeafBytes` is within `blake2sPlainBound` of `fsPlainSimGame`.
* `blake2s_plain_seeded_shape_close`: both, from the game of the Rust to the simulated game.

What stays a hypothesis: the simulator of the interactive run (`hint`), the laws `δv`, `δp` of
the leaf input of one plain column and of two (`hv`, `hp`), and the guess of a closed plain column
given the view (`PlainColumnGuess`, `εg`). `RecoveryPlainRom.lean` discharges `hint` for the
Recovery prover, and `PlainColumnKeys.lean` the other three at a key opening.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp PQZcash.Fields CompPoly
open MeasureTheory
open scoped ENNReal

/-! ## The salts of the second tree -/

/-- The input of block `i` of the stream of the salts under the seed `s`: the seed and the
index. Hinoki draws one seed, for the salted tree of level 1 only. -/
def plainSeedInput (s : Digest) (i : ℕ) : Digest × ℕ := (s, i)

/-- **The salts of the second tree from the blocks of its stream**: the salt of column `j` is
block `j` (`streamSalt`). A missing block reads as zero bytes. -/
def plainSaltExpand (h₂ : ℕ) (B : List Block) : Fin (0 + 2 ^ h₂) → Digest :=
  fun j => streamSalt (fun i => B.getD i (Vector.replicate 32 0)) j

/-- The salts of a tape of blocks are the blocks, so `plainSaltExpand_uniform` reduces to a
reindexing. -/
theorem plainSaltExpand_ofFn (h₂ : ℕ) (t : Fin (saltBlocks h₂) → Block) :
    plainSaltExpand h₂ (List.ofFn t) = fun j => t (Fin.cast (Nat.zero_add _) j) := by
  funext j
  have hj : (j : ℕ) < saltBlocks h₂ := by
    have := j.isLt
    simp only [saltBlocks] at this ⊢
    omega
  simp only [plainSaltExpand, streamSalt]
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_ofFn]
  rfl

/-- **The salts of uniform blocks are uniform**: the hypothesis `hexp` of
`fsPlainSeededGame_error_bound` for the stream of the second tree. -/
theorem plainSaltExpand_uniform (h₂ : ℕ) :
    (uniform (Fin (saltBlocks h₂) → Block)).map (fun t => plainSaltExpand h₂ (List.ofFn t)) =
      uniform (Fin (0 + 2 ^ h₂) → Digest) := by
  simp only [plainSaltExpand_ofFn]
  exact map_uniform_equiv
    (Equiv.arrowCongr (finCongr (Nat.zero_add (2 ^ h₂))).symm (Equiv.refl Digest))

/-- The inputs of one seed are distinct, so no two blocks of one stream share an oracle entry
(the injectivity that `blake2s_plain_seeded_close` gives `fsPlainSeededGame_error_bound`). -/
theorem plainSeedInput_injective (s : Digest) : Function.Injective (plainSeedInput s) :=
  fun _ _ h => (Prod.mk.inj h).2

/-- A fixed input of the stream is an input of a uniform seed with probability at most
`2 ^ (-256)`: its seed is the seed. The hit bound of `fsPlainSeededGame_error_bound`. -/
theorem plainSeedInput_hit_prob_le (t : Digest × ℕ) :
    (uniform Digest).toOuterMeasure {s | ∃ i, plainSeedInput s i = t} ≤ (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  have hset : {s | ∃ i, plainSeedInput s i = t} = {t.1} := by
    ext s
    simp only [plainSeedInput, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨i, hi⟩ => by rw [← hi], fun hs => ⟨t.2, by rw [hs]⟩⟩
  rw [hset, uniform_apply_set, card_digest, Set.ncard_singleton, Nat.cast_one, one_div]

/-- The error of deriving the salts of the second tree from one seed over BLAKE2s, for `c`
attempts and an observer with the budgets `q₁` and `q₃`: for each attempt, the chance that its
seed is the key of a stream entry that the cache holds, and the chance that a stream query of
the observer has the seed of an attempt as its key. -/
noncomputable def blake2sPlainSeedBound (h₂ c : ℕ) (q₁ q₃ : Blake2sOracle → ℕ) : ℝ≥0∞ :=
  let hit : ℝ≥0∞ := ((q₁ .rowSalts + (c - 1) * saltBlocks h₂ : ℕ) : ℝ≥0∞) * (2 ^ 256)⁻¹ + 0
  c * hit + (c * hit + 0 + c * (((q₁ .rowSalts + q₃ .rowSalts : ℕ) : ℝ≥0∞) * (2 ^ 256)⁻¹))

section Instance

variable {h₁ h₂ : ℕ} {Ω Aux β : Type}

/-- **Derived salts over BLAKE2s when the first tree has no salts.** The game in which each
attempt derives the salts of the second tree from one secret seed through the stream oracle
`rowSalts` is within `blake2sPlainSeedBound` of `fsPlainRealGame`. It exists to go from the
salts of the Rust to the uniform salts of the generic theorem. -/
theorem blake2s_plain_seeded_close (lay : Layout₃ h₁ h₂)
    (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
    (P : FSProver₃ (blake2sPlainLayoutFormat₃ lay paths₁ paths₂) Ω) (S : OpenRules Ω Block)
    (c : ℕ) (μ : PMF Ω) (good : Blake2sView₃ h₁ h₂ → Bool) {q₁ q₃ : Blake2sOracle → ℕ}
    {pre : Blake2sComp Aux} {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp β}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃) :
    EventClose
      (fsPlainSeededGame (κ := Blake2sOracle.rowSalts) (Sd := Digest) plainLeafBytes
        plainSeedInput (saltBlocks h₂) (plainSaltExpand h₂) P S c μ good pre post)
      (fsPlainRealGame plainLeafBytes P S c μ good pre post)
      (blake2sPlainSeedBound h₂ c q₁ q₃) := by
  have hinj : (uniform Digest).toOuterMeasure
      {s | ¬ Function.Injective (plainSeedInput s)} ≤ 0 := by
    have : {s : Digest | ¬ Function.Injective (plainSeedInput s)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun s hs => hs (plainSeedInput_injective s)
    rw [this, measure_empty]
  exact fsPlainSeededGame_error_bound (κ := Blake2sOracle.rowSalts) plainLeafBytes P S c μ good
    hinj plainSeedInput_hit_prob_le (plainSaltExpand_uniform h₂) (by decide) (by decide)
    (merkleLevels_queryBound h₁) (by simp) (merkleLevels_queryBound h₂) (by simp) hpre hpost

/-- The footprint of one attempt over BLAKE2s when the first tree has no salts:
`plainFootprint` with the node queries of the two trees. -/
def blake2sPlainFoot (h₁ h₂ N₁ N₂ N₃ : ℕ) : Blake2sOracle → ℕ :=
  plainFootprint (Function.update (fun _ => 0) Blake2sOracle.merkleNode (2 ^ h₁ - 1))
    (Function.update (fun _ => 0) Blake2sOracle.merkleNode (2 ^ h₂ - 1)) .transcript
    .merkleLeaf (2 ^ h₁) (2 ^ h₂) N₁ N₂ N₃

/-- **The bound of zero knowledge over BLAKE2s when the first tree has no salts**: the bound of
`fiatShamir_plain_root_error_bound` with the two trees `merkleLevels`, the budgets
`qB = q₁ + (c - 1) f` and `qK = q₁ + f + q₃` for the footprint `f` of one attempt, the root
guess `rootGuess`, the node guess `nodeGuess`, and the chance `σ` that a view is out of order
for a cache (`openClean_of_shape` with `blockSeed_prob_le`). `|Digest| = 2 ^ 256`
(`card_digest`). `εint` is the error of the simulator, `δv` and `δp` the laws of plain leaf
inputs, `εg` the guess of a closed plain column. -/
noncomputable def blake2sPlainBound (h₁ h₂ N₁ N₂ N₃ c : ℕ) (q₁ q₃ : Blake2sOracle → ℕ)
    (εint δv δp εg : ℝ≥0∞) : ℝ≥0∞ :=
  let m₁ := 2 ^ h₁
  let m₂ := 2 ^ h₂
  let f := blake2sPlainFoot h₁ h₂ N₁ N₂ N₃
  let qB : Blake2sOracle → ℕ := fun j => q₁ j + (c - 1) * f j
  let qK : Blake2sOracle → ℕ := fun j => q₁ j + f j + q₃ j
  let ρ : (Blake2sOracle → ℕ) → ℝ≥0∞ := fun q => rootGuess h₁ (q .merkleNode)
  let N : ℕ := N₁ + N₂ + N₃
  let σ : (Blake2sOracle → ℕ) → ℝ≥0∞ := fun q =>
    (N : ℝ≥0∞) * (q .transcript * (2 ^ 256 : ℝ≥0∞)⁻¹ + (N : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹)
  let ν₁ : ℝ≥0∞ := (qK .merkleNode : ℝ≥0∞) * nodeGuess h₁ (qB .merkleNode)
  let ν₂ : ℝ≥0∞ := (qK .merkleNode : ℝ≥0∞) * nodeGuess h₂
    (qB .merkleNode + (2 ^ h₁ - 1))
  let card : ℝ≥0∞ := Fintype.card Digest
  c * εint +
    ((((c * m₂ * (q₁ .merkleLeaf + q₃ .merkleLeaf) + (c * m₂).choose 2 +
        c.choose 2 * (m₂ * m₂) + c * c * m₂ * m₁ : ℕ) : ℝ≥0∞) / card +
      c * ((m₁ * qB .merkleLeaf * δv + m₁.choose 2 * δp) + (qB .transcript * ρ qB +
        (((0 + m₂) * (qB .merkleLeaf + m₁) + (0 + m₂).choose 2 : ℕ) : ℝ≥0∞) / card +
        σ qB))) +
      (c * ((m₁ * qB .merkleLeaf * δv + m₁.choose 2 * δp) + (qB .transcript * ρ qB +
          (((0 + m₂) * (qB .merkleLeaf + m₁) + (0 + m₂).choose 2 : ℕ) : ℝ≥0∞) / card +
          σ qB)) +
        c * ((m₁ * q₁ .merkleLeaf * δv + m₁.choose 2 * δp) + (q₁ .transcript * ρ q₁ +
          (((0 + m₂) * (q₁ .merkleLeaf + m₁) + (0 + m₂).choose 2 : ℕ) : ℝ≥0∞) / card +
          σ q₁)) +
        c * (εg + (m₁ * qK .merkleLeaf * δv + (ν₁ + qK .transcript * ρ qB +
          (ν₂ + (((0 + m₂) * qK .merkleLeaf + (0 + m₂).choose 2 : ℕ) : ℝ≥0∞) / card) +
          σ qK)))))

/-- **Fiat–Shamir with retries over BLAKE2s keeps zero knowledge when the first tree has no
salts, for a prover of the shape `OpenShape`.** The real game with the plain leaves
`plainLeafBytes` and uniform salts of the second tree is within `blake2sPlainBound` of
`fsPlainSimGame`. It is `fiatShamir_plain_root_error_bound` with every hypothesis on the format
discharged: the trees, their query bounds, the root and node guesses, and the order of a view
from the shape.

Conditional on `hS` (the shape), `hgood`, `hint` (the simulator of the interactive run), `hv`
and `hp` (the laws of the plain leaf inputs), and `hrow` (`PlainColumnGuess`). -/
theorem blake2s_plain_shape_close (lay : Layout₃ h₁ h₂)
    (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
    (P : FSProver₃ (blake2sPlainLayoutFormat₃ lay paths₁ paths₂) Ω)
    (rootOf : Context × List UInt8 → Digest) (S : OpenRules Ω Block) {Kx : Type}
    {winp : List UInt8 → Kx → Context × List UInt8} {kval : Kx → Prop}
    {seed₁ : Ω → List Block → Option (ℕ × Kx)}
    {seed₂ : Ω → List Block → List Block → Option (ℕ × Kx)}
    {seed₃ : Ω → List Block → List Block → List Block → Option (ℕ × Kx)}
    (hS : OpenShape P S rootOf blockSeed winp kval seed₁ seed₂ seed₃)
    (c : ℕ) (μ : PMF Ω) (sim : PMF (Option (Blake2sView₃ h₁ h₂)))
    (good : Blake2sView₃ h₁ h₂ → Bool)
    (hgood : ∀ ω b₁ b₂ b₃,
      good (P.view ω b₁ b₂ b₃) = true → S.go₁ ω b₁ = true ∧ S.go₂ ω b₁ b₂ = true)
    {εint : ℝ≥0∞} (hint : EventClose ((openView P S μ).map (forgetView good)) sim εint)
    {δv δp : ℝ≥0∞}
    (hv : ∀ j y, μ.toOuterMeasure {ω | plainLeafBytes (P.rows₁ ω j) = y} ≤ δv)
    (hp : ∀ i j, i ≠ j →
      μ.toOuterMeasure {ω | plainLeafBytes (P.rows₁ ω i) = plainLeafBytes (P.rows₁ ω j)} ≤ δp)
    {q₁ q₃ : Blake2sOracle → ℕ} {εg : ℝ≥0∞}
    (hrow : PlainColumnGuess plainLeafBytes P S good μ
      (fun j => q₁ j + blake2sPlainFoot h₁ h₂ S.N₁ S.N₂ S.N₃ j + q₃ j) εg)
    {pre : Blake2sComp Aux} {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp β}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃) :
    EventClose (fsPlainRealGame plainLeafBytes P S c μ good pre post)
      (fsPlainSimGame (blake2sPlainLayoutFormat₃ lay paths₁ paths₂) plainLeafBytes c sim pre
        post)
      (blake2sPlainBound h₁ h₂ S.N₁ S.N₂ S.N₃ c q₁ q₃ εint δv δp εg) := by
  have hT₁ := merkleLevels_queryBound h₁
  have hT₂ := merkleLevels_queryBound h₂
  have key := fiatShamir_plain_root_error_bound plainLeafBytes P S c μ sim good hgood hint
    (fun row => saltedLeafBytes_injective row) (by decide) hT₁ (by simp) (by simp) hT₂ (by simp)
    (by simp) hv hp rootOf (fun q => rootGuess h₁ (q .merkleNode))
    (fun q => ((S.N₁ + S.N₂ + S.N₃ : ℕ) : ℝ≥0∞) * (q .transcript * (2 ^ 256 : ℝ≥0∞)⁻¹ +
      ((S.N₁ + S.N₂ + S.N₃ : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹))
    (fun q L hL r₀ => merkleLevels_root_guess_le h₁ q L hL r₀)
    (fun q => openClean_of_shape P S hS (q := q) blockSeed_prob_le)
    (q₁ := q₁) (q₃ := q₃) (fun _ => le_rfl) (fun _ => le_rfl)
    (merkleLevels_stageGuess h₁ _ _) (merkleLevels_stageGuess h₂ _ _) hrow hpre hpost
  refine key.mono (le_of_eq ?_)
  simp only [blake2sPlainBound, blake2sPlainFoot, plainFootprint, fsFootprint₃,
    Function.update_self, reduceCtorEq, ↓reduceIte, Function.update_of_ne, ne_eq,
    not_false_eq_true, add_zero, zero_add]

/-- **From the game of the Rust to the simulated game, over BLAKE2s, when the first tree has no
salts.** The game with the salts of the second tree derived from one seed is within
`blake2sPlainSeedBound h₂ c q₁ q₃ + blake2sPlainBound …` of `fsPlainSimGame`:
`blake2s_plain_seeded_close` and then `blake2s_plain_shape_close`, on their hypotheses. -/
theorem blake2s_plain_seeded_shape_close (lay : Layout₃ h₁ h₂)
    (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
    (P : FSProver₃ (blake2sPlainLayoutFormat₃ lay paths₁ paths₂) Ω)
    (rootOf : Context × List UInt8 → Digest) (S : OpenRules Ω Block) {Kx : Type}
    {winp : List UInt8 → Kx → Context × List UInt8} {kval : Kx → Prop}
    {seed₁ : Ω → List Block → Option (ℕ × Kx)}
    {seed₂ : Ω → List Block → List Block → Option (ℕ × Kx)}
    {seed₃ : Ω → List Block → List Block → List Block → Option (ℕ × Kx)}
    (hS : OpenShape P S rootOf blockSeed winp kval seed₁ seed₂ seed₃)
    (c : ℕ) (μ : PMF Ω) (sim : PMF (Option (Blake2sView₃ h₁ h₂)))
    (good : Blake2sView₃ h₁ h₂ → Bool)
    (hgood : ∀ ω b₁ b₂ b₃,
      good (P.view ω b₁ b₂ b₃) = true → S.go₁ ω b₁ = true ∧ S.go₂ ω b₁ b₂ = true)
    {εint : ℝ≥0∞} (hint : EventClose ((openView P S μ).map (forgetView good)) sim εint)
    {δv δp : ℝ≥0∞}
    (hv : ∀ j y, μ.toOuterMeasure {ω | plainLeafBytes (P.rows₁ ω j) = y} ≤ δv)
    (hp : ∀ i j, i ≠ j →
      μ.toOuterMeasure {ω | plainLeafBytes (P.rows₁ ω i) = plainLeafBytes (P.rows₁ ω j)} ≤ δp)
    {q₁ q₃ : Blake2sOracle → ℕ} {εg : ℝ≥0∞}
    (hrow : PlainColumnGuess plainLeafBytes P S good μ
      (fun j => q₁ j + blake2sPlainFoot h₁ h₂ S.N₁ S.N₂ S.N₃ j + q₃ j) εg)
    {pre : Blake2sComp Aux} {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp β}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃) :
    EventClose
      (fsPlainSeededGame (κ := Blake2sOracle.rowSalts) (Sd := Digest) plainLeafBytes
        plainSeedInput (saltBlocks h₂) (plainSaltExpand h₂) P S c μ good pre post)
      (fsPlainSimGame (blake2sPlainLayoutFormat₃ lay paths₁ paths₂) plainLeafBytes c sim pre
        post)
      (blake2sPlainSeedBound h₂ c q₁ q₃ +
        blake2sPlainBound h₁ h₂ S.N₁ S.N₂ S.N₃ c q₁ q₃ εint δv δp εg) :=
  (blake2s_plain_seeded_close lay paths₁ paths₂ P S c μ good hpre hpost).trans
    (blake2s_plain_shape_close lay paths₁ paths₂ P rootOf S hS c μ sim good hgood hint hv hp
      hrow hpre hpost)

end Instance

end PQZcash.Hinoki.ZK
