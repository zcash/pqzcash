module

public import PQZcash.Hinoki.ZK.CompactS
public import PQZcash.Hinoki.ZK.GoodProbH2Novel
public import PQZcash.Hinoki.ZK.LeafRank
public import PQZcash.Hinoki.ZK.PadFibre

@[expose] public section

/-!
# A closed column of level 0 in the novel basis: rank and guessing probability

`LeafRank.lean` bounds the rank of a column of level 0 modulo the view, given a message of
level 1 with prescribed zeros. Here the coins are those of the novel basis
(`NovelCoins.novelCoins`), the message is an interpolant, and the bound becomes the lemma on
level 0 (Lemma A) of the proposal to drop the leaf salts (`notes/ideas.md`, § Drop the Merkle
leaf salts; `notes/drop-salts-lean.md`), with its consequence for a guess of the column.

## Setting

`S` is a placement whose cube blocks are the first blocks of the final index (`hS`), with `C`
of them; every member of the family of `LayoutSFamily.lean` is one. A lane of level 0 then has
`2 ^ lanes₁ * C` coefficients on the cube. The column at the field element `x` is `columnAt β x`: it
has the value functional `evalPt (shiftPoint β 0 lanes₁ finalWords x)`, as the opened columns
have at their positions (`columnAt_pos₀`). `coinHits raw k₀ x` counts the binding points `z` with
`z ^ 2 ^ lanes₀ = x` and the DEEP points `ζ` of the first round with
`ζ ^ 2 ^ (lanes₀ - 1) = x`.

## Results

* `leaf_rank_novel_capstone`: **the rank.** If
  `queries₀ + pins + deep₀ 0 + 1 ≤ 2 ^ lanes₁ * C` and `x` is not an opened position of level
  0, the column at `x` has rank at least `2 ^ (lanes₀ - 1) - coinHits raw k₀ x` on the pads
  modulo the view. All coins, no public check.
* `leaf_fibre_prob_le`, `leaf_guess_prob_le`: for fixed data and uniform pads, the column at `x`
  equals a fixed column, or a guess computed from the view, with probability at most `|B|` to the
  power minus that rank.
* `leaf_staged_guess_prob_le`: the same for the view of the compact game: the pins, then the
  rows `CompactS.LmapC` for coins and weights that the pins choose. The bound is relative to
  an event of the view on which `x` is closed and at most `j` coins fall on `x`.
* `leaf_value_prob_le`, `leaf_pair_prob_le`: with nothing conditioned on, the column at `x`
  has a fixed value, and the columns at two positions are equal, with probability at most
  `|B| ^ -(2 ^ lanes₀)`.
* `coin_hit_prob_le`: a uniform field coin falls on a given position with probability at most
  `1 / |B|`.

## What is not shown

These are statements of linear algebra about the designed prover of a placement of `LayoutS.lean`, S
or S′ (not the seeded witness masking of the production keys, for which `hℓ'` fails). The coins
`novelCoins β raw`, the data `w₀` and the view `stagedView` are parameters here; `LeafView.lean`
ties them to the prover in rounds of the endpoints, for fixed challenges. The one stage of
`stagedView` (coins that do not depend on the pads, weights chosen by the pins) is the order of
`CompactS.layout` and of the programmed random-oracle game, in which the coins are tapes drawn
independently of the prover's state. Coins computed by Fiat–Shamir from the transcript, as in the
Rust, would need a view in many stages. No statement here is about a game or a hash. Columns of
level 1 are not covered. The independence hypothesis on `β` is that of `Novel.lean`. That
`columnAt β x` is the column the committed tree holds at a position is the reading of the opened
columns in `Disclosures.lean` and `NovelCoins.lean`; the trees of the hash layer hold abstract
columns (for the prover in rounds, `LeafView.column₀_eq_map_columnAt`).
-/

namespace PQZcash.Hinoki.ZK.LeafRank

open PQZcash.Oracle LinearMap Module Submodule Fold Peel Level Disclosures LayoutS Novel
  NovelRows NovelCoins GoodProb Fibre
open scoped ENNReal

variable {B : Type*} [Field B] {G : Geometry}

/-! ## The column at a field element -/

/-- The column of level 0 at the position with field element `x`, for the basis `β`. -/
noncomputable abbrev columnAt (β : ℕ → B) (x : B) : Words B G →ₗ[B] (Tab G.lanes₀ B) :=
  leafColumn (evalPt (shiftPoint β 0 G.lanes₁ G.finalWords x))

/-- The opened columns of the disclosure map are the columns at the opened positions. -/
theorem columnAt_pos₀ (β : ℕ → B) (raw : Raw B G) (a : Fin G.queries₀) (w : Words B G)
    (lam : Fin G.lanes₀ → Fin 2) :
    columnAt β (raw.pos₀ a) w lam = openColumn (evalPt ((novelCoins β raw).column₀ a)) lam w := rfl

open Classical in
/-- The number of field coins that fall on the position `x`: the binding points `z` with
`z ^ 2 ^ lanes₀ = x` and the DEEP points `ζ` of the round `k₀` with `ζ ^ 2 ^ (lanes₀ - 1) = x`.
It is used with `k₀` the first round. -/
noncomputable def coinHits (raw : Raw B G) (k₀ : Fin G.lanes₀) (x : B) : ℕ :=
  (Finset.univ.filter fun i => raw.pinPoint i ^ 2 ^ G.lanes₀ = x).card +
    (Finset.univ.filter fun m => raw.deepPoint₀ k₀ m ^ 2 ^ (G.lanes₀ - 1) = x).card

/-! ## With nothing conditioned on -/

/-- With nothing conditioned on, the column at `x` takes every value on the pads, when the cube
has a coefficient. The first polynomial of the basis is `1`, so no hypothesis on `β` is
needed. -/
theorem columnAt_comp_P_surjective (β : ℕ → B) (S : Placement G)
    (hS : ∀ s, S.cubeBlocks ≤ (S.blk (.inr s) : ℕ))
    (hroom : 1 ≤ 2 ^ G.lanes₁ * S.cubeBlocks) (x : B) :
    Function.Surjective ((columnAt β x : Words B G →ₗ[B] _) ∘ₗ P S) := by
  classical
  refine leafColumn_comp_P_surjective S _ (cubeTable S (Pi.single ⟨0, hroom⟩ 1))
    (cubeTable_mem S hS _) ?_
  rw [evalPt_shiftPoint_cubeTable, Finset.sum_eq_single ⟨0, hroom⟩]
  · rw [Pi.single_eq_same, one_mul]
    change (Xpoly β 0).eval x = 1
    rw [Xpoly_zero, Polynomial.eval_one]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-! ## The rank of a closed column -/

section Rank

variable [CharP B 2] [Module (ZMod 2) B] {n : ℕ}

/-- The interpolant of the rank bound: a message of level 1 on the cube blocks that is `1` at
`x` and `0` at every opened position of level 0, at every binding point and at every DEEP
point of the first round, except those that fall on `x`. It exists when these points and `x`
are at most the number of cube coefficients of a lane. -/
theorem exists_cube_interpolant (β : ℕ → B)
    (hβ : LinearIndependent (ZMod 2) (fun i : Fin n => β i)) (S : Placement G)
    (hS : ∀ s, S.cubeBlocks ≤ (S.blk (.inr s) : ℕ)) (raw : Raw B G)
    (k₀ : Fin G.lanes₀) (hk₀ : (k₀ : ℕ) = 0)
    (hroom : G.queries₀ + G.pins + G.deep₀ k₀ + 1 ≤ 2 ^ G.lanes₁ * S.cubeBlocks)
    (hn : 2 ^ G.lanes₁ * S.cubeBlocks ≤ 2 ^ n) (x : B) (hx : ∀ a, raw.pos₀ a ≠ x) :
    ∃ b : Mid B G, b ∈ cubeMid S ∧
      evalPt (shiftPoint β 0 G.lanes₁ G.finalWords x) b = 1 ∧
      (∀ a, evalPt ((novelCoins β raw).column₀ a) b = 0) ∧
      (∀ i, raw.pinPoint i ^ 2 ^ G.lanes₀ ≠ x → evalPt ((novelCoins β raw).pinMid i) b = 0) ∧
      ∀ m, raw.deepPoint₀ k₀ m ^ 2 ^ (G.lanes₀ - 1) ≠ x →
        evalPt ((novelCoins β raw).mid₀ k₀ m) b = 0 := by
  classical
  set Pts : Finset B := insert x (Finset.univ.image raw.pos₀ ∪
    Finset.univ.image (fun i => raw.pinPoint i ^ 2 ^ G.lanes₀) ∪
    Finset.univ.image (fun m => raw.deepPoint₀ k₀ m ^ 2 ^ (G.lanes₀ - 1))) with hPts
  have hcard : Pts.card ≤ 2 ^ G.lanes₁ * S.cubeBlocks := by
    refine le_trans ?_ hroom
    refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
      · exact Finset.card_image_le.trans (by simp)
      · exact Finset.card_image_le.trans (by simp)
    · exact Finset.card_image_le.trans (by simp)
  obtain ⟨c, hc1, hc0⟩ := exists_interpolant β hβ hn hcard (Finset.mem_insert_self x _)
  have hev := evalPt_shiftPoint_cubeTable β S c
  refine ⟨cubeTable S c, cubeTable_mem S hS c, ?_, fun a => ?_, fun i hi => ?_,
    fun m hm => ?_⟩
  · rw [hev, hc1]
  · change evalPt (shiftPoint β 0 G.lanes₁ G.finalWords (raw.pos₀ a)) _ = 0
    rw [hev]
    exact hc0 _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ a))))) (hx a)
  · change evalPt (shiftPoint β 0 G.lanes₁ G.finalWords (raw.pinPoint i ^ 2 ^ G.lanes₀)) _ = 0
    rw [hev]
    exact hc0 _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun i => raw.pinPoint i ^ 2 ^ G.lanes₀) (Finset.mem_univ i)))))
      hi
  · have hmid : (novelCoins β raw).mid₀ k₀ m = shiftPoint β 0 G.lanes₁ G.finalWords
        (raw.deepPoint₀ k₀ m ^ 2 ^ (G.lanes₀ - 1)) := by
      simp only [novelCoins, hk₀, ↓reduceIte]
    rw [hmid, hev]
    exact hc0 _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun m => raw.deepPoint₀ k₀ m ^ 2 ^ (G.lanes₀ - 1))
        (Finset.mem_univ m)))) hm

/-- **The rank of a closed column of level 0 modulo the view, in the novel basis.** Let
the cube blocks be the first `C` blocks (`hS`), with
`queries₀ + pins + deep₀ 0 + 1 ≤ 2 ^ lanes₁ * C ≤ 2 ^ n`, let `β 0, …, β (n - 1)` be
independent over `GF(2)`, and let the extended weights vanish on the cube (`hℓ'`). For all
coins `raw` and every `x` that is not an opened position of level 0 (`hx`), the column at `x` has
rank at least `2 ^ (lanes₀ - 1) - coinHits raw k₀ x` on the pads that `A` does not see, for
every linear map `A` of the words that vanishes where the view and the message of level 1 both
do (`hA`). No public check is used. -/
theorem leaf_rank_novel_capstone (β : ℕ → B)
    (hβ : LinearIndependent (ZMod 2) (fun i : Fin n => β i)) (S : Placement G)
    (hS : ∀ s, S.cubeBlocks ≤ (S.blk (.inr s) : ℕ)) (raw : Raw B G)
    (ℓ' : Dual B (Words B G)) (hℓ' : ∀ v ∈ cubeWords S, ℓ' v = 0)
    (k₀ : Fin G.lanes₀) (hk₀ : (k₀ : ℕ) = 0)
    (hroom : G.queries₀ + G.pins + G.deep₀ k₀ + 1 ≤ 2 ^ G.lanes₁ * S.cubeBlocks)
    (hn : 2 ^ G.lanes₁ * S.cubeBlocks ≤ 2 ^ n) (x : B) (hx : ∀ a, raw.pos₀ a ≠ x)
    {O : Type*} [AddCommGroup O] [Module B O] (A : Words B G →ₗ[B] O)
    (hA : ker (view (novelCoins β raw) ℓ') ⊓ ker (fold₀ (novelCoins β raw)) ≤ ker A) :
    2 ^ (G.lanes₀ - 1) ≤ coinHits raw k₀ x +
      finrank B ↥((ker (A ∘ₗ P S)).map (columnAt β x ∘ₗ P S)) := by
  classical
  obtain ⟨b, hb, hρ, hrow, hpin, hdeep⟩ :=
    exists_cube_interpolant β hβ S hS raw k₀ hk₀ hroom hn x hx
  refine (leaf_rank S (novelCoins β raw) ℓ' hℓ' k₀ hk₀ _ b hb hρ hrow A hA).trans
    (Nat.add_le_add_right (Nat.add_le_add ?_ ?_) _)
  · refine Finset.card_le_card fun i hi => ?_
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_univ i, by_contra fun h => hi.2 (hpin i h)⟩
  · refine Finset.card_le_card fun m hm => ?_
    rw [Finset.mem_filter] at hm ⊢
    exact ⟨Finset.mem_univ m, by_contra fun h => hm.2 (hdeep m h)⟩

/-- With nothing conditioned on, the difference of the columns at two positions takes every value
on the pads, when the cube has two coefficients. -/
theorem columnAt_sub_comp_P_surjective (β : ℕ → B)
    (hβ : LinearIndependent (ZMod 2) (fun i : Fin n => β i)) (S : Placement G)
    (hS : ∀ s, S.cubeBlocks ≤ (S.blk (.inr s) : ℕ))
    (hroom : 2 ≤ 2 ^ G.lanes₁ * S.cubeBlocks) (hn : 2 ^ G.lanes₁ * S.cubeBlocks ≤ 2 ^ n)
    {x x' : B} (hxx : x ≠ x') :
    Function.Surjective ((columnAt β x - columnAt β x' : Words B G →ₗ[B] _) ∘ₗ P S) := by
  classical
  obtain ⟨c, hc1, hc0⟩ := exists_interpolant β hβ hn
    (le_of_eq_of_le (Finset.card_pair hxx) hroom) (Finset.mem_insert_self x {x'})
  have h0 := hc0 x' (Finset.mem_insert_of_mem (Finset.mem_singleton_self x')) (Ne.symm hxx)
  have e : (columnAt β x - columnAt β x' : Words B G →ₗ[B] _) =
      leafColumn (evalPt (shiftPoint β 0 G.lanes₁ G.finalWords x) -
        evalPt (shiftPoint β 0 G.lanes₁ G.finalWords x')) := by
    refine LinearMap.ext fun w => funext fun lam => ?_
    rfl
  rw [e]
  refine leafColumn_comp_P_surjective S _ (cubeTable S c) (cubeTable_mem S hS c) ?_
  rw [LinearMap.sub_apply, evalPt_shiftPoint_cubeTable, evalPt_shiftPoint_cubeTable, hc1, h0,
    sub_zero]

end Rank

/-! ## The guessing probability -/

section Prob

variable [CharP B 2] [Module (ZMod 2) B] [Fintype B] {n : ℕ}

/-- **A closed column of level 0 has a fixed value, given the view, with probability at most
`|B| ^ -(2 ^ (lanes₀ - 1) - coinHits)`.** The data `w₀` are fixed and the pads `p` uniform.
Under the hypotheses of `leaf_rank_novel_capstone`, for every column `y` and every value `v` of
the view, `Pr[column at x = y ∧ view = v] ≤ |B| ^ -(…) · Pr[view = v]`. -/
theorem leaf_fibre_prob_le (β : ℕ → B)
    (hβ : LinearIndependent (ZMod 2) (fun i : Fin n => β i)) (S : Placement G)
    (hS : ∀ s, S.cubeBlocks ≤ (S.blk (.inr s) : ℕ)) (raw : Raw B G)
    (ℓ' : Dual B (Words B G)) (hℓ' : ∀ v ∈ cubeWords S, ℓ' v = 0)
    (k₀ : Fin G.lanes₀) (hk₀ : (k₀ : ℕ) = 0)
    (hroom : G.queries₀ + G.pins + G.deep₀ k₀ + 1 ≤ 2 ^ G.lanes₁ * S.cubeBlocks)
    (hn : 2 ^ G.lanes₁ * S.cubeBlocks ≤ 2 ^ n) (x : B) (hx : ∀ a, raw.pos₀ a ≠ x)
    (w₀ : Words B G) (y : Tab G.lanes₀ B) (v : (Fin G.pins → B) × (Fin G.laterCount → B)) :
    (uniform (S.PadIdx → B)).toOuterMeasure
        {p | columnAt β x (w₀ + P S p) = y ∧ view (novelCoins β raw) ℓ' (w₀ + P S p) = v} ≤
      ((Fintype.card B : ℝ≥0∞)⁻¹) ^ (2 ^ (G.lanes₀ - 1) - coinHits raw k₀ x) *
        (uniform (S.PadIdx → B)).toOuterMeasure
          {p | view (novelCoins β raw) ℓ' (w₀ + P S p) = v} :=
  affine_fibre_prob_le _ _ _ _ (Nat.sub_le_iff_le_add'.mpr
    (leaf_rank_novel_capstone β hβ S hS raw ℓ' hℓ' k₀ hk₀ hroom hn x hx _ inf_le_left)) w₀ y v

/-- **A guess of a closed column of level 0 from the view is right with probability at most
`|B| ^ -(2 ^ (lanes₀ - 1) - coinHits)`**, for fixed coins, fixed data `w₀` and uniform pads.
The guess `g` is any function of the pins and the later disclosures. -/
theorem leaf_guess_prob_le (β : ℕ → B)
    (hβ : LinearIndependent (ZMod 2) (fun i : Fin n => β i)) (S : Placement G)
    (hS : ∀ s, S.cubeBlocks ≤ (S.blk (.inr s) : ℕ)) (raw : Raw B G)
    (ℓ' : Dual B (Words B G)) (hℓ' : ∀ v ∈ cubeWords S, ℓ' v = 0)
    (k₀ : Fin G.lanes₀) (hk₀ : (k₀ : ℕ) = 0)
    (hroom : G.queries₀ + G.pins + G.deep₀ k₀ + 1 ≤ 2 ^ G.lanes₁ * S.cubeBlocks)
    (hn : 2 ^ G.lanes₁ * S.cubeBlocks ≤ 2 ^ n) (x : B) (hx : ∀ a, raw.pos₀ a ≠ x)
    (w₀ : Words B G) (g : (Fin G.pins → B) × (Fin G.laterCount → B) → Tab G.lanes₀ B) :
    (uniform (S.PadIdx → B)).toOuterMeasure
        {p | columnAt β x (w₀ + P S p) = g (view (novelCoins β raw) ℓ' (w₀ + P S p))} ≤
      ((Fintype.card B : ℝ≥0∞)⁻¹) ^ (2 ^ (G.lanes₀ - 1) - coinHits raw k₀ x) :=
  affine_guess_prob_le _ _ _ _ (Nat.sub_le_iff_le_add'.mpr
    (leaf_rank_novel_capstone β hβ S hS raw ℓ' hℓ' k₀ hk₀ hroom hn x hx _ inf_le_left)) w₀ g

/-- **The same for the view of the compact game, relative to an event of the view.** The view
is the pins `J₀` of the word and then the rows `LmapC` for the coins `raw h` and the weights
`ℓ' h` that the pins `h` choose; the binding points do not depend on `h` (`hJ`). Let `E` be an
event of the view on which `x` is not an opened position of level 0 and at most `j` field
coins fall on `x` (`hE`). Then a guess `g` of the column at `x` from the view satisfies
`Pr[E ∧ the guess is right] ≤ |B| ^ -(2 ^ (lanes₀ - 1) - j) · Pr[E]`. For
`j ≥ 2 ^ (lanes₀ - 1)` the bound is trivial (natural subtraction); for `lanes₀ = 0` there is no
round `k₀` and the statement is vacuous. The coins `raw h` may depend on the pins `h` only: see
`§ What is not shown` for the order of the messages. -/
theorem leaf_staged_guess_prob_le [DecidableEq B] (β : ℕ → B)
    (hβ : LinearIndependent (ZMod 2) (fun i : Fin n => β i)) (S : Placement G)
    (hS : ∀ s, S.cubeBlocks ≤ (S.blk (.inr s) : ℕ))
    (J₀ : Words B G →ₗ[B] (Fin G.pins → B)) (raw : (Fin G.pins → B) → Raw B G)
    (hJ : ∀ h, J (novelCoins β (raw h)) = J₀)
    (ℓ' : (Fin G.pins → B) → Dual B (Words B G)) (hℓ' : ∀ h, ∀ v ∈ cubeWords S, ℓ' h v = 0)
    (k₀ : Fin G.lanes₀) (hk₀ : (k₀ : ℕ) = 0)
    (hroom : G.queries₀ + G.pins + G.deep₀ k₀ + 1 ≤ 2 ^ G.lanes₁ * S.cubeBlocks)
    (hn : 2 ^ G.lanes₁ * S.cubeBlocks ≤ 2 ^ n) (x : B) (j : ℕ)
    (E : (Fin G.pins → B) × (Fin G.laterCount → B) → Prop)
    (hE : ∀ ω, E ω → (∀ a, (raw ω.1).pos₀ a ≠ x) ∧ coinHits (raw ω.1) k₀ x ≤ j)
    (w₀ : Words B G) (g : (Fin G.pins → B) × (Fin G.laterCount → B) → Tab G.lanes₀ B) :
    (uniform (S.PadIdx → B)).toOuterMeasure
        {p | E (stagedView J₀ (fun h => LmapC (novelCoins β (raw h)) (ℓ' h)) (P S) w₀ p) ∧
          columnAt β x (w₀ + P S p) =
            g (stagedView J₀ (fun h => LmapC (novelCoins β (raw h)) (ℓ' h)) (P S) w₀ p)} ≤
      ((Fintype.card B : ℝ≥0∞)⁻¹) ^ (2 ^ (G.lanes₀ - 1) - j) *
        (uniform (S.PadIdx → B)).toOuterMeasure
          {p | E (stagedView J₀ (fun h => LmapC (novelCoins β (raw h)) (ℓ' h)) (P S) w₀ p)} := by
  refine staged_guess_prob_le _ _ _ _ E _ (fun ω hω => ?_) w₀ g
  obtain ⟨hx, hj⟩ := hE ω hω
  have hA : ker (view (novelCoins β (raw ω.1)) (ℓ' ω.1)) ⊓ ker (fold₀ (novelCoins β (raw ω.1))) ≤
      ker (J₀.prod (LmapC (novelCoins β (raw ω.1)) (ℓ' ω.1))) := by
    intro w hw
    have h2 := Prod.ext_iff.mp (LinearMap.mem_ker.mp hw.1)
    refine LinearMap.mem_ker.mpr (Prod.ext ?_ (LmapC_eq_zero_of_Lmap _ _ h2.2))
    rw [← hJ ω.1]
    exact h2.1
  have h := leaf_rank_novel_capstone β hβ S hS (raw ω.1) (ℓ' ω.1) (hℓ' ω.1) k₀ hk₀ hroom hn x
    hx _ hA
  omega

omit [Module (ZMod 2) B] in
/-- **A uniform field coin falls on a given position with probability at most `1 / |B|`.** In
characteristic two `z ↦ z ^ 2 ^ k` is injective, so one `z` at most has `z ^ 2 ^ k = x`. Each
coin that `coinHits` counts is of this form. -/
theorem coin_hit_prob_le (k : ℕ) (x : B) :
    (uniform B).toOuterMeasure {z | z ^ 2 ^ k = x} ≤ (Fintype.card B : ℝ≥0∞)⁻¹ := by
  have hsub : ∀ z ∈ {z : B | z ^ 2 ^ k = x}, ∀ z' ∈ {z : B | z ^ 2 ^ k = x}, z = z' := by
    intro z hz z' hz'
    have h0 : (z - z') ^ 2 ^ k = 0 := by
      rw [sub_pow_char_pow, show z ^ 2 ^ k = x from hz, show z' ^ 2 ^ k = x from hz', sub_self]
    exact sub_eq_zero.mp ((pow_eq_zero_iff (pow_ne_zero k two_ne_zero)).mp h0)
  have hcard : {z : B | z ^ 2 ^ k = x}.ncard ≤ 1 := (Set.ncard_le_one).mpr hsub
  rw [uniform_apply_set, div_eq_mul_inv]
  calc (({z : B | z ^ 2 ^ k = x}.ncard : ℕ) : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞)⁻¹
      ≤ ((1 : ℕ) : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞)⁻¹ := by gcongr
    _ = (Fintype.card B : ℝ≥0∞)⁻¹ := by rw [Nat.cast_one, one_mul]

omit [CharP B 2] [Module (ZMod 2) B] in
/-- **With nothing conditioned on, a column of level 0 has a fixed value with probability
`|B| ^ -(2 ^ lanes₀)` at most**, for fixed data and uniform pads. No coin enters, and there is
no hypothesis on the basis. -/
theorem leaf_value_prob_le (β : ℕ → B) (S : Placement G)
    (hS : ∀ s, S.cubeBlocks ≤ (S.blk (.inr s) : ℕ))
    (hroom : 1 ≤ 2 ^ G.lanes₁ * S.cubeBlocks) (x : B) (w₀ : Words B G) (y : Tab G.lanes₀ B) :
    (uniform (S.PadIdx → B)).toOuterMeasure {p | columnAt β x (w₀ + P S p) = y} ≤
      ((Fintype.card B : ℝ≥0∞)⁻¹) ^ 2 ^ G.lanes₀ := by
  have h := affine_value_prob_le _ _ (columnAt_comp_P_surjective β S hS hroom x) w₀ y
  rwa [Module.finrank_pi, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h

/-- **With nothing conditioned on, the columns of level 0 at two positions are equal with
probability `|B| ^ -(2 ^ lanes₀)` at most**, for fixed data and uniform pads. -/
theorem leaf_pair_prob_le (β : ℕ → B)
    (hβ : LinearIndependent (ZMod 2) (fun i : Fin n => β i)) (S : Placement G)
    (hS : ∀ s, S.cubeBlocks ≤ (S.blk (.inr s) : ℕ))
    (hroom : 2 ≤ 2 ^ G.lanes₁ * S.cubeBlocks) (hn : 2 ^ G.lanes₁ * S.cubeBlocks ≤ 2 ^ n)
    {x x' : B} (hxx : x ≠ x') (w₀ : Words B G) :
    (uniform (S.PadIdx → B)).toOuterMeasure
        {p | columnAt β x (w₀ + P S p) = columnAt β x' (w₀ + P S p)} ≤
      ((Fintype.card B : ℝ≥0∞)⁻¹) ^ 2 ^ G.lanes₀ := by
  have h := affine_value_prob_le _ _ (columnAt_sub_comp_P_surjective β hβ S hS hroom hn hxx) w₀ 0
  rw [Module.finrank_pi, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h
  refine le_of_eq_of_le (congrArg _ (Set.ext fun p => ?_)) h
  change _ = _ ↔ columnAt β x (w₀ + P S p) - columnAt β x' (w₀ + P S p) = 0
  rw [sub_eq_zero]

end Prob

end PQZcash.Hinoki.ZK.LeafRank
