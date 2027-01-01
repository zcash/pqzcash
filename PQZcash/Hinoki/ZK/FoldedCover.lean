module

public import PQZcash.Hinoki.ZK.LanePadsCover
public import PQZcash.Hinoki.ZK.PadFibre
public import PQZcash.Hinoki.ZK.PlacementSColumns
public import PQZcash.Hinoki.ZK.Uniform

@[expose] public section

/-!
# Folded coverage: the whole message of level 1 in the view, for a placement S without block pads

A placement S with no block-pad block (`S.blockBlocks = 0`) has a copied pad for every lane of
level 1 in every block after the home blocks: every cell of the message of level 1 has its own
pad. `LanePadsCover.lean` proves that such a placement covers the data against the pins and the
later disclosures whenever the predicate `LanePads.GoodS₀` of level 0 holds. This file proves
the same with **every coordinate of the message of level 1** added to the view: the folded
message `fold₀ κ` of the committed word, all `2 ^ lanes₁ * finalWords` cells of it.

The second Merkle tree of the opening commits to the columns of the encoding of the folded
message, so every leaf of that tree, salted or not, is a function of the folded message. The
statements here are the linear algebra behind removing the leaf salts of the second tree at a
key with a pad for every cell (`notes/second-tree-salt.md`, §3.5 and §8.1). The key switch
authorization is such a key (`Release.keySwitchS_blockBlocks`).

## The condition on level 0

`LayoutS.Level0ForcedRel` is the condition: a disclosed functional that vanishes on the cube
words **that fold to zero** is a multiple of the extended weights plus a functional of the
folded words. The note calls it (G0) in rank form. It implies `LayoutS.Level0Forced`, which asks
the same of the functionals that vanish on the whole cube (`Level0ForcedRel.level0Forced`).

It holds under the same four public predicates `H0'`, `H1`, `H2`, `H3` of `GoodS.lean`
(`level0ForcedRel_of_h`). `Level0.forced` is already stated for the cube tables that fold to
zero, so the proof is that of `LayoutS.level0Forced_of_h` with the weaker premise carried
through. No new condition on the coins is needed, and the bound on the failure of the test of
level 0 (`Check/LanePads.lean`) is the bound for folded coverage (`Check/FoldedCover.lean`).

## Results

For `S.blockBlocks = 0`:

* `coversS_folded_of_forced`: nonzero fold challenges of level 0 and `Level0ForcedRel` in its
  weaker form imply `Covers` for `foldedView`, the view with the folded message.
* `coversS_folded`: `GoodS₀` implies `Covers` for `foldedView`, for every query.
* `exists_pads_folded`: the same unfolded. Every change of data that keeps the claim is seen,
  in the pins, in the later disclosures **and in the folded message**, exactly as some change
  of pads is.
* `coversS_lanePads_with`: `GoodS₀` implies `Covers` for the view with any linear function of
  the folded message.
* `Covers.map_uniform_eq`: coverage gives equal laws of the observations for two data with the
  same claim and uniform pads. `foldedView_law_eq` is that for `foldedView`, and
  `bareColumns_law_eq` (from `GoodS₀`; `bareColumns_law_eq_of_covers` from coverage) for the
  view with every column of the second tree, as the column code
  `CompactS.ColumnCode.column₁` computes them from the folded message.

* `fold₀_comp_P_surjective`, `bareColumn_value_prob_le`, `bareColumn_pair_prob_le`: with
  nothing conditioned on, a column of the second tree is uniform: it has a fixed value, and
  two columns are equal, with probability at most `|B| ^ -(2 ^ lanes₁)`.

## What is not claimed

* **Block-pad keys are not covered.** With a block-pad block the pads reach only the messages
  of level 1 that are constant along the lanes there, and the folded message is not hidden as a
  whole: modulo that constant it is a function of the data. IronwoodJoinSplit 2×2 and 5×5,
  OrchardRecovery, SaplingRecovery and the Orchard key switch have block-pad blocks.
* These are statements at **fixed coins and a fixed query**. The coins of an opening are
  hashes of the transcript; `FoldedHiding.lean` has the statement for the interactive game, and
  no statement here is about a hash or about the random-oracle games of the library, which all
  hash the second tree with salts.
* The Rust at common `a71b2fe4` salts the second tree (`salted(level) = level > 0`). Nothing
  here is a statement about it.
* How often `GoodS₀` holds is in `Check/FoldedCover.lean`.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle LinearMap Module

/-! ## Coverage gives equal laws -/

section Law

variable {B Data Pads Words Obs : Type*} [CommRing B]
  [AddCommGroup Data] [Module B Data] [AddCommGroup Pads] [Module B Pads]
  [AddCommGroup Words] [Module B Words] [AddCommGroup Obs] [Module B Obs]
  {ℓ : Data →ₗ[B] B} {E : Data →ₗ[B] Words} {P : Pads →ₗ[B] Words} {A : Words →ₗ[B] Obs}

/-- **Under coverage the observations of two data with the same claim have the same law.** The
word is `E D + P p` with uniform pads `p`. If the pads cover the data against `A` and `D`, `D'`
have the same claim, `A` of the word of `D` has the law of `A` of the word of `D'`. The proof
translates the pads by the absorbing shift (`exists_shift_of_mem_range`). -/
theorem Covers.map_uniform_eq [Fintype Pads] (h : Covers ℓ E P A) {D D' : Data}
    (hD : ℓ D = ℓ D') :
    (uniform Pads).map (fun p => A (E D + P p)) = (uniform Pads).map (fun p => A (E D' + P p)) := by
  obtain ⟨b, hb⟩ := exists_shift_of_mem_range (h.mem_range hD)
  calc (uniform Pads).map (fun p => A (E D + P p))
      = (uniform Pads).map ((fun p => A (E D' + P p)) ∘ (· + b)) :=
        congrArg (PMF.map · _) (funext fun p => hb p)
    _ = (uniform Pads).map (fun p => A (E D' + P p)) := by
        rw [← PMF.map_comp, map_uniform_add_right]

end Law

namespace LayoutS

open Submodule Fold Peel Level Disclosures

variable {B : Type*} [Field B] {G : Geometry} {ι : Type*}

/-! ## The condition on level 0, relative to the cube words that fold to zero -/

/-- **The general-position condition on level 0 for folded coverage** ((G0) of
`notes/second-tree-salt.md`, in rank form): a disclosed functional that vanishes on the cube
words **that the folds of level 0 send to zero** is a multiple of the extended weights `ℓ'`
plus a generator of level 1 on the folded words. It is `Level0Forced` with a weaker premise on
the functional, so it is the stronger statement (`Level0ForcedRel.level0Forced`). The four
public predicates of `GoodS.lean` imply it (`level0ForcedRel_of_h`). -/
def Level0ForcedRel (S : Placement G) (κ : Coins B G) (ℓ' : Dual B (Words B G)) : Prop :=
  rowSpace κ ℓ' ⊓ (cubeWords S ⊓ ker (fold₀ κ)).dualAnnihilator ≤
    (Gen κ.column₁ κ.level₁ (weight₁ κ ℓ') (singles₁ κ)).map (fold₀ κ).dualMap ⊔ span B {ℓ'}

/-- The relative condition implies `Level0Forced`: a functional that vanishes on the cube
vanishes on the cube words that fold to zero. -/
theorem Level0ForcedRel.level0Forced {S : Placement G} {κ : Coins B G}
    {ℓ' : Dual B (Words B G)} (h : Level0ForcedRel S κ ℓ') : Level0Forced S κ ℓ' :=
  (inf_le_inf_left _ (dualAnnihilator_anti inf_le_left)).trans h

/-- **Level 0 is forced onto the claim, relative to the cube words that fold to zero.** Under
the public predicates `H0'`, `H1`, `H2` and `H3`, a disclosed functional that vanishes on the
cube words that fold to zero is a multiple of the weights `ℓ'` plus a generator of level 1 on
the folded words. The only hypothesis on `ℓ'` is that it vanishes on the cube.

This is `level0Forced_of_h` with the weaker premise on the functional. The proof is the same:
`Level0.forced` is stated for the cube tables that fold to zero, and the part of the functional
that comes from level 1 vanishes on every word that folds to zero. The predicates are those of
coverage without the folded message; nothing is added. -/
theorem level0ForcedRel_of_h [CharP B 2] (S : Placement G) (κ : Coins B G)
    (ℓ' : Dual B (Words B G)) (hℓ : ℓ' ∈ (cubeWords S).dualAnnihilator) (h0 : H0' κ)
    (h1 : H1 κ) (h2 : H2 S κ) (h3 : H3 κ) : Level0ForcedRel S κ ℓ' := by
  rintro φ ⟨hφ, hann⟩
  obtain ⟨u, hu, τ, hτ, rfl⟩ := mem_sup.mp (rowSpace_le κ ℓ' hφ)
  obtain ⟨ψ, hψ, rfl⟩ := hτ
  have hlam : κ.pinScale • ℓ' ∈ (cube (cubeMid S) G.lanes₀).dualAnnihilator := by
    rw [← cubeWords_eq]
    exact smul_mem _ _ hℓ
  -- The part from level 0 vanishes on the cube tables that the level folds to zero.
  have hu' : u ∈ (cube (cubeMid S) G.lanes₀ ⊓ ker (foldN (level₀ κ).x)).dualAnnihilator := by
    refine (mem_dualAnnihilator _).mpr fun y hy => ?_
    have hy1 : y ∈ cubeWords S := by
      rw [cubeWords_eq]
      exact hy.1
    have hy2 : fold₀ κ y = 0 := LinearMap.mem_ker.mp hy.2
    have h := (mem_dualAnnihilator _).mp hann y ⟨hy1, LinearMap.mem_ker.mpr hy2⟩
    rwa [LinearMap.add_apply, LinearMap.dualMap_apply, hy2, map_zero, add_zero] at h
  have hforced := Level0.forced (cubeMid S) (rho₀ κ) (level₀ κ) (pinBatch κ) (κ.pinScale • ℓ')
    hlam h0.1 h1 h2 h3.2 (fun _ => trivial) ⟨hu, hu'⟩
  obtain ⟨v, hv, w, hw, rfl⟩ := mem_sup.mp hforced
  obtain ⟨χ, hχ, rfl⟩ := hv
  obtain ⟨a, rfl⟩ := mem_span_singleton.mp hw
  have hχ' := out_le_Gen κ ℓ' h3.1 h0.2 hχ
  rw [add_right_comm]
  refine add_mem (mem_sup_left (add_mem (mem_map_of_mem hχ') (mem_map_of_mem hψ)))
    (mem_sup_right ?_)
  rw [smul_smul]
  exact smul_mem _ _ (mem_span_singleton_self ℓ')

/-- `level0ForcedRel_of_h` for the extended weights of a data layout, which vanish on the cube.
So the condition does not depend on the query weights `ℓ`. -/
theorem level0ForcedRel_extend [CharP B 2] [Fintype ι] [DecidableEq ι] {S : Placement G}
    (D : DataLayout S ι) (κ : Coins B G) (ℓ : Dual B (ι → B)) (h0 : H0' κ) (h1 : H1 κ)
    (h2 : H2 S κ) (h3 : H3 κ) : Level0ForcedRel S κ (D.extend ℓ) :=
  level0ForcedRel_of_h S κ _
    ((mem_dualAnnihilator _).mpr fun _ hv => D.extend_apply_of_mem_cubeWords ℓ hv) h0 h1 h2 h3

end LayoutS

namespace LanePads

open Submodule Fold Peel Level Disclosures LayoutS CompactS

/-! ## Coverage with the folded message in the view -/

section Covers

variable {B : Type*} [Field B] {G : Geometry} {ι : Type*}

/-- The view of an opening **with the whole message of level 1**: the pins, the later
disclosures, and every coordinate of the folded message `fold₀ κ` of the word. The second tree
of the opening commits to the columns of the encoding of that message, so all its leaves are
functions of the last component. -/
noncomputable abbrev foldedView (κ : Coins B G) (ℓ' : Dual B (Words B G)) :
    Words B G →ₗ[B] ((Fin G.pins → B) × (Fin G.laterCount → B)) × Mid B G :=
  ((J κ).prod (Lmap κ ℓ')).prod (fold₀ κ)

/-- **Folded coverage from the exact condition on level 0.** If the placement has no block-pad
block (`hS`), the fold challenges of level 0 are nonzero (`hx`), and every disclosed functional
that vanishes on the cube words that fold to zero is a multiple of the extended weights plus a
functional of the folded words (`h₀`), the pads cover the data against the pins, the later
disclosures and **the whole folded message**. `h₀` is implied by `LayoutS.Level0ForcedRel`. It
is `coversS_lanePads_of_forced_with` at `X = id`. It does not apply to a placement with
block-pad blocks, and it is not a zero-knowledge statement. -/
theorem coversS_folded_of_forced [CharP B 2] [Fintype ι] [DecidableEq ι] {S : Placement G}
    (hS : S.blockBlocks = 0) (D : DataLayout S ι) (κ : Coins B G) (ℓ : Dual B (ι → B))
    (hx : ∏ k, κ.x₀ k ≠ 0)
    (h₀ : rowSpace κ (D.extend ℓ) ⊓ (cubeWords S ⊓ ker (fold₀ κ)).dualAnnihilator ≤
      range (fold₀ κ).dualMap ⊔ span B {D.extend ℓ}) :
    Covers ℓ D.E (P S) (foldedView κ (D.extend ℓ)) := by
  have h := coversS_lanePads_of_forced_with (LinearMap.id : Mid B G →ₗ[B] Mid B G) hS D κ ℓ hx
    (by rwa [LinearMap.id_comp])
  rwa [LinearMap.id_comp] at h

/-- **Folded coverage from the predicate of level 0.** If the placement has no block-pad block
(`hS`) and `GoodS₀` holds for the coins `κ`, the pads cover the data against the pins, the later
disclosures and the whole folded message, for every query `ℓ`. The predicate is the one of
`coversS_lanePads`: the folded message costs no further condition on the coins. This is exact
and conditional on `GoodS₀`. Block-pad keys are not covered, and it is not a zero-knowledge
statement. -/
theorem coversS_folded [CharP B 2] [Fintype ι] [DecidableEq ι] {S : Placement G}
    (hS : S.blockBlocks = 0) (D : DataLayout S ι) (κ : Coins B G) (ℓ : Dual B (ι → B))
    (h : GoodS₀ S κ) : Covers ℓ D.E (P S) (foldedView κ (D.extend ℓ)) :=
  coversS_folded_of_forced hS D κ ℓ (Finset.prod_ne_zero_iff.mpr fun k _ => (h.1.1 k).1)
    ((level0ForcedRel_extend D κ ℓ h.1 h.2.1 h.2.2.1 h.2.2.2).trans
      (sup_le_sup_right LinearMap.map_le_range _))

/-- **Every change of data that keeps the claim is absorbed by the pads, in the sent values and
in the folded message together** (the Proposition of `notes/second-tree-salt.md` §3.5). For a
placement with no block-pad block and coins with `GoodS₀`: for every data change `d` with claim
zero there is a pad change `b` with the same pins, the same later disclosures and the same
folded message. -/
theorem exists_pads_folded [CharP B 2] [Fintype ι] [DecidableEq ι] {S : Placement G}
    (hS : S.blockBlocks = 0) (D : DataLayout S ι) (κ : Coins B G) (ℓ : Dual B (ι → B))
    (h : GoodS₀ S κ) (d : ι → B) (hd : ℓ d = 0) :
    ∃ b : S.PadIdx → B, J κ (P S b) = J κ (D.E d) ∧
      Lmap κ (D.extend ℓ) (P S b) = Lmap κ (D.extend ℓ) (D.E d) ∧
      fold₀ κ (P S b) = fold₀ κ (D.E d) := by
  obtain ⟨b, hb⟩ := coversS_folded hS D κ ℓ h d hd
  have h1 := congrArg Prod.fst hb
  exact ⟨b, congrArg Prod.fst h1, congrArg Prod.snd h1, congrArg Prod.snd hb⟩

/-- **Coverage with any linear function of the folded message in the view, from the predicate
of level 0.** For a placement with no block-pad block and coins with `GoodS₀`, and every linear
map `X` of the message of level 1: the pads cover the data against the pins, the later
disclosures and `X ∘ fold₀ κ`. `coversS_lanePads` is the case `X = 0` and `coversS_folded` the
case `X = id`. -/
theorem coversS_lanePads_with [CharP B 2] [Fintype ι] [DecidableEq ι] {S : Placement G}
    {Ob : Type*} [AddCommGroup Ob] [Module B Ob] (X : Mid B G →ₗ[B] Ob)
    (hS : S.blockBlocks = 0) (D : DataLayout S ι) (κ : Coins B G) (ℓ : Dual B (ι → B))
    (h : GoodS₀ S κ) :
    Covers ℓ D.E (P S) (((J κ).prod (Lmap κ (D.extend ℓ))).prod (X ∘ₗ fold₀ κ)) :=
  (coversS_folded hS D κ ℓ h).of_ker_le fun w _ hw => by
    have h1 : ((J κ).prod (Lmap κ (D.extend ℓ))) w = 0 := congrArg Prod.fst hw
    have h2 : fold₀ κ w = 0 := congrArg Prod.snd hw
    refine Prod.ext h1 ?_
    change X (fold₀ κ w) = 0
    rw [h2, map_zero]

end Covers

/-! ## The law of the sent values and the folded message -/

section Law

variable {B : Type} [Field B] [Fintype B] {G : Geometry} {ι : Type*}

/-- **Under folded coverage the sent values and every leaf input of an unsalted second tree
have a law that does not depend on the data.** `K` is any column code; `K.column₁ mid j` is
column `j` of the encoded table of level 1, the leaf input of the second tree at position `j`
when it is hashed without a salt, and the prover's columns `CompactS.rows₂` are these at the
folded message of its word. If the pads cover the data against `foldedView` (`hcov`), then for
uniform pads the pins, the later disclosures and the columns of the second tree at **all** `m₂`
positions, opened or not, have the same joint law for any two data with the same claim.

No salt of the second tree occurs in the statement. The coins, the query and the code are
fixed, and no hash is applied: it says that the second tree in the clear discloses nothing of
the data beyond the claim, not that a game with an unsalted second tree is simulated in the
random-oracle model. -/
theorem bareColumns_law_eq_of_covers [Fintype ι] [DecidableEq ι] {S : Placement G}
    {Hd OC : Type*} {m₁ m₂ : ℕ} (K : ColumnCode B G Hd OC m₁ m₂) (D : DataLayout S ι)
    (κ : Coins B G) (ℓ : Dual B (ι → B))
    (hcov : Covers ℓ D.E (P S) (foldedView κ (D.extend ℓ))) {d d' : ι → B} (hd : ℓ d = ℓ d') :
    (uniform (S.PadIdx → B)).map (fun p =>
        (J κ (D.E d + P S p), Lmap κ (D.extend ℓ) (D.E d + P S p),
          fun j => K.column₁ (fold₀ κ (D.E d + P S p)) j)) =
      (uniform (S.PadIdx → B)).map (fun p =>
        (J κ (D.E d' + P S p), Lmap κ (D.extend ℓ) (D.E d' + P S p),
          fun j => K.column₁ (fold₀ κ (D.E d' + P S p)) j)) := by
  have e := congrArg
    (PMF.map fun v : ((Fin G.pins → B) × (Fin G.laterCount → B)) × Mid B G =>
      (v.1.1, v.1.2, fun j => K.column₁ v.2 j))
    (hcov.map_uniform_eq hd)
  rw [PMF.map_comp, PMF.map_comp] at e
  exact e

/-- **The sent values and the folded message have a law that does not depend on the data.** For
a placement with no block-pad block, coins with `GoodS₀` and uniform pads: the pins, the later
disclosures and the whole folded message of the word `D.E d + P S p` have the same joint law
for any two data `d`, `d'` with the same claim `ℓ d = ℓ d'`.

The coins and the query are fixed here. It is not a statement about a game: the coins of an
opening depend on the transcript (`FoldedHiding.lean` has the interactive form). Block-pad keys
are not covered. -/
theorem foldedView_law_eq [CharP B 2] [Fintype ι] [DecidableEq ι] {S : Placement G}
    (hS : S.blockBlocks = 0) (D : DataLayout S ι) (κ : Coins B G) (ℓ : Dual B (ι → B))
    (h : GoodS₀ S κ) {d d' : ι → B} (hd : ℓ d = ℓ d') :
    (uniform (S.PadIdx → B)).map (fun p => foldedView κ (D.extend ℓ) (D.E d + P S p)) =
      (uniform (S.PadIdx → B)).map (fun p => foldedView κ (D.extend ℓ) (D.E d' + P S p)) :=
  (coversS_folded hS D κ ℓ h).map_uniform_eq hd

/-- **The sent values and every leaf input of an unsalted second tree have a law that does not
depend on the data, from the predicate of level 0.** `bareColumns_law_eq_of_covers` for a
placement with no block-pad block and coins with `GoodS₀`: the pins, the later disclosures and
the columns `K.column₁` of the second tree at all positions have the same joint law for any two
data with the same claim. The scope is that of `bareColumns_law_eq_of_covers`: fixed coins, no
hash, no game. Block-pad keys are not covered. -/
theorem bareColumns_law_eq [CharP B 2] [Fintype ι] [DecidableEq ι] {S : Placement G}
    {Hd OC : Type*} {m₁ m₂ : ℕ} (K : ColumnCode B G Hd OC m₁ m₂)
    (hS : S.blockBlocks = 0) (D : DataLayout S ι) (κ : Coins B G) (ℓ : Dual B (ι → B))
    (h : GoodS₀ S κ) {d d' : ι → B} (hd : ℓ d = ℓ d') :
    (uniform (S.PadIdx → B)).map (fun p =>
        (J κ (D.E d + P S p), Lmap κ (D.extend ℓ) (D.E d + P S p),
          fun j => K.column₁ (fold₀ κ (D.E d + P S p)) j)) =
      (uniform (S.PadIdx → B)).map (fun p =>
        (J κ (D.E d' + P S p), Lmap κ (D.extend ℓ) (D.E d' + P S p),
          fun j => K.column₁ (fold₀ κ (D.E d' + P S p)) j)) :=
  bareColumns_law_eq_of_covers K D κ ℓ (coversS_folded hS D κ ℓ h) hd

end Law

/-! ## A column of the second tree with nothing conditioned on -/

section Column

open scoped ENNReal

variable {B : Type} [Field B] {G : Geometry}

/-- **Without block pads the fold of the pads is every message of level 1.** If the placement
has no block-pad block and the fold challenges of level 0 are nonzero, `fold₀ κ ∘ P S` is onto:
`map_fold₀_range_P` as a statement about the composite. -/
theorem fold₀_comp_P_surjective [CharP B 2] (S : Placement G) (hS : S.blockBlocks = 0)
    (κ : Coins B G) (hx : ∏ k, κ.x₀ k ≠ 0) : Function.Surjective (fold₀ κ ∘ₗ P S) := by
  intro T
  have hT : T ∈ (range (P S)).map (foldN κ.x₀ : Words B G →ₗ[B] Mid B G) := by
    rw [map_fold₀_range_P S hS κ.x₀ hx]
    exact Submodule.mem_top
  obtain ⟨_, ⟨p, rfl⟩, rfl⟩ := hT
  exact ⟨p, rfl⟩

/-- The column of a message of level 1 for the value functional `ρ` of a position: `ρ` of every
lane. `ColumnCode.column₁ mid j` lists it for `ρ = K.ev₁ j` (`column₁_eq_iff`). -/
def midColumn (ρ : Dual B (Final B G)) : Mid B G →ₗ[B] Tab G.lanes₁ B :=
  LinearMap.pi fun lam => ρ ∘ₗ LinearMap.proj lam

/-- A column of level 1 takes every value when its functional is not zero. -/
theorem midColumn_surjective {ρ : Dual B (Final B G)} (hρ : ρ ≠ 0) :
    Function.Surjective (midColumn ρ) := by
  obtain ⟨f, hf⟩ : ∃ f, ρ f ≠ 0 := by
    by_contra h
    exact hρ (LinearMap.ext fun f => by_contra fun hf => h ⟨f, hf⟩)
  intro y
  refine ⟨fun lam => (y lam * (ρ f)⁻¹) • f, funext fun lam => ?_⟩
  change ρ ((y lam * (ρ f)⁻¹) • f) = y lam
  rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hf, mul_one]

/-- Two lists of a column of the second tree are equal exactly when the columns are. -/
theorem column₁_eq_iff [DecidableEq B] {Hd OC : Type*} {m₁ m₂ : ℕ}
    (K : ColumnCode B G Hd OC m₁ m₂) (mid mid' : Mid B G) (j j' : Fin m₂) :
    K.column₁ mid j = K.column₁ mid' j' ↔
      midColumn (K.ev₁ j) mid = midColumn (K.ev₁ j') mid' := by
  unfold ColumnCode.column₁
  rw [List.map_inj_left]
  exact ⟨fun h => funext fun lam => h lam (mem_lanesC lam), fun h lam _ => congrFun h lam⟩

variable [Fintype B] [DecidableEq B] {Hd OC : Type*} {m₁ m₂ : ℕ}

/-- **With nothing conditioned on, a column of the second tree has a fixed value with
probability at most `|B| ^ -(2 ^ lanes₁)`**, for a placement with no block-pad block, nonzero
fold challenges of level 0, fixed data `w₀` and uniform pads. `hj`: the code reads something at
position `j`. The column is uniform: the pads reach every message of level 1.

This is the entropy of one leaf input of an unsalted second tree of an attempt of which nothing
is shown. It is not a bound given the view. The proof uses that the pads reach every message
of level 1, which is `hS`; for a placement with block-pad blocks nothing is proved here. -/
theorem bareColumn_value_prob_le [CharP B 2] (S : Placement G) (hS : S.blockBlocks = 0)
    (κ : Coins B G) (hx : ∏ k, κ.x₀ k ≠ 0) (K : ColumnCode B G Hd OC m₁ m₂) (j : Fin m₂)
    (hj : K.ev₁ j ≠ 0) (w₀ : Words B G) (y : List B) :
    (uniform (S.PadIdx → B)).toOuterMeasure
        {p | K.column₁ (fold₀ κ (w₀ + P S p)) j = y} ≤
      ((Fintype.card B : ℝ≥0∞)⁻¹) ^ 2 ^ G.lanes₁ := by
  have hsurj : Function.Surjective ((midColumn (K.ev₁ j) ∘ₗ fold₀ κ) ∘ₗ P S) :=
    (midColumn_surjective hj).comp (fold₀_comp_P_surjective S hS κ hx)
  by_cases hne : ∃ p₀, K.column₁ (fold₀ κ (w₀ + P S p₀)) j = y
  · obtain ⟨p₀, hp₀⟩ := hne
    have h := Fibre.affine_value_prob_le _ _ hsurj w₀
      (midColumn (K.ev₁ j) (fold₀ κ (w₀ + P S p₀)))
    rw [Module.finrank_pi, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h
    refine (MeasureTheory.measure_mono fun p hp => ?_).trans h
    exact (column₁_eq_iff K _ _ j j).mp (hp.trans hp₀.symm)
  · have hempty : {p | K.column₁ (fold₀ κ (w₀ + P S p)) j = y} = ∅ :=
      Set.eq_empty_of_forall_notMem fun p hp => hne ⟨p, hp⟩
    rw [hempty, MeasureTheory.measure_empty]
    exact zero_le

/-- **With nothing conditioned on, the columns of the second tree at two positions are equal
with probability at most `|B| ^ -(2 ^ lanes₁)`**, under the hypotheses of
`bareColumn_value_prob_le`, when the code reads different functionals at the two positions
(`hjj`). So two leaves of an unsalted second tree have the same input with that probability at
most. -/
theorem bareColumn_pair_prob_le [CharP B 2] (S : Placement G) (hS : S.blockBlocks = 0)
    (κ : Coins B G) (hx : ∏ k, κ.x₀ k ≠ 0) (K : ColumnCode B G Hd OC m₁ m₂) {j j' : Fin m₂}
    (hjj : K.ev₁ j ≠ K.ev₁ j') (w₀ : Words B G) :
    (uniform (S.PadIdx → B)).toOuterMeasure
        {p | K.column₁ (fold₀ κ (w₀ + P S p)) j = K.column₁ (fold₀ κ (w₀ + P S p)) j'} ≤
      ((Fintype.card B : ℝ≥0∞)⁻¹) ^ 2 ^ G.lanes₁ := by
  have hsurj : Function.Surjective ((midColumn (K.ev₁ j - K.ev₁ j') ∘ₗ fold₀ κ) ∘ₗ P S) :=
    (midColumn_surjective (sub_ne_zero.mpr hjj)).comp (fold₀_comp_P_surjective S hS κ hx)
  have h := Fibre.affine_value_prob_le _ _ hsurj w₀ 0
  rw [Module.finrank_pi, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h
  refine (MeasureTheory.measure_mono fun p hp => ?_).trans h
  have e := (column₁_eq_iff K _ _ j j').mp hp
  refine funext fun lam => ?_
  have e' := congrFun e lam
  change (K.ev₁ j - K.ev₁ j') (fold₀ κ (w₀ + P S p) lam) = 0
  rw [LinearMap.sub_apply, sub_eq_zero]
  exact e'

end Column

end LanePads

end PQZcash.Hinoki.ZK
