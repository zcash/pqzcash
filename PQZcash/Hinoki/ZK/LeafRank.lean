module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import PQZcash.Hinoki.ZK.GoodS
public import PQZcash.Hinoki.ZK.NovelRows

@[expose] public section

/-!
# What the view leaves of a closed column of level 0

A column of level 0 is the values of the 16 lane polynomials at one position. This file bounds from
below the rank of such a column on the pads, modulo everything the opening discloses: the pins and
the later rows of `Disclosures.lean`. It is the lemma on level 0 (Lemma A) of the proposal to drop
the leaf salts (`notes/ideas.md`, § Drop the Merkle leaf salts; `notes/drop-salts-lean.md`), for
this disclosure map and any placement with cube blocks. The evaluation vectors are abstract tensor
points here; `LeafRankNovel.lean` has the novel basis.

## The argument

Take a message `b` of level 1 that is supported on the cube blocks, and a table `τ` of scalars
on the lanes of level 0. The word `τ ⊗ b` holds `τ lam • b` in lane `lam` (`outer`). The pads
reach it (`LayoutS.cubeWords_le_range_P`), and the extended weights vanish on it. Its column at a
position with value functional `ρ` is `ρ b • τ`.

Let `b` vanish at the opened positions of level 0, at the binding points and at the DEEP
points of the first round. Then every disclosed functional that does not factor through the
first fold vanishes on `τ ⊗ b`, for every `τ`. The others see only the first fold of `τ`. The
tables `τ` that the first fold kills are those with halves `x • σ` and `(1 + x) • σ`
(`spread`), for every challenge `x`, the degenerate ones too. They have half the dimension.

A binding point or DEEP point of the first round at which `b` does not vanish costs one
linear condition on `σ`: every functional of that point is, on such `τ`, a multiple of one
functional of `σ`.

## Results

* `exists_first_fold_kernel`: the statement for one level, with the weights given by how they
  read the words `τ ⊗ b`.
* `leaf_rank`: **the rank of a closed column of level 0 modulo the view** is at least
  `2 ^ (lanes₀ - 1)` minus the number of binding points and DEEP points of the first round at
  which `b` does not vanish. It holds for every linear map `A` of the words that vanishes
  where the view and the whole message of level 1 do, for all coins, and uses no public check.
  So the bound stays if all of level 1 is shown, opened or not.
* `leafColumn_comp_P_surjective`: with nothing conditioned on, the column takes every value on the
  pads.

## What is not here

A message `b` with these zeros exists when the points are few enough: that is interpolation in
the basis, in `LeafRankNovel.lean`. Nothing here is about a column of level 1, about a hash, or
about a protocol without salts.

The view is the pins and the later rows. It leaves out two kinds of published values. The hash
outputs (roots, siblings, nonces) are for the random-oracle step. The claim value `ℓ' w` is not a
row of `laterRows`: for the weights of the game, `ℓ' = D.extend ℓ`, the pads do not reach it
(`ℓ' ∘ P S = 0`), so it is a function of the data, which the probability statements fix. For
another `ℓ'` that only vanishes on the cube the statement says nothing about an observer who
knows `ℓ' w`.

The placements of `LayoutS.lean` only: S, and S′, which is the same family on the occupied
prefix of the zero-suffix layout. The weights must vanish on the cube words (`hℓ'`), which
holds for `DataLayout.extend` of such a placement (`DataLayout.extend_apply_of_mem_cubeWords`).
The seeded witness masking of the Rust, which the production keys select (at `8fd5d966`, and on the
zero-suffix layout at `9e958c4c`), puts weight on the pad words, so `hℓ'` fails there and
nothing here applies to it.
-/

namespace PQZcash.Hinoki.ZK.LeafRank

open LinearMap Module Submodule Fold Peel Level Disclosures LayoutS NovelRows

/-! ## Words of the form `τ ⊗ b` -/

section Outer

variable {B M : Type*} [Field B] [AddCommGroup M] [Module B M]

/-- The table `τ ⊗ b`: lane `lam` holds `τ lam • b`. It is linear in the scalars `τ`. -/
def outer {L : ℕ} (b : M) : Tab L B →ₗ[B] Tab L M :=
  LinearMap.pi fun lam => (LinearMap.proj lam : Tab L B →ₗ[B] B).smulRight b

/-- Lane `lam` of `τ ⊗ b` is `τ lam • b`: the form in which the lemmas below read `outer`. -/
@[simp] theorem outer_apply {L : ℕ} (b : M) (τ : Tab L B) (lam : Fin L → Fin 2) :
    outer b τ lam = τ lam • b := rfl

/-- An opened lane of `τ ⊗ b` is the scalar of that lane times the value of `b`. -/
theorem openColumn_outer {L : ℕ} (ρ : Dual B M) (lam : Fin L → Fin 2) (b : M) (τ : Tab L B) :
    openColumn ρ lam (outer b τ) = τ lam * ρ b := by
  change ρ (τ lam • b) = τ lam * ρ b
  rw [map_smul, smul_eq_mul]

/-- A tensor point reads `τ ⊗ b` as the product of its directions on `τ` and its value
functional on `b`. -/
theorem tens_outer {L : ℕ} (a : Fin L → B) (ψ : Dual B M) (b : M) (τ : Tab L B) :
    tens a ψ (outer b τ) = tens a (LinearMap.id : B →ₗ[B] B) τ * ψ b := by
  rw [tens_apply, tens_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun lam _ => ?_
  rw [outer_apply, map_smul, smul_eq_mul, LinearMap.id_apply, mul_assoc]

/-- The folds of `τ ⊗ b` are the folds of `τ`, times `b`. -/
theorem foldN_outer {L : ℕ} (x : Fin L → B) (b : M) (τ : Tab L B) :
    foldN x (outer b τ) = foldN x τ • b := by
  rw [foldN_apply, foldN_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun lam _ => ?_
  rw [outer_apply, smul_smul, smul_eq_mul]

/-- Joining two halves of the form `p e ⊗ b` gives the join of the halves, tensored with `b`.
Used by the first-fold argument (`exists_first_fold_kernel`) to move `outer b` across the split
of a table into its two halves. -/
theorem unconsTable_symm_outer {L : ℕ} (b : M) (p : Fin 2 → Tab L B) :
    (unconsTable (B := B) L).symm (fun e => outer b (p e)) =
      outer b ((unconsTable (B := B) L).symm p) := by
  funext lam
  rw [unconsTable_symm_apply, outer_apply, outer_apply, unconsTable_symm_apply]

/-- One round on `τ ⊗ b` is one round on `τ`. -/
theorem fold1_outer {L : ℕ} (x : B) (b : M) (τ : Tab (L + 1) B) :
    fold1 x (outer b τ) = outer b (fold1 x τ) := by
  funext mu
  simp only [fold1, LinearMap.comp_apply, LinearEquiv.coe_coe, foldPair_apply, unconsTable_apply,
    outer_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, smul_smul]

/-- A tensor point on a table with one nonzero half reads that half through its upper
directions. -/
theorem tens_id_symm_single {L : ℕ} (a : Fin (L + 1) → B) (e : Fin 2) (u : Tab L B) :
    tens a (LinearMap.id : B →ₗ[B] B) ((unconsTable (B := B) L).symm (Pi.single e u)) =
      ![1, a 0] e * tens (Fin.tail a) (LinearMap.id : B →ₗ[B] B) u := by
  rw [tens, bracket_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  fin_cases e <;> simp

/-- The table on one more bit with halves `x • σ` and `(1 + x) • σ`. In characteristic two
these are the tables that one round with the challenge `x` folds to zero. -/
def spread {L : ℕ} (x : B) : Tab L B →ₗ[B] Tab (L + 1) B :=
  (unconsTable (B := B) L).symm.toLinearMap ∘ₗ
    LinearMap.pi fun e : Fin 2 => (![x, 1 + x] e) • (LinearMap.id : Tab L B →ₗ[B] Tab L B)

/-- The halves of `spread x σ` are `x • σ` and `(1 + x) • σ`: the defining property of
`spread`, used by `fold1_spread` and by the reading of a tensor point on a spread table. -/
theorem unconsTable_spread {L : ℕ} (x : B) (σ : Tab L B) (e : Fin 2) :
    unconsTable (B := B) L (spread x σ) e = (![x, 1 + x] e) • σ := by
  rw [spread, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rfl

/-- **The first fold kills the spread tables**, for every challenge. -/
theorem fold1_spread [CharP B 2] {L : ℕ} (x : B) (σ : Tab L B) : fold1 x (spread x σ) = 0 := by
  rw [fold1, LinearMap.comp_apply, LinearEquiv.coe_coe, foldPair_apply, unconsTable_spread,
    unconsTable_spread]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_smul]
  rw [mul_comm x (1 + x), ← add_smul, CharTwo.add_self_eq_zero, zero_smul]

/-- The two halves of a spread table sum to the table it comes from, so `spread` is
injective. -/
theorem spread_injective [CharP B 2] {L : ℕ} (x : B) :
    Function.Injective (spread x : Tab L B →ₗ[B] Tab (L + 1) B) := by
  intro σ σ' h
  have key : ∀ s : Tab L B, unconsTable (B := B) L (spread x s) 0 +
      unconsTable (B := B) L (spread x s) 1 = s := by
    intro s
    rw [unconsTable_spread, unconsTable_spread]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← add_smul, ← add_assoc, add_comm x 1, add_assoc, CharTwo.add_self_eq_zero, add_zero,
      one_smul]
  rw [← key σ, ← key σ', h]

/-- A tensor point reads a spread table through its upper directions on `σ`. -/
theorem tens_id_spread {L : ℕ} (a : Fin (L + 1) → B) (x : B) (σ : Tab L B) :
    tens a (LinearMap.id : B →ₗ[B] B) (spread x σ) =
      (x + a 0 * (1 + x)) * tens (Fin.tail a) (LinearMap.id : B →ₗ[B] B) σ := by
  rw [tens, bracket_apply, LinearEquiv.coe_coe, unconsTable_spread, unconsTable_spread]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_smul, smul_eq_mul]
  ring

end Outer

/-! ## One level -/

section Level

variable {B M : Type*} [Field B] [AddCommGroup M] [Module B M]

/-- A DEEP value of the first round on `τ ⊗ b`: the upper directions of the point on one half
of `τ`, times its value functional on `b`. -/
theorem deepRow_outer {L : ℕ} {deep : Fin (L + 1) → ℕ} (c : Coins B M (L + 1) deep)
    (m : Fin (deep 0)) (e : Fin 2) (b : M) (τ : Tab (L + 1) B) :
    deepRow c m e (outer b τ) =
      tens (Fin.tail (c.dir 0 m)) (LinearMap.id : B →ₗ[B] B) (unconsTable (B := B) L τ e) *
        c.base 0 m b := by
  rw [← tens_outer]
  rw [deepRow, bracket_apply]
  fin_cases e <;> simp [evalPt, deepPt] <;> rfl

/-- **The first fold, for one level.** Let the weights `h` read every word `τ ⊗ b` as a
combination, over a finite set `Ep`, of tensor functionals of `τ` with directions `a i`, and
let the DEEP points of the first round outside `Ed` vanish on `b`. Then some space `T` of
tables `τ`, of dimension at least `2 ^ (L - 1) - |Ep| - |Ed|`, has every row of the level and
every fold of the level vanish on `τ ⊗ b`, and every functional of `Ep` vanish on `τ`. -/
theorem exists_first_fold_kernel [CharP B 2] {ι' : Type*} : ∀ {L : ℕ} {deep : Fin L → ℕ}
    (c : Coins B M L deep) (k₀ : Fin L) (_ : (k₀ : ℕ) = 0) (h : Dual B (Tab L M)) (b : M)
    (Ep : Finset ι') (a : ι' → Fin L → B) (w : ι' → B)
    (_ : ∀ τ : Tab L B,
      h (outer b τ) = ∑ i ∈ Ep, w i * tens (a i) (LinearMap.id : B →ₗ[B] B) τ)
    (Ed : Finset (Fin (deep k₀))) (_ : ∀ m, m ∉ Ed → c.base k₀ m b = 0),
    ∃ T : Submodule B (Tab L B), 2 ^ (L - 1) ≤ Ep.card + Ed.card + finrank B ↥T ∧
      ∀ τ ∈ T, (∀ φ ∈ foldRows c h, φ (outer b τ) = 0) ∧ foldN c.x τ = 0 ∧
        ∀ i ∈ Ep, tens (a i) (LinearMap.id : B →ₗ[B] B) τ = 0
  | 0, _, _, k₀, _, _, _, _, _, _, _, _, _ => k₀.elim0
  | L + 1, deep, c, k₀, hk₀, h, b, Ep, a, w, hh, Ed, hd => by
      obtain rfl : k₀ = 0 := Fin.ext hk₀
      -- One condition on `σ` for each member of `Ep` and of `Ed`.
      let Fn : (↥Ep ⊕ ↥Ed) → Dual B (Tab L B) := Sum.elim
        (fun i => tens (Fin.tail (a i.1)) (LinearMap.id : B →ₗ[B] B))
        (fun m => tens (Fin.tail (c.dir 0 m.1)) (LinearMap.id : B →ₗ[B] B))
      refine ⟨(ker (LinearMap.pi Fn)).map (spread (c.x 0)), ?_, ?_⟩
      · have h1 := (LinearMap.pi Fn).finrank_range_add_finrank_ker
        have h2 : finrank B ↥(range (LinearMap.pi Fn)) ≤ Ep.card + Ed.card := by
          refine (Submodule.finrank_le _).trans (le_of_eq ?_)
          rw [Module.finrank_pi, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
        have h3 : finrank B (Tab L B) = 2 ^ L := by
          rw [Module.finrank_pi, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
        have h4 : finrank B ↥((ker (LinearMap.pi Fn)).map (spread (c.x 0))) =
            finrank B ↥(ker (LinearMap.pi Fn)) :=
          (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective (spread (c.x 0))
            (spread_injective (c.x 0)) (ker (LinearMap.pi Fn)))).symm
        rw [h4, Nat.add_sub_cancel]
        omega
      · rintro _ ⟨σ, hσ, rfl⟩
        have hF : ∀ j, Fn j σ = 0 := fun j => congrFun (LinearMap.mem_ker.mp hσ) j
        have hEp : ∀ i ∈ Ep, tens (Fin.tail (a i)) (LinearMap.id : B →ₗ[B] B) σ = 0 :=
          fun i hi => hF (Sum.inl ⟨i, hi⟩)
        have hEd : ∀ m ∈ Ed, tens (Fin.tail (c.dir 0 m)) (LinearMap.id : B →ₗ[B] B) σ = 0 :=
          fun m hm => hF (Sum.inr ⟨m, hm⟩)
        -- The weights vanish on `τ' ⊗ b` when `τ'` has one nonzero half, a multiple of `σ`.
        have hz : ∀ (t : B) (e : Fin 2), h ((unconsTable (B := B) L).symm
            (Pi.single e (outer b (t • σ)))) = 0 := by
          intro t e
          have e1 : (Pi.single e (outer b (t • σ)) : Fin 2 → Tab L M) =
              fun e' => outer b ((Pi.single e (t • σ) : Fin 2 → Tab L B) e') := by
            funext e'
            by_cases he : e' = e
            · subst he
              rw [Pi.single_eq_same, Pi.single_eq_same]
            · rw [Pi.single_eq_of_ne he, Pi.single_eq_of_ne he, map_zero]
          rw [e1, unconsTable_symm_outer, hh]
          refine Finset.sum_eq_zero fun i hi => ?_
          rw [tens_id_symm_single, map_smul, hEp i hi, smul_zero, mul_zero, mul_zero]
        refine ⟨fun φ hφ => ?_, ?_, fun i hi => ?_⟩
        · rw [foldRows, List.mem_append] at hφ
          rcases hφ with hφ | hφ
          · simp only [roundRows, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
              List.mem_cons, List.not_mem_nil, or_false] at hφ
            rcases hφ with ⟨m, rfl | rfl⟩ | rfl | rfl
            · rw [deepRow_outer, unconsTable_spread, map_smul]
              by_cases hm : m ∈ Ed
              · rw [hEd m hm, smul_zero, zero_mul]
              · rw [hd m hm, mul_zero]
            · rw [deepRow_outer, unconsTable_spread, map_smul]
              by_cases hm : m ∈ Ed
              · rw [hEd m hm, smul_zero, zero_mul]
              · rw [hd m hm, mul_zero]
            · change h ((unconsTable (B := B) L).symm (Pi.single 0
                (unconsTable (B := B) L (outer b (spread (c.x 0) σ)) 0))) = 0
              have e0 : unconsTable (B := B) L (outer b (spread (c.x 0) σ)) 0 =
                  outer b (c.x 0 • σ) := by
                change outer b (unconsTable (B := B) L (spread (c.x 0) σ) 0) = _
                rw [unconsTable_spread]
                rfl
              rw [e0]
              exact hz _ 0
            · change h ((unconsTable (B := B) L).symm (Pi.single 0
                  (unconsTable (B := B) L (outer b (spread (c.x 0) σ)) 0 +
                    unconsTable (B := B) L (outer b (spread (c.x 0) σ)) 1))) +
                h ((unconsTable (B := B) L).symm (Pi.single 1
                  (unconsTable (B := B) L (outer b (spread (c.x 0) σ)) 0 +
                    unconsTable (B := B) L (outer b (spread (c.x 0) σ)) 1))) = 0
              have e0 : unconsTable (B := B) L (outer b (spread (c.x 0) σ)) 0 +
                  unconsTable (B := B) L (outer b (spread (c.x 0) σ)) 1 =
                  outer b ((c.x 0 + (1 + c.x 0)) • σ) := by
                change outer b (unconsTable (B := B) L (spread (c.x 0) σ) 0) +
                  outer b (unconsTable (B := B) L (spread (c.x 0) σ) 1) = _
                rw [unconsTable_spread, unconsTable_spread, ← map_add, ← add_smul]
                rfl
              rw [e0, hz _ 0, hz _ 1, add_zero]
          · obtain ⟨φ', -, rfl⟩ := List.mem_map.mp hφ
            rw [LinearMap.comp_apply, fold1_outer, fold1_spread, map_zero, map_zero]
        · rw [foldN_eq_comp_fold1, LinearMap.comp_apply, fold1_spread, map_zero]
        · rw [tens_id_spread, hEp i hi, mul_zero]

end Level

/-! ## The opening -/

section Opening

variable {B : Type*} [Field B] {G : Geometry}

/-- The column of level 0 at the position with value functional `ρ`: its value in every lane. An
opened column is `leafColumn (evalPt (κ.column₀ a))`. -/
def leafColumn (ρ : Dual B (Mid B G)) : Words B G →ₗ[B] (Lane₀ G → B) :=
  LinearMap.pi fun lam => openColumn ρ lam

/-- Lane `lam` of the column at `ρ` is `ρ` of lane `lam` of the word: the form in which
`leafColumn_outer` reads `leafColumn`. -/
@[simp] theorem leafColumn_apply (ρ : Dual B (Mid B G)) (v : Words B G) (lam : Lane₀ G) :
    leafColumn ρ v lam = ρ (v lam) := rfl

/-- The view of an opening: the pins and the later disclosures, as one linear map of the
words. It is the map of `Prune.coversSPruned`. -/
noncomputable abbrev view (κ : Coins B G) (ℓ' : Dual B (Words B G)) :
    Words B G →ₗ[B] (Fin G.pins → B) × (Fin G.laterCount → B) :=
  (J κ).prod (Lmap κ ℓ')

/-- A word `τ ⊗ b` with `b` supported on the cube blocks is supported on the cube blocks. -/
theorem outer_mem_cubeWords {S : Placement G} {b : Mid B G} (hb : b ∈ cubeMid S)
    (τ : Tab G.lanes₀ B) : outer b τ ∈ cubeWords S := by
  intro j j' s
  change τ j * b j' (S.blk (.inr s)) = 0
  rw [Submodule.mem_pi.mp hb j' trivial s, mul_zero]

/-- The column at `ρ` of the word `τ ⊗ b` is `ρ b • τ`. -/
theorem leafColumn_outer (ρ : Dual B (Mid B G)) (b : Mid B G) (τ : Tab G.lanes₀ B) :
    leafColumn ρ (outer b τ) = ρ b • τ := by
  funext lam
  rw [leafColumn_apply, outer_apply, map_smul, smul_eq_mul, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- **With nothing conditioned on, a column of level 0 takes every value on the pads.** It needs
one message `b` supported on the cube blocks (`LayoutS.cubeMid`) with `ρ b = 1`. No coin
enters. -/
theorem leafColumn_comp_P_surjective (S : Placement G) (ρ : Dual B (Mid B G)) (b : Mid B G)
    (hb : b ∈ cubeMid S) (hρ : ρ b = 1) : Function.Surjective (leafColumn ρ ∘ₗ P S) := by
  intro τ
  obtain ⟨p, hp⟩ := cubeWords_le_range_P S (outer_mem_cubeWords hb τ)
  refine ⟨p, ?_⟩
  rw [LinearMap.comp_apply, hp, leafColumn_outer, hρ, one_smul]

variable [CharP B 2]

/-- **The rank of a closed column of level 0 modulo the view.** Let the extended weights vanish
on the cube (`hℓ'`), and let `b` be a message of level 1 supported on the cube blocks
(`LayoutS.cubeMid`), with `ρ b = 1` at the position of the column and `0` at every opened
position of level 0 (`hrow`).
Let `A` be any linear map of the words that vanishes where the view and the message of level 1
both do (`hA`). Then the column has rank at least `2 ^ (lanes₀ - 1)` on the pads that `A` does not
see, minus the number of binding points and of DEEP points of the first round at which `b`
does not vanish. The coins are arbitrary and no public check is used. -/
theorem leaf_rank [DecidableEq B] (S : Placement G) (κ : Coins B G) (ℓ' : Dual B (Words B G))
    (hℓ' : ∀ v ∈ cubeWords S, ℓ' v = 0) (k₀ : Fin G.lanes₀) (hk₀ : (k₀ : ℕ) = 0)
    (ρ : Dual B (Mid B G)) (b : Mid B G) (hb : b ∈ cubeMid S) (hρ : ρ b = 1)
    (hrow : ∀ a, evalPt (κ.column₀ a) b = 0) {O : Type*} [AddCommGroup O] [Module B O]
    (A : Words B G →ₗ[B] O) (hA : ker (view κ ℓ') ⊓ ker (fold₀ κ) ≤ ker A) :
    2 ^ (G.lanes₀ - 1) ≤
      (Finset.univ.filter fun i => evalPt (κ.pinMid i) b ≠ 0).card +
        (Finset.univ.filter fun m => evalPt (κ.mid₀ k₀ m) b ≠ 0).card +
        finrank B ↥((ker (A ∘ₗ P S)).map (leafColumn ρ ∘ₗ P S)) := by
  obtain ⟨T, hdim, hT⟩ := exists_first_fold_kernel (level₀ κ) k₀ hk₀ (weight₀ κ ℓ') b
    (Finset.univ.filter fun i => evalPt (κ.pinMid i) b ≠ 0) κ.pinDir
    (fun i => κ.pinCoeff i * evalPt (κ.pinMid i) b)
    (fun τ => by
      rw [weight₀, LinearMap.add_apply, LinearMap.smul_apply,
        hℓ' _ (outer_mem_cubeWords hb τ), smul_zero, zero_add, LinearMap.sum_apply,
        Finset.sum_filter_of_ne]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [LinearMap.smul_apply, pinRow, tens_outer, smul_eq_mul]
        ring
      · intro i _ hi h0
        rw [h0, mul_zero, zero_mul] at hi
        exact hi rfl)
    (Finset.univ.filter fun m => evalPt (κ.mid₀ k₀ m) b ≠ 0)
    (fun m hm => by
      have := Finset.mem_filter.not.mp hm
      change evalPt (κ.mid₀ k₀ m) b = 0
      simpa using this)
  have hle : T ≤ (ker (A ∘ₗ P S)).map (leafColumn ρ ∘ₗ P S) := by
    intro τ hτ
    obtain ⟨hrows, hfold, hpins⟩ := hT τ hτ
    obtain ⟨p, hp⟩ := cubeWords_le_range_P S (outer_mem_cubeWords hb τ)
    have hfold₀ : fold₀ κ (outer b τ) = 0 := by
      change foldN κ.x₀ (outer b τ) = 0
      rw [foldN_outer]
      change foldN (level₀ κ).x τ • b = 0
      rw [hfold, zero_smul]
    have hlater : ∀ φ ∈ laterRows κ ℓ', φ (outer b τ) = 0 := by
      intro φ hφ
      rcases (mem_laterRows κ ℓ').mp hφ with h | h | h | h | h | h
      · exact hrows φ h
      · obtain ⟨i, -, rfl⟩ := List.mem_map.mp h
        rw [LinearMap.comp_apply, hfold₀, map_zero]
      · obtain ⟨a, -, h⟩ := List.mem_flatMap.mp h
        obtain ⟨lam, -, rfl⟩ := List.mem_map.mp h
        rw [openColumn_outer, hrow a, mul_zero]
      · obtain ⟨φ', -, rfl⟩ := List.mem_map.mp h
        rw [LinearMap.comp_apply, hfold₀, map_zero]
      · obtain ⟨i, -, rfl⟩ := List.mem_map.mp h
        rw [LinearMap.comp_apply, LinearMap.comp_apply, hfold₀, map_zero, map_zero]
      · obtain ⟨a, -, h⟩ := List.mem_flatMap.mp h
        obtain ⟨lam, -, rfl⟩ := List.mem_map.mp h
        rw [LinearMap.comp_apply, hfold₀, map_zero]
    have hview : view κ ℓ' (outer b τ) = 0 := by
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · change pinRow κ i (outer b τ) = 0
        rw [pinRow, tens_outer]
        by_cases hi : evalPt (κ.pinMid i) b = 0
        · rw [hi, mul_zero]
        · rw [hpins i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩), zero_mul]
      · exact hlater _ (List.get_mem _ _)
    refine ⟨p, ?_, ?_⟩
    · rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, hp]
      exact hA ⟨LinearMap.mem_ker.mpr hview, LinearMap.mem_ker.mpr hfold₀⟩
    · rw [LinearMap.comp_apply, hp, leafColumn_outer, hρ, one_smul]
  exact hdim.trans (Nat.add_le_add_left (Submodule.finrank_mono hle) _)

end Opening

end PQZcash.Hinoki.ZK.LeafRank
