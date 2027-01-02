module

public import PQZcash.Hinoki.ZK.Level

@[expose] public section

/-!
# Level 0 of the opening: the coefficients are forced onto the claim

At level 0 the pads reach a cube of words on which the extended query weights vanish. There the
weights of every round are a combination of the batched evaluation vectors, so the public
predicate `Level.Good` fails and `Level.level_peel` does not apply. This file proves the
replacement: the note's Lemma L and its peeling (notes/coverage.md, section 4.3), for one level
with values in any module.

## Setting

The weights before a round are `lam + ∑ q, wt q • evalPt (pt q)`. Here `lam` vanishes on the
cube, and the `pt q` are the batched evaluation vectors, held in a `Batch`. A disclosed
functional of the round is a combination of the rows of `rows`: the opened lanes, the DEEP
values and the two sumcheck coefficients, with scalars `α` and `β`. The note writes
`(α, β) = c (1 / x, 1 + x) + s (0, 1)`. The claim update is the case `s = 0`, and `ε` is the
scalar left on the weights of the round. The note's `e_t` is `ε` times the batching scalar.

## What is proved

* `chain`: under `Nonzero`, `DeltaNonzero` and `Indep`, a combination of the rows and of the
  batched vectors that vanishes on the cube tables that fold to zero has scalars `ε`, `s` at
  each round that solve the linear system `Link`. If the solution is zero after the first `ε`,
  the functional is a multiple of `lam` plus a functional of the folded table in `Out`.
* `forced`: so under `Rigid`, which says that `Link` has no other solution, every such
  functional has that form.
* `rigid_of_linkDet`: `Rigid` follows from `LinkDet`, the note's rank conditions: a nonzero
  `3 × 3` determinant at the last round and a nonzero `2 × 2` determinant at each round between
  the second and the last. `link_mul_wt_sub` is the closed form of the first `2 × 2` one.

The predicates are public and free of `lam`. `Nonzero` is part of the note's H0, `DeltaNonzero`
is H1 for the rounds of this level, `Indep` is H2 and `Rigid` is H3.
-/

namespace PQZcash.Hinoki.ZK.Level0

open LinearMap Module Submodule Fold Peel Level

/-! ## Halves and coefficient rows of brackets -/

section Rows

variable {B M : Type*} [Field B] [AddCommGroup M] [Module B M] {L : ℕ}

/-- `halves` is additive. With `halves_smul` and `halves_sum` it splits the weights
`lam + st.weight` in `stepWeight_eq`. -/
theorem halves_add (h h' : Dual B (Tab (L + 1) M)) : halves (h + h') = halves h + halves h' :=
  rfl

/-- `halves` commutes with scalars; see `halves_add`. -/
theorem halves_smul (a : B) (h : Dual B (Tab (L + 1) M)) : halves (a • h) = a • halves h :=
  rfl

/-- The halves of `[g; ψ]` are `g 0 • ψ` and `g 1 • ψ`. -/
theorem halves_bracket (g : Fin 2 → B) (ψ : Dual B (Tab L M)) :
    halves (bracket (unconsTable L).toLinearMap g ψ) = pairTensor g ψ := by
  funext b
  refine LinearMap.ext fun u => ?_
  simp only [halves, LinearMap.comp_apply, LinearEquiv.coe_coe, bracket_apply,
    LinearEquiv.apply_symm_apply, LinearMap.coe_single, pairTensor_apply, LinearMap.smul_apply,
    smul_eq_mul]
  fin_cases b <;> simp

/-- The first sumcheck coefficient is additive in the weights. `chain` uses the four lemmas on
sums and scalars of `coeffRow0` and `coeffRow2` to compute the coefficients of
`lam + st.weight` one batched vector at a time. -/
theorem coeffRow0_add (h h' : Dual B (Tab (L + 1) M)) :
    coeffRow0 (h + h') = coeffRow0 h + coeffRow0 h' := rfl

/-- The first sumcheck coefficient commutes with scalars; see `coeffRow0_add`. -/
theorem coeffRow0_smul (a : B) (h : Dual B (Tab (L + 1) M)) :
    coeffRow0 (a • h) = a • coeffRow0 h := rfl

/-- The second sumcheck coefficient is additive in the weights; see `coeffRow0_add`. -/
theorem coeffRow2_add (h h' : Dual B (Tab (L + 1) M)) :
    coeffRow2 (h + h') = coeffRow2 h + coeffRow2 h' := by
  refine LinearMap.ext fun v => ?_
  simp only [coeffRow2, coeffTwo, halves_add, Pi.add_apply, LinearMap.comp_apply,
    LinearMap.add_apply]
  abel

/-- The second sumcheck coefficient commutes with scalars; see `coeffRow0_add`. -/
theorem coeffRow2_smul (a : B) (h : Dual B (Tab (L + 1) M)) :
    coeffRow2 (a • h) = a • coeffRow2 h := by
  refine LinearMap.ext fun v => ?_
  simp only [coeffRow2, coeffTwo, halves_smul, Pi.smul_apply, LinearMap.comp_apply,
    LinearMap.add_apply, LinearMap.smul_apply, smul_add]

/-- The first sumcheck coefficient of a finite sum of weights is the sum of the coefficients.
Used in `chain` on the batched part `st.weight`. -/
theorem coeffRow0_sum {κ : Type*} (s : Finset κ) (h : κ → Dual B (Tab (L + 1) M)) :
    coeffRow0 (∑ q ∈ s, h q) = ∑ q ∈ s, coeffRow0 (h q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, coeffRow0_add, ih]

/-- The same as `coeffRow0_sum` for the second sumcheck coefficient. -/
theorem coeffRow2_sum {κ : Type*} (s : Finset κ) (h : κ → Dual B (Tab (L + 1) M)) :
    coeffRow2 (∑ q ∈ s, h q) = ∑ q ∈ s, coeffRow2 (h q) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      refine LinearMap.ext fun v => ?_
      simp [coeffRow2, coeffTwo, halves]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, coeffRow2_add, ih]

/-- The first coefficient for weights `[g; ψ]` is `g 0 • [(1, 0); ψ]`. -/
theorem coeffRow0_bracket (g : Fin 2 → B) (ψ : Dual B (Tab L M)) :
    coeffRow0 (bracket (unconsTable L).toLinearMap g ψ) =
      g 0 • bracket (unconsTable L).toLinearMap ![1, 0] ψ := by
  rw [coeffRow0, halves_bracket, coeffZero_pairTensor]
  rfl

/-- The second coefficient for weights `[g; ψ]` is `(g 0 + g 1) • [(1, 1); ψ]`. -/
theorem coeffRow2_bracket (g : Fin 2 → B) (ψ : Dual B (Tab L M)) :
    coeffRow2 (bracket (unconsTable L).toLinearMap g ψ) =
      (g 0 + g 1) • bracket (unconsTable L).toLinearMap ![1, 1] ψ := by
  rw [coeffRow2, halves_bracket, coeffTwo_pairTensor]
  rfl

/-- The halves of a finite sum are the sums of the halves. `stepWeight_eq` folds the batched
weights one vector at a time with it. -/
theorem halves_sum {κ : Type*} (s : Finset κ) (h : κ → Dual B (Tab (L + 1) M)) :
    halves (∑ q ∈ s, h q) = ∑ q ∈ s, halves (h q) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      funext b
      exact LinearMap.zero_comp _
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, halves_add, ih]

/-- Precomposing a finite sum of functionals with a linear map is the sum of the
precompositions. A general fact, used in `chain` to treat a precomposed sum term by term. -/
theorem sum_comp {κ V V' : Type*} [AddCommGroup V] [Module B V] [AddCommGroup V'] [Module B V']
    (s : Finset κ) (f : κ → Dual B V') (g : V →ₗ[B] V') :
    (∑ i ∈ s, f i) ∘ₗ g = ∑ i ∈ s, f i ∘ₗ g :=
  LinearMap.ext fun v => by simp only [LinearMap.comp_apply, LinearMap.sum_apply]

/-- The sumcheck round for the weights `lam`: the folded weights on the folded table are the
first coefficient plus `x` times the weights and `x (1 + x)` times the second coefficient. -/
theorem foldPair_halves_comp_fold1 [CharP B 2] (x : B) (lam : Dual B (Tab (L + 1) M)) :
    foldPair x (halves lam) ∘ₗ fold1 x =
      coeffRow0 lam + x • (lam + (1 + x) • coeffRow2 lam) := by
  rw [fold1, ← LinearMap.comp_assoc, sumcheck_round_dual, LinearMap.add_comp,
    LinearMap.smul_comp, LinearMap.add_comp, LinearMap.smul_comp, pairing_halves]
  rfl

/-- A combination of brackets over a finite family of upper functionals is a sum of one bracket
per upper functional. -/
theorem exists_sum_bracket {V κ : Type*} [AddCommGroup V] [Module B V] [Fintype κ]
    (F : V →ₗ[B] (Fin 2 → M)) (up : κ → Dual B M) {φ : Dual B V}
    (hφ : φ ∈ span B (Set.range fun p : κ × (Fin 2 → B) => bracket F p.2 (up p.1))) :
    ∃ g : κ → Fin 2 → B, φ = ∑ i, bracket F (g i) (up i) := by
  classical
  induction hφ using Submodule.span_induction with
  | mem φ hφ =>
      obtain ⟨⟨i, g⟩, rfl⟩ := hφ
      exact ⟨Pi.single i g, (sum_bracket_single F up i g).symm⟩
  | zero => exact ⟨0, by simp⟩
  | add φ₁ φ₂ _ _ ih₁ ih₂ =>
      obtain ⟨g₁, rfl⟩ := ih₁
      obtain ⟨g₂, rfl⟩ := ih₂
      exact ⟨g₁ + g₂, by simp only [Pi.add_apply, bracket_add_left, Finset.sum_add_distrib]⟩
  | smul a φ _ ih =>
      obtain ⟨g, rfl⟩ := ih
      exact ⟨a • g, by simp only [Pi.smul_apply, bracket_smul_left, Finset.smul_sum]⟩

end Rows

/-! ## The cube -/

section Cube

variable {B M : Type*} [Field B] [AddCommGroup M] [Module B M] {L : ℕ} (N : Submodule B M)

/-- Each half of a table with entries in `N` has entries in `N`. Used to show that the
coefficient rows of a functional that vanishes on the cube vanish there too. -/
theorem uncons_mem_cube {v : Tab (L + 1) M} (hv : v ∈ cube N (L + 1)) (b : Fin 2) :
    unconsTable (B := B) L v b ∈ cube N L :=
  Submodule.mem_pi.mpr fun mu _ => Submodule.mem_pi.mp hv (Fin.cons b mu) trivial

/-- A table assembled from two halves with entries in `N` has entries in `N`; the converse of
`uncons_mem_cube`. -/
theorem unconsSymm_mem_cube {p : Fin 2 → Tab L M} (hp : ∀ b, p b ∈ cube N L) :
    (unconsTable (B := B) L).symm p ∈ cube N (L + 1) := by
  refine Submodule.mem_pi.mpr fun lam _ => ?_
  rw [unconsTable_symm_apply]
  exact Submodule.mem_pi.mp (hp (lam 0)) _ trivial

/-- The halves of a functional that vanishes on the cube vanish on the cube. -/
theorem halves_mem_annihilator {lam : Dual B (Tab (L + 1) M)}
    (h : lam ∈ (cube N (L + 1)).dualAnnihilator) (b : Fin 2) :
    halves lam b ∈ (cube N L).dualAnnihilator := by
  refine (mem_dualAnnihilator _).mpr fun u hu => ?_
  refine (mem_dualAnnihilator _).mp h _ (unconsSymm_mem_cube N fun b' => ?_)
  by_cases e : b' = b
  · subst e
    simpa using hu
  · simp [LinearMap.coe_single, Pi.single_eq_of_ne e]

/-- The first sumcheck coefficient of a functional that vanishes on the cube vanishes on the
cube. `chain` needs it because the part `lam` of the weights vanishes on the cube. -/
theorem coeffRow0_mem_annihilator {lam : Dual B (Tab (L + 1) M)}
    (h : lam ∈ (cube N (L + 1)).dualAnnihilator) :
    coeffRow0 lam ∈ (cube N (L + 1)).dualAnnihilator :=
  (mem_dualAnnihilator _).mpr fun _ hv =>
    (mem_dualAnnihilator _).mp (halves_mem_annihilator N h 0) _ (uncons_mem_cube N hv 0)

/-- The same as `coeffRow0_mem_annihilator` for the second sumcheck coefficient. -/
theorem coeffRow2_mem_annihilator {lam : Dual B (Tab (L + 1) M)}
    (h : lam ∈ (cube N (L + 1)).dualAnnihilator) :
    coeffRow2 lam ∈ (cube N (L + 1)).dualAnnihilator :=
  (mem_dualAnnihilator _).mpr fun _ hv =>
    (mem_dualAnnihilator _).mp (add_mem (halves_mem_annihilator N h 0)
      (halves_mem_annihilator N h 1)) _ (add_mem (uncons_mem_cube N hv 0) (uncons_mem_cube N hv 1))

/-- Folding the halves of a functional that vanishes on the cube gives a functional that
vanishes on the cube of the folded table. So the part `lam` of the weights keeps vanishing on
the cube from round to round in `chain`. -/
theorem foldPair_halves_mem_annihilator {lam : Dual B (Tab (L + 1) M)}
    (h : lam ∈ (cube N (L + 1)).dualAnnihilator) (x : B) :
    foldPair x (halves lam) ∈ (cube N L).dualAnnihilator := by
  rw [foldPair_apply]
  exact add_mem (smul_mem _ _ (halves_mem_annihilator N h 0))
    (smul_mem _ _ (halves_mem_annihilator N h 1))

end Cube

variable {B M ι : Type*} [Field B] [AddCommGroup M] [Module B M]

/-! ## The batched vectors, the rows and the public predicates -/

/-- The evaluation vectors batched into the weights before a round. `pt q` is the vector as a
tensor point and `wt q` its scalar in the weights. A vector is `fresh` in the round after its
values were disclosed, when its scalar in a disclosed functional is still free. Later that
scalar is `link q` times the scalar `s` of the round before. -/
structure Batch (B M : Type*) [Field B] [AddCommGroup M] [Module B M] (L : ℕ) where
  /-- The index of the batched vectors. -/
  Q : Type
  [fintype : Fintype Q]
  /-- Each batched vector, as a tensor point. -/
  pt : Q → Point B M L
  /-- The scalar of each vector in the weights. -/
  wt : Q → B
  /-- The scalar of each vector in a disclosed functional, per unit of the last round's `s`. -/
  link : Q → B
  /-- The vectors whose values were disclosed in the last round. -/
  fresh : Q → Prop

attribute [instance] Batch.fintype

namespace Batch

variable {L : ℕ}

/-- The part of the weights that the batched vectors make up. -/
def weight (st : Batch B M L) : Dual B (Tab L M) := ∑ q, st.wt q • evalPt (st.pt q)

/-- The batched vectors after a round. An old vector loses its lowest bit, its scalar in the
weights is multiplied by the batching scalar and by the note's `θ`, and its `link` is
`wt * (1 + a)² / δ` for its direction `a` on the folded bit. The DEEP points of the round are
added, fresh. -/
def next {deep : Fin (L + 1) → ℕ} (c : Coins B M (L + 1) deep) (st : Batch B M (L + 1)) :
    Batch B M L where
  Q := st.Q ⊕ Fin (deep 0)
  pt := Sum.elim (fun q => tailPt (st.pt q)) (deepPt c)
  wt := Sum.elim (fun q => c.scale 0 * theta (c.x 0) ((st.pt q).1 0) * st.wt q) (c.coeff 0)
  link := Sum.elim
    (fun q => st.wt q * (1 + (st.pt q).1 0) ^ 2 / delta (c.x 0) ((st.pt q).1 0)) fun _ => 0
  fresh := Sum.elim (fun _ => False) fun _ => True

/-- A sum over the batched vectors after a round splits into the old vectors and the new DEEP
points. -/
theorem sum_next {X : Type*} [AddCommMonoid X] {deep : Fin (L + 1) → ℕ}
    (c : Coins B M (L + 1) deep) (st : Batch B M (L + 1)) (f : (st.next c).Q → X) :
    ∑ q, f q = ∑ q : st.Q, f (Sum.inl q) + ∑ m : Fin (deep 0), f (Sum.inr m) :=
  Fintype.sum_sum_type f

/-- The batched weights after a round: each old vector, with its lowest bit dropped and its
scalar multiplied by the batching scalar and `θ`, plus the DEEP points of the round with their
scalars. The batched half of `stepWeight_eq`. -/
theorem weight_next {deep : Fin (L + 1) → ℕ} (c : Coins B M (L + 1) deep)
    (st : Batch B M (L + 1)) :
    (st.next c).weight =
      ∑ q, (c.scale 0 * theta (c.x 0) ((st.pt q).1 0) * st.wt q) • evalPt (tailPt (st.pt q)) +
        ∑ m, c.coeff 0 m • evalPt (deepPt c m) :=
  sum_next c st _

end Batch

/-- The weights after a round, split as before the round: the part that vanishes on the cube is
folded and scaled, and the batched vectors are those of `Batch.next`. -/
theorem stepWeight_eq {L : ℕ} {deep : Fin (L + 1) → ℕ} (c : Coins B M (L + 1) deep)
    (st : Batch B M (L + 1)) (lam : Dual B (Tab (L + 1) M)) :
    stepWeight c (lam + st.weight) =
      c.scale 0 • foldPair (c.x 0) (halves lam) + (st.next c).weight := by
  have h : foldPair (c.x 0) (halves st.weight) =
      ∑ q, (theta (c.x 0) ((st.pt q).1 0) * st.wt q) • evalPt (tailPt (st.pt q)) := by
    rw [Batch.weight, halves_sum, map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [halves_smul, map_smul, evalPt_eq_bracket, halves_bracket, foldPair_evalPair, smul_smul,
      mul_comm]
  rw [stepWeight, halves_add, map_add, smul_add, Batch.weight_next, h, Finset.smul_sum, add_assoc]
  simp only [smul_smul, mul_assoc]

/-- The span of what the rounds of a level disclose and of the opened lanes of the columns `ρ`,
for weights `h`. Unlike `Level.Gen` it holds neither the weights nor the evaluation vectors. -/
def rows (ρ : ι → Dual B M) {L : ℕ} {deep : Fin L → ℕ} (c : Coins B M L deep)
    (h : Dual B (Tab L M)) : Submodule B (Dual B (Tab L M)) :=
  span B ({φ | φ ∈ foldRows c h} ∪
    Set.range fun p : ι × (Fin L → Fin 2) => openColumn (ρ p.1) p.2)

/-- The fold challenges and the scalars that multiply the weights are nonzero. Part of the
note's H0. -/
def Nonzero {L : ℕ} {deep : Fin L → ℕ} (c : Coins B M L deep) : Prop :=
  ∀ k, c.x k ≠ 0 ∧ c.scale k ≠ 0

/-- No batched vector has the fold direction on a bit folded after it was batched: `δ ≠ 0` at
every round. The note's H1 for the rounds of this level. -/
def DeltaNonzero : {L : ℕ} → {deep : Fin L → ℕ} → Coins B M L deep → Batch B M L → Prop
  | 0, _, _, _ => True
  | _ + 1, _, c, st =>
      (∀ q, delta (c.x 0) ((st.pt q).1 0) ≠ 0) ∧ DeltaNonzero c.tail (st.next c)

/-- At every round the distinct upper functionals of the opened lanes and of the DEEP points,
and the upper functionals of all batched vectors, are linearly independent on the tables with
entries in `N`. The note's H2. Equal upper functionals of opened lanes or of DEEP points of one
round count once. Those of the batched vectors must be distinct. -/
def Indep (N : Submodule B M) (ρ : ι → Dual B M) : {L : ℕ} → {deep : Fin L → ℕ} →
    Coins B M L deep → Batch B M L → Prop
  | 0, _, _, _ => True
  | L + 1, _, c, st =>
      LinearIndependent B (fun i : ↥(pairUppers ρ c) ⊕ st.Q =>
        (Sum.elim (fun ψ : ↥(pairUppers ρ c) => (ψ : Dual B (Tab L M)))
          (fun q => evalPt (tailPt (st.pt q))) i).domRestrict (cube N L)) ∧
        Indep N ρ c.tail (st.next c)

/-- The linear system on the scalars `ε t` and `s t` of the rounds: one equation per round and
per batched vector that is not fresh,
`(s' * link + ε * wt) * δ + s * wt * (1 + a) = 0`, with `s'` the `s` of the round before. This
is the display of the note's Lemma L multiplied by `δ`. -/
def Link : {L : ℕ} → {deep : Fin L → ℕ} → Coins B M L deep → Batch B M L → B →
    (Fin L → B) → (Fin L → B) → Prop
  | 0, _, _, _, _, _, _ => True
  | _ + 1, _, c, st, sprev, ε, s =>
      (∀ q, ¬ st.fresh q →
        (sprev * st.link q + ε 0 * st.wt q) * delta (c.x 0) ((st.pt q).1 0) +
          s 0 * st.wt q * (1 + (st.pt q).1 0) = 0) ∧
        Link c.tail (st.next c) (s 0) (Fin.tail ε) (Fin.tail s)

/-- The system `Link` has no solution besides the claim update: every `s t` is zero, and every
`ε t` after the first. The note's H3, as a rank condition. -/
def Rigid {L : ℕ} {deep : Fin L → ℕ} (c : Coins B M L deep) (st : Batch B M L) : Prop :=
  ∀ ε s : Fin L → B, Link c st 0 ε s → (∀ t, s t = 0) ∧ ∀ t : Fin L, (t : ℕ) ≠ 0 → ε t = 0

/-- The functionals of the folded table that are left after the level: the weights after the
level `hEnd`, the columns `ρ`, and the vectors that are fresh after the last round. -/
def Out (ρ : ι → Dual B M) (hEnd : Dual B M) : {L : ℕ} → {deep : Fin L → ℕ} →
    Coins B M L deep → Batch B M L → Submodule B (Dual B M)
  | 0, _, _, st => span B ({hEnd} ∪ Set.range ρ ∪ {ψ | ∃ q, st.fresh q ∧ ψ = (st.pt q).2})
  | _ + 1, _, c, st => Out ρ hEnd c.tail (st.next c)

/-- The first entry of a vector of scalars, and `0` for the empty vector. -/
def head : {L : ℕ} → (Fin L → B) → B
  | 0, _ => 0
  | _ + 1, ε => ε 0

/-- If every entry of `ε` after the first is zero, the first entry of its tail is zero. Used in
`chain` to pass the hypothesis on `ε` from a level to its later rounds. -/
theorem head_tail_eq_zero : ∀ {L : ℕ} (ε : Fin (L + 1) → B),
    (∀ t : Fin (L + 1), (t : ℕ) ≠ 0 → ε t = 0) → head (Fin.tail ε) = 0
  | 0, _, _ => rfl
  | _ + 1, ε, h => h 1 (by simp)

/-- A combination of the rows of a level splits into brackets over the upper functionals of the
first round, its two sumcheck coefficients, and rows of the later rounds on the folded table. -/
theorem exists_round_decomp (ρ : ι → Dual B M) {L : ℕ} {deep : Fin (L + 1) → ℕ}
    (c : Coins B M (L + 1) deep) (h : Dual B (Tab (L + 1) M)) {r : Dual B (Tab (L + 1) M)}
    (hr : r ∈ rows ρ c h) :
    ∃ pr ∈ span B (Set.range fun p : ↥(pairUppers ρ c) × (Fin 2 → B) =>
        bracket (unconsTable L).toLinearMap p.2 (p.1 : Dual B (Tab L M))),
      ∃ α β : B, ∃ r' ∈ rows ρ c.tail (stepWeight c h),
        r = pr + α • coeffRow0 h + β • coeffRow2 h + r' ∘ₗ fold1 (c.x 0) := by
  set PS := span B (Set.range fun p : ↥(pairUppers ρ c) × (Fin 2 → B) =>
    bracket (unconsTable L).toLinearMap p.2 (p.1 : Dual B (Tab L M))) with hPS
  have hle : rows ρ c h ≤ PS ⊔ span B {coeffRow0 h, coeffRow2 h} ⊔
      (rows ρ c.tail (stepWeight c h)).map (fold1 (c.x 0)).dualMap := by
    refine span_le.mpr ?_
    rintro φ (hφ | ⟨⟨i, lam⟩, rfl⟩)
    · rcases List.mem_append.mp hφ with hφ | hφ
      · rcases List.mem_append.mp hφ with hφ | hφ
        · obtain ⟨m, -, hm⟩ := List.mem_flatMap.mp hφ
          have hb : ∃ b, φ = deepRow c m b := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
          obtain ⟨b, rfl⟩ := hb
          exact mem_sup_left (mem_sup_left (subset_span
            ⟨(⟨evalPt (deepPt c m), Or.inr ⟨m, rfl⟩⟩, Pi.single b 1), rfl⟩))
        · refine mem_sup_left (mem_sup_right (subset_span ?_))
          simpa using hφ
      · obtain ⟨φ', hφ', rfl⟩ := List.mem_map.mp hφ
        exact mem_sup_right (mem_map_of_mem (subset_span (Or.inl hφ')))
    · refine mem_sup_left (mem_sup_left (subset_span
        ⟨(⟨openColumn (ρ i) (Fin.tail lam), Or.inl ⟨(i, Fin.tail lam), rfl⟩⟩, Pi.single (lam 0) 1),
          ?_⟩))
      change bracket _ _ (openColumn (ρ i) (Fin.tail lam)) = _
      rw [← openColumn_cons, Fin.cons_self_tail]
  obtain ⟨u, hu, w, hw, rfl⟩ := mem_sup.mp (hle hr)
  obtain ⟨pr, hpr, cc, hcc, rfl⟩ := mem_sup.mp hu
  obtain ⟨α, β, rfl⟩ := mem_span_pair.mp hcc
  obtain ⟨r', hr', rfl⟩ := hw
  exact ⟨pr, hpr, α, β, r', hr', by rw [← add_assoc pr]; rfl⟩

/-! ## The chain of rounds -/

/-- **The rounds of level 0, one after the other (the note's Lemma L).** Take a combination
of the weights `lam + st.weight`, of the batched vectors and of the rows of the level that
vanishes on the tables with entries in `N` that fold to zero. Under `Nonzero`, `DeltaNonzero`
and `Indep` there are scalars `ε t`, `s t` that solve `Link`. If `s` vanishes, and `ε` after its
first entry, the functional is `ε 0 • lam` plus a functional in `Out` of the folded table.

The scalars of the batched vectors that are not fresh must be `sprev * link`, which is what the
round before leaves. Stepped through in the body. -/
theorem chain [CharP B 2] [Finite ι] (N : Submodule B M) (ρ : ι → Dual B M) :
    ∀ {L : ℕ} {deep : Fin L → ℕ} (c : Coins B M L deep) (st : Batch B M L)
      (lam : Dual B (Tab L M)), lam ∈ (cube N L).dualAnnihilator → Nonzero c →
      DeltaNonzero c st → Indep N ρ c st →
      ∀ (sprev η : B) (σ : st.Q → B), (∀ q, ¬ st.fresh q → σ q = sprev * st.link q) →
      ∀ r ∈ rows ρ c (lam + st.weight),
        η • (lam + st.weight) + ∑ q, σ q • evalPt (st.pt q) + r ∈
          (cube N L ⊓ ker (foldN c.x)).dualAnnihilator →
        ∃ ε s : Fin L → B, Link c st sprev ε s ∧
          (sprev = 0 → (∀ t, s t = 0) → (∀ t : Fin L, (t : ℕ) ≠ 0 → ε t = 0) →
            ∃ ψ ∈ Out ρ (endWeight c (lam + st.weight)) c st,
              η • (lam + st.weight) + ∑ q, σ q • evalPt (st.pt q) + r =
                head ε • lam + ψ ∘ₗ foldN c.x)
  | 0, _, c, st, lam, _, _, _, _, sprev, η, σ, hσ, r, hr, _ => by
      refine ⟨fun t => t.elim0, fun t => t.elim0, trivial, fun h0 _ _ => ?_⟩
      set Φ := η • (lam + st.weight) + ∑ q, σ q • evalPt (st.pt q) + r with hΦ
      have hback : (Φ ∘ₗ (tab0 (B := B)).symm.toLinearMap) ∘ₗ foldN c.x = Φ := by
        rw [foldN_eq_tab0]
        exact LinearMap.ext fun v => congrArg Φ ((tab0 (B := B)).symm_apply_apply v)
      refine ⟨Φ ∘ₗ (tab0 (B := B)).symm.toLinearMap, ?_, ?_⟩
      · rw [hΦ, LinearMap.add_comp, LinearMap.add_comp, LinearMap.smul_comp]
        refine add_mem (add_mem (smul_mem _ _ (subset_span (Or.inl (Or.inl rfl)))) ?_) ?_
        · rw [sum_comp]
          refine sum_mem fun q _ => ?_
          rw [LinearMap.smul_comp]
          by_cases hq : st.fresh q
          · refine smul_mem _ _ (subset_span (Or.inr ⟨q, hq, ?_⟩))
            exact LinearMap.ext fun u => congrArg (st.pt q).2 ((tab0 (B := B)).apply_symm_apply u)
          · rw [hσ q hq, h0, zero_mul, zero_smul]
            exact zero_mem _
        · have h1 := Submodule.mem_map_of_mem
            (f := ((tab0 (B := B) (M := M)).symm.toLinearMap).dualMap) hr
          rw [rows, Submodule.map_span] at h1
          refine span_mono ?_ h1
          rintro _ ⟨φ, hφ | ⟨⟨i, lam'⟩, rfl⟩, rfl⟩
          · exact absurd hφ (by simp [foldRows])
          · exact Or.inl (Or.inr ⟨i, rfl⟩)
      · rw [hback]
        simp [head]
  | L + 1, deep, c, st, lam, hlam, hnz, hδ, hind, sprev, η, σ, hσ, r, hr, hann => by
      classical
      obtain ⟨hδ0, hδ'⟩ := hδ
      obtain ⟨hind0, hind'⟩ := hind
      have hx : c.x 0 ≠ 0 := (hnz 0).1
      have hg : c.scale 0 ≠ 0 := (hnz 0).2
      have h2 := CharTwo.two_eq_zero (R := B)
      have : Finite ↥(pairUppers ρ c) :=
        ((Set.finite_range _).union (Set.finite_range _)).to_subtype
      cases nonempty_fintype ↥(pairUppers ρ c)
      obtain ⟨pr, hpr, α, β, r', hr', rfl⟩ := exists_round_decomp ρ c _ hr
      obtain ⟨gU, rfl⟩ := exists_sum_bracket (B := B) (V := Tab (L + 1) M) (M := Tab L M)
        (unconsTable (B := B) (M := M) L).toLinearMap
        (fun ψ : ↥(pairUppers ρ c) => (ψ : Dual B (Tab L M))) hpr
      -- The coefficient pair on the upper functional of each batched vector.
      let gQ : st.Q → Fin 2 → B := fun q =>
        (σ q + η * st.wt q) • ![1, (st.pt q).1 0] + (α * st.wt q) • ![1, 0] +
          (β * st.wt q * (1 + (st.pt q).1 0)) • ![1, 1]
      -- The part of the round that vanishes on the cube.
      have hΛann : η • lam + α • coeffRow0 lam + β • coeffRow2 lam ∈
          (cube N (L + 1)).dualAnnihilator :=
        add_mem (add_mem (smul_mem _ _ hlam) (smul_mem _ _ (coeffRow0_mem_annihilator N hlam)))
          (smul_mem _ _ (coeffRow2_mem_annihilator N hlam))
      -- The functional as brackets over the upper functionals.
      have hW : st.weight = ∑ q, st.wt q •
          bracket (unconsTable L).toLinearMap ![1, (st.pt q).1 0] (evalPt (tailPt (st.pt q))) :=
        rfl
      have hc0 : coeffRow0 (lam + st.weight) = coeffRow0 lam + ∑ q, st.wt q •
          bracket (unconsTable L).toLinearMap ![1, 0] (evalPt (tailPt (st.pt q))) := by
        rw [coeffRow0_add, hW, coeffRow0_sum]
        congr 1
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [coeffRow0_smul, coeffRow0_bracket]
        simp
      have hc2 : coeffRow2 (lam + st.weight) = coeffRow2 lam + ∑ q, (st.wt q *
          (1 + (st.pt q).1 0)) •
            bracket (unconsTable L).toLinearMap ![1, 1] (evalPt (tailPt (st.pt q))) := by
        rw [coeffRow2_add, hW, coeffRow2_sum]
        congr 1
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [coeffRow2_smul, coeffRow2_bracket, smul_smul]
        simp
      have hΦ : η • (lam + st.weight) + ∑ q, σ q • evalPt (st.pt q) +
          (∑ ψ : ↥(pairUppers ρ c), bracket (unconsTable L).toLinearMap (gU ψ) ψ.val +
            α • coeffRow0 (lam + st.weight) + β • coeffRow2 (lam + st.weight) +
            r' ∘ₗ fold1 (c.x 0)) =
          (η • lam + α • coeffRow0 lam + β • coeffRow2 lam) +
            (∑ ψ : ↥(pairUppers ρ c), bracket (unconsTable L).toLinearMap (gU ψ) ψ.val +
              ∑ q, bracket (unconsTable L).toLinearMap (gQ q) (evalPt (tailPt (st.pt q)))) +
            r' ∘ₗ fold1 (c.x 0) := by
        have hq : ∀ q, bracket (unconsTable L).toLinearMap (gQ q) (evalPt (tailPt (st.pt q))) =
            η • (st.wt q • bracket (unconsTable L).toLinearMap ![1, (st.pt q).1 0]
              (evalPt (tailPt (st.pt q)))) + σ q • evalPt (st.pt q) +
            α • (st.wt q • bracket (unconsTable L).toLinearMap ![1, 0]
              (evalPt (tailPt (st.pt q)))) +
            β • ((st.wt q * (1 + (st.pt q).1 0)) • bracket (unconsTable L).toLinearMap ![1, 1]
              (evalPt (tailPt (st.pt q)))) := by
          intro q
          simp only [gQ, bracket_add_left, bracket_smul_left, evalPt_eq_bracket]
          module
        rw [hc0, hc2, hW]
        simp only [hq, Finset.sum_add_distrib, smul_add, Finset.smul_sum]
        abel
      -- The peeling step.
      have hvan : ∀ y ∈ cube N (L + 1) ⊓ ker (fold1 (c.x 0)),
          (∑ i : ↥(pairUppers ρ c) ⊕ st.Q, bracket (unconsTable L).toLinearMap
            (Sum.elim gU gQ i) (Sum.elim (fun ψ : ↥(pairUppers ρ c) => (ψ : Dual B (Tab L M)))
              (fun q => evalPt (tailPt (st.pt q))) i)) y = 0 := by
        intro y hy
        have hy' : y ∈ cube N (L + 1) ⊓ ker (foldN c.x) := by
          refine ⟨hy.1, LinearMap.mem_ker.mpr ?_⟩
          rw [foldN_eq_comp_fold1, LinearMap.comp_apply, LinearMap.mem_ker.mp hy.2, map_zero]
        have h0 := (mem_dualAnnihilator _).mp hann y hy'
        rw [hΦ, LinearMap.add_apply, LinearMap.add_apply, LinearMap.comp_apply,
          LinearMap.mem_ker.mp hy.2, map_zero, add_zero,
          (mem_dualAnnihilator _).mp hΛann y hy.1, zero_add] at h0
        rw [Fintype.sum_sum_type]
        exact h0
      have hind1 : LinearIndependent B (fun i : ↥(pairUppers ρ c) ⊕ st.Q =>
          (Sum.elim (fun ψ : ↥(pairUppers ρ c) => (ψ : Dual B (Tab L M)))
            (fun q => evalPt (tailPt (st.pt q))) i).domRestrict
              (evenSlice (unconsTable (B := B) (M := M) L).toLinearMap
                (cube N (L + 1) ⊓ ker (fold1 (c.x 0))))) :=
        linearIndependent_domRestrict_mono (cube_le_evenSlice N hx) hind0
      have hsk := (peel_fold hx (unconsTable (B := B) (M := M) L).toLinearMap
        (cube N (L + 1) ⊓ ker (fold1 (c.x 0))) inf_le_right
        (Sum.elim (fun ψ : ↥(pairUppers ρ c) => (ψ : Dual B (Tab L M)))
          (fun q => evalPt (tailPt (st.pt q)))) hind1 (Sum.elim gU gQ)).mp hvan
      have hskU : ∀ ψ, skew (c.x 0) (gU ψ) = 0 := fun ψ => hsk (Sum.inl ψ)
      have hskQ : ∀ q, (σ q + η * st.wt q) * delta (c.x 0) ((st.pt q).1 0) +
          α * st.wt q * c.x 0 + β * st.wt q * (1 + (st.pt q).1 0) = 0 := by
        intro q
        have h1 : skew (c.x 0) (gQ q) = 0 := hsk (Sum.inr q)
        simp only [gQ, skew_add, skew_smul, skew_one_cons] at h1
        simp only [delta] at h1 ⊢
        linear_combination h1 - (c.x 0 * β * st.wt q * (1 + (st.pt q).1 0)) * h2
      -- What the opened lanes and the DEEP values leave on the folded table.
      have hbr : ∀ (g : Fin 2 → B) (ψ : Dual B (Tab L M)), skew (c.x 0) g = 0 →
          bracket (unconsTable L).toLinearMap g ψ = ((g 0 + g 1) • ψ) ∘ₗ fold1 (c.x 0) := by
        intro g ψ hg
        rw [bracket, pairDual_of_skew_eq_zero hg, LinearMap.smul_comp, LinearMap.smul_comp]
        rfl
      have hsurv : ∑ ψ : ↥(pairUppers ρ c), (gU ψ 0 + gU ψ 1) • (ψ : Dual B (Tab L M)) ∈
          rows ρ c.tail (stepWeight c (lam + st.weight)) ⊔
            span B (Set.range fun m => evalPt (deepPt c m)) := by
        refine sum_mem fun ψ _ => smul_mem _ _ ?_
        rcases ψ.property with ⟨⟨i, mu⟩, e⟩ | ⟨m, e⟩
        · exact mem_sup_left (subset_span (Or.inr ⟨(i, mu), e⟩))
        · exact mem_sup_right (subset_span ⟨m, e⟩)
      obtain ⟨r₁, hr₁, d, hd, hsum⟩ := mem_sup.mp hsurv
      obtain ⟨ν, rfl⟩ := (mem_span_range_iff_exists_fun B).mp hd
      -- The functional of the next round.
      let σ' : (st.next c).Q → B := Sum.elim
        (fun q => (σ q + η * st.wt q) * (1 + (st.pt q).1 0) + α * st.wt q -
          α * theta (c.x 0) ((st.pt q).1 0) * st.wt q)
        (fun m => ν m - α / c.scale 0 * c.coeff 0 m)
      have hstep := stepWeight_eq c st lam
      have e1 : ∑ ψ : ↥(pairUppers ρ c), bracket (unconsTable L).toLinearMap (gU ψ) ψ.val =
          (r₁ + ∑ m, ν m • evalPt (deepPt c m)) ∘ₗ fold1 (c.x 0) := by
        rw [hsum, sum_comp]
        exact Finset.sum_congr rfl fun ψ _ => hbr _ _ (hskU ψ)
      have e2 : ∑ q, bracket (unconsTable L).toLinearMap (gQ q) (evalPt (tailPt (st.pt q))) =
          (∑ q, ((σ q + η * st.wt q) * (1 + (st.pt q).1 0) + α * st.wt q) •
            evalPt (tailPt (st.pt q))) ∘ₗ fold1 (c.x 0) := by
        rw [sum_comp]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [hbr (gQ q) _ (hsk (Sum.inr q))]
        congr 2
        simp only [gQ, Pi.add_apply, Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          smul_eq_mul]
        linear_combination (β * st.wt q * (1 + (st.pt q).1 0)) * h2
      have e3 : η • lam + α • coeffRow0 lam + β • coeffRow2 lam =
          (η - α * c.x 0) • lam + (β - α * c.x 0 * (1 + c.x 0)) • coeffRow2 lam +
            (α • foldPair (c.x 0) (halves lam)) ∘ₗ fold1 (c.x 0) := by
        rw [LinearMap.smul_comp, foldPair_halves_comp_fold1]
        module
      have e4 : (α / c.scale 0) • (c.scale 0 • foldPair (c.x 0) (halves lam) +
            (st.next c).weight) + ∑ q, σ' q • evalPt ((st.next c).pt q) + (r' + r₁) =
          α • foldPair (c.x 0) (halves lam) + (r₁ + ∑ m, ν m • evalPt (deepPt c m)) +
            ∑ q, ((σ q + η * st.wt q) * (1 + (st.pt q).1 0) + α * st.wt q) •
              evalPt (tailPt (st.pt q)) + r' := by
        have hQ : (α / c.scale 0) • ∑ q, (c.scale 0 * theta (c.x 0) ((st.pt q).1 0) * st.wt q) •
              evalPt (tailPt (st.pt q)) + ∑ q, σ' (Sum.inl q) • evalPt (tailPt (st.pt q)) =
            ∑ q, ((σ q + η * st.wt q) * (1 + (st.pt q).1 0) + α * st.wt q) •
              evalPt (tailPt (st.pt q)) := by
          rw [Finset.smul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [smul_smul, ← add_smul]
          congr 1
          simp only [σ', Sum.elim_inl]
          field_simp
          ring
        have hM : (α / c.scale 0) • ∑ m, c.coeff 0 m • evalPt (deepPt c m) +
              ∑ m, σ' (Sum.inr m) • evalPt (deepPt c m) = ∑ m, ν m • evalPt (deepPt c m) := by
          rw [Finset.smul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [smul_smul, ← add_smul]
          congr 1
          simp only [σ', Sum.elim_inr]
          ring
        have hα : (α / c.scale 0) • c.scale 0 • foldPair (c.x 0) (halves lam) =
            α • foldPair (c.x 0) (halves lam) := by
          rw [smul_smul, div_mul_cancel₀ _ hg]
        rw [Batch.weight_next, Batch.sum_next, ← hQ, ← hM, smul_add, smul_add, hα]
        change _ + (_ + _) + (∑ q, σ' (Sum.inl q) • evalPt (tailPt (st.pt q)) +
          ∑ m, σ' (Sum.inr m) • evalPt (deepPt c m)) + _ = _
        abel
      have hident : η • (lam + st.weight) + ∑ q, σ q • evalPt (st.pt q) +
          (∑ ψ : ↥(pairUppers ρ c), bracket (unconsTable L).toLinearMap (gU ψ) ψ.val +
            α • coeffRow0 (lam + st.weight) + β • coeffRow2 (lam + st.weight) +
            r' ∘ₗ fold1 (c.x 0)) =
          (η - α * c.x 0) • lam + (β - α * c.x 0 * (1 + c.x 0)) • coeffRow2 lam +
            ((α / c.scale 0) • (c.scale 0 • foldPair (c.x 0) (halves lam) +
              (st.next c).weight) + ∑ q, σ' q • evalPt ((st.next c).pt q) + (r' + r₁)) ∘ₗ
              fold1 (c.x 0) := by
        rw [hΦ, e1, e2, e3, e4]
        simp only [LinearMap.add_comp]
        abel
      -- The hypotheses of the next round.
      have hlam' : c.scale 0 • foldPair (c.x 0) (halves lam) ∈ (cube N L).dualAnnihilator :=
        smul_mem _ _ (foldPair_halves_mem_annihilator N hlam _)
      have hσ' : ∀ q, ¬ (st.next c).fresh q →
          σ' q = (β - α * c.x 0 * (1 + c.x 0)) * (st.next c).link q := by
        rintro (q | m) hq
        · change _ = _ * (st.wt q * (1 + (st.pt q).1 0) ^ 2 / delta (c.x 0) ((st.pt q).1 0))
          rw [mul_div_assoc', eq_div_iff (hδ0 q)]
          simp only [σ', Sum.elim_inl, theta, delta]
          have h1 := hskQ q
          simp only [delta] at h1
          linear_combination (1 + (st.pt q).1 0) * h1 -
            (β * st.wt q * (1 + (st.pt q).1 0) ^ 2) * h2
        · exact absurd trivial hq
      have hr'' : r' + r₁ ∈ rows ρ c.tail (c.scale 0 • foldPair (c.x 0) (halves lam) +
          (st.next c).weight) := by
        rw [← hstep]
        exact add_mem hr' hr₁
      have hann' : (α / c.scale 0) • (c.scale 0 • foldPair (c.x 0) (halves lam) +
            (st.next c).weight) + ∑ q, σ' q • evalPt ((st.next c).pt q) + (r' + r₁) ∈
          (cube N L ⊓ ker (foldN c.tail.x)).dualAnnihilator := by
        refine (mem_dualAnnihilator _).mpr fun u hu => ?_
        have hy1 : fold1 (c.x 0) ((unconsTable (B := B) L).symm fun _ => u) = u := by
          rw [fold1, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
          exact foldPair_replicated _ fun _ => rfl
        have hy2 : (unconsTable (B := B) L).symm (fun _ => u) ∈ cube N (L + 1) :=
          unconsSymm_mem_cube N fun _ => hu.1
        have hy3 : (unconsTable (B := B) L).symm (fun _ => u) ∈
            cube N (L + 1) ⊓ ker (foldN c.x) := by
          refine ⟨hy2, LinearMap.mem_ker.mpr ?_⟩
          rw [foldN_eq_comp_fold1, LinearMap.comp_apply, hy1]
          exact LinearMap.mem_ker.mp hu.2
        have h0 := (mem_dualAnnihilator _).mp hann _ hy3
        rw [hident, LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply,
          LinearMap.smul_apply, (mem_dualAnnihilator _).mp hlam _ hy2,
          (mem_dualAnnihilator _).mp (coeffRow2_mem_annihilator N hlam) _ hy2, smul_zero,
          smul_zero, zero_add, zero_add, LinearMap.comp_apply, hy1] at h0
        exact h0
      obtain ⟨ε', s', hlink', himp'⟩ := chain N ρ c.tail (st.next c) _ hlam'
        (fun k => hnz k.succ) hδ' hind' (β - α * c.x 0 * (1 + c.x 0)) (α / c.scale 0) σ' hσ'
        (r' + r₁) hr'' hann'
      refine ⟨Fin.cons (η - α * c.x 0) ε', Fin.cons (β - α * c.x 0 * (1 + c.x 0)) s',
        ⟨fun q hq => ?_, ?_⟩, fun h0 hs hε => ?_⟩
      · rw [Fin.cons_zero, Fin.cons_zero, ← hσ q hq]
        have h1 := hskQ q
        simp only [delta] at h1 ⊢
        linear_combination h1 - (α * st.wt q * c.x 0 *
          (1 + c.x 0 + (st.pt q).1 0 + c.x 0 * (st.pt q).1 0)) * h2
      · rw [Fin.cons_zero, Fin.tail_cons, Fin.tail_cons]
        exact hlink'
      · have hs0 : β - α * c.x 0 * (1 + c.x 0) = 0 := by
          have := hs 0
          rwa [Fin.cons_zero] at this
        have hs' : ∀ t, s' t = 0 := fun t => by
          have := hs t.succ
          rwa [Fin.cons_succ] at this
        have hε' : ∀ t : Fin L, (t : ℕ) ≠ 0 → ε' t = 0 := fun t _ => by
          have := hε t.succ (by simp)
          rwa [Fin.cons_succ] at this
        have hhead : head ε' = 0 := by
          have := head_tail_eq_zero (Fin.cons (η - α * c.x 0) ε' : Fin (L + 1) → B) hε
          rwa [Fin.tail_cons] at this
        obtain ⟨ψ, hψ, hψeq⟩ := himp' hs0 hs' hε'
        refine ⟨ψ, ?_, ?_⟩
        · change ψ ∈ Out ρ (endWeight c.tail (stepWeight c (lam + st.weight))) c.tail (st.next c)
          rw [hstep]
          exact hψ
        · rw [hident, hψeq, hhead, hs0, zero_smul, zero_smul, add_zero, zero_add,
            foldN_eq_comp_fold1, LinearMap.comp_assoc]
          rfl

/-- **Level 0 is forced onto the claim.** Let every batched vector be fresh, as the binding
points are before the first round. Under `Nonzero`, `DeltaNonzero`, `Indep` and `Rigid`, a
combination of the batched vectors and of the rows of the level that vanishes on the tables
with entries in `N` that fold to zero is a multiple of `lam` plus a functional in `Out` of the
folded table. Here `lam` is the part of the weights that vanishes on the cube. -/
theorem forced [CharP B 2] [Finite ι] (N : Submodule B M) (ρ : ι → Dual B M) {L : ℕ}
    {deep : Fin L → ℕ} (c : Coins B M L deep) (st : Batch B M L) (lam : Dual B (Tab L M))
    (hlam : lam ∈ (cube N L).dualAnnihilator) (hnz : Nonzero c) (hδ : DeltaNonzero c st)
    (hind : Indep N ρ c st) (hrig : Rigid c st) (hfresh : ∀ q, st.fresh q) :
    (span B (Set.range fun q => evalPt (st.pt q)) ⊔ rows ρ c (lam + st.weight)) ⊓
        (cube N L ⊓ ker (foldN c.x)).dualAnnihilator ≤
      (Out ρ (endWeight c (lam + st.weight)) c st).map (foldN c.x).dualMap ⊔ span B {lam} := by
  rintro φ ⟨hφ, hann⟩
  obtain ⟨u, hu, r, hr, rfl⟩ := mem_sup.mp hφ
  obtain ⟨σ, rfl⟩ := (mem_span_range_iff_exists_fun B).mp hu
  have hann' : (0 : B) • (lam + st.weight) + ∑ q, σ q • evalPt (st.pt q) + r ∈
      (cube N L ⊓ ker (foldN c.x)).dualAnnihilator := by
    rwa [zero_smul, zero_add]
  obtain ⟨ε, s, hlink, himp⟩ := chain N ρ c st lam hlam hnz hδ hind 0 0 σ
    (fun q hq => absurd (hfresh q) hq) r hr hann'
  obtain ⟨hs, hε⟩ := hrig ε s hlink
  obtain ⟨ψ, hψ, hψeq⟩ := himp rfl hs hε
  rw [zero_smul, zero_add] at hψeq
  rw [hψeq]
  exact add_mem (mem_sup_right (smul_mem _ _ (mem_span_singleton_self lam)))
    (mem_sup_left (mem_map_of_mem hψ))

/-- After a level with at least one round, `Out` holds the weights after the level, the columns `ρ`,
and the DEEP points of the last round. -/
theorem out_le (ρ : ι → Dual B M) (hEnd : Dual B M) : ∀ {L : ℕ} {deep : Fin L → ℕ}
    (c : Coins B M L deep) (st : Batch B M L), 0 < L →
    Out ρ hEnd c st ≤ span B ({hEnd} ∪ Set.range ρ ∪
      {ψ | ∃ (k : Fin L) (m : Fin (deep k)), (k : ℕ) + 1 = L ∧ ψ = c.base k m})
  | 0, _, _, _, h => absurd h (lt_irrefl 0)
  | 1, _, c, st, _ => by
      refine span_mono (Set.union_subset_union_right _ ?_)
      rintro ψ ⟨q | m, hq, rfl⟩
      · exact absurd hq id
      · exact ⟨0, m, rfl, rfl⟩
  | L + 2, _, c, st, _ => by
      refine (out_le ρ hEnd c.tail (st.next c) (Nat.succ_pos _)).trans (span_mono
        (Set.union_subset_union_right _ ?_))
      rintro ψ ⟨k, m, hk, rfl⟩
      exact ⟨k.succ, m, by simpa using hk, rfl⟩

/-! ## The rank conditions as determinants -/

/-- The note's rank conditions on `Link` for the rounds from this one on. In the last round
three batched vectors that are not fresh have a nonzero `3 × 3` determinant in the scalars
`s'`, `ε`, `s`. In every earlier round two of them have a nonzero `2 × 2` determinant in `s'`,
`ε`. The row of a vector is `(link * δ, wt * δ, wt * (1 + a))`. -/
def LinkDet : {L : ℕ} → {deep : Fin L → ℕ} → Coins B M L deep → Batch B M L → Prop
  | 0, _, _, _ => False
  | 1, _, c, st => ∃ q₁ q₂ q₃ : st.Q, ¬ st.fresh q₁ ∧ ¬ st.fresh q₂ ∧ ¬ st.fresh q₃ ∧
      st.link q₁ * delta (c.x 0) ((st.pt q₁).1 0) *
          (st.wt q₂ * delta (c.x 0) ((st.pt q₂).1 0) * (st.wt q₃ * (1 + (st.pt q₃).1 0)) -
            st.wt q₃ * delta (c.x 0) ((st.pt q₃).1 0) * (st.wt q₂ * (1 + (st.pt q₂).1 0))) -
        st.wt q₁ * delta (c.x 0) ((st.pt q₁).1 0) *
          (st.link q₂ * delta (c.x 0) ((st.pt q₂).1 0) * (st.wt q₃ * (1 + (st.pt q₃).1 0)) -
            st.link q₃ * delta (c.x 0) ((st.pt q₃).1 0) * (st.wt q₂ * (1 + (st.pt q₂).1 0))) +
        st.wt q₁ * (1 + (st.pt q₁).1 0) *
          (st.link q₂ * delta (c.x 0) ((st.pt q₂).1 0) *
              (st.wt q₃ * delta (c.x 0) ((st.pt q₃).1 0)) -
            st.link q₃ * delta (c.x 0) ((st.pt q₃).1 0) *
              (st.wt q₂ * delta (c.x 0) ((st.pt q₂).1 0))) ≠ 0
  | _ + 2, _, c, st => (∃ q₁ q₂ : st.Q, ¬ st.fresh q₁ ∧ ¬ st.fresh q₂ ∧
      st.link q₁ * delta (c.x 0) ((st.pt q₁).1 0) * (st.wt q₂ * delta (c.x 0) ((st.pt q₂).1 0)) -
        st.wt q₁ * delta (c.x 0) ((st.pt q₁).1 0) *
          (st.link q₂ * delta (c.x 0) ((st.pt q₂).1 0)) ≠ 0) ∧
      LinkDet c.tail (st.next c)

/-- Three equations with a nonzero determinant have only the zero solution. -/
theorem eq_zero_of_det3 {a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ u v w : B}
    (h₁ : a₁ * u + b₁ * v + c₁ * w = 0) (h₂ : a₂ * u + b₂ * v + c₂ * w = 0)
    (h₃ : a₃ * u + b₃ * v + c₃ * w = 0)
    (hd : a₁ * (b₂ * c₃ - b₃ * c₂) - b₁ * (a₂ * c₃ - a₃ * c₂) + c₁ * (a₂ * b₃ - a₃ * b₂) ≠ 0) :
    u = 0 ∧ v = 0 ∧ w = 0 := by
  refine ⟨(mul_eq_zero.mp ?_).resolve_left hd, (mul_eq_zero.mp ?_).resolve_left hd,
    (mul_eq_zero.mp ?_).resolve_left hd⟩
  · linear_combination (b₂ * c₃ - b₃ * c₂) * h₁ - (b₁ * c₃ - b₃ * c₁) * h₂ +
      (b₁ * c₂ - b₂ * c₁) * h₃
  · linear_combination -(a₂ * c₃ - a₃ * c₂) * h₁ + (a₁ * c₃ - a₃ * c₁) * h₂ -
      (a₁ * c₂ - a₂ * c₁) * h₃
  · linear_combination (a₂ * b₃ - a₃ * b₂) * h₁ - (a₁ * b₃ - a₃ * b₁) * h₂ +
      (a₁ * b₂ - a₂ * b₁) * h₃

/-- Two equations with a nonzero determinant have only the zero solution. -/
theorem eq_zero_of_det2 {a₁ b₁ a₂ b₂ u v : B} (h₁ : a₁ * u + b₁ * v = 0)
    (h₂ : a₂ * u + b₂ * v = 0) (hd : a₁ * b₂ - b₁ * a₂ ≠ 0) : u = 0 ∧ v = 0 := by
  refine ⟨(mul_eq_zero.mp ?_).resolve_left hd, (mul_eq_zero.mp ?_).resolve_left hd⟩
  · linear_combination b₂ * h₁ - b₁ * h₂
  · linear_combination -a₂ * h₁ + a₁ * h₂

/-- Under `LinkDet`, the system `Link` from this round on has only the zero solution, the scalar
`s'` of the round before included. -/
theorem eq_zero_of_linkDet : ∀ {L : ℕ} {deep : Fin L → ℕ} (c : Coins B M L deep)
    (st : Batch B M L), LinkDet c st → ∀ (sprev : B) (ε s : Fin L → B), Link c st sprev ε s →
    sprev = 0 ∧ (∀ t, ε t = 0) ∧ ∀ t, s t = 0
  | 0, _, _, _, h, _, _, _, _ => h.elim
  | 1, _, c, st, ⟨q₁, q₂, q₃, f₁, f₂, f₃, hd⟩, sprev, ε, s, ⟨heq, _⟩ => by
      obtain ⟨h1, h2, h3⟩ := eq_zero_of_det3 (u := sprev) (v := ε 0) (w := s 0)
        (by linear_combination heq q₁ f₁) (by linear_combination heq q₂ f₂)
        (by linear_combination heq q₃ f₃) hd
      refine ⟨h1, fun t => ?_, fun t => ?_⟩
      · rwa [Subsingleton.elim t 0]
      · rwa [Subsingleton.elim t 0]
  | L + 2, _, c, st, ⟨⟨q₁, q₂, f₁, f₂, hd⟩, hnext⟩, sprev, ε, s, ⟨heq, hlink⟩ => by
      obtain ⟨hs0, hε', hs'⟩ := eq_zero_of_linkDet c.tail (st.next c) hnext _ _ _ hlink
      have e₁ := heq q₁ f₁
      have e₂ := heq q₂ f₂
      rw [hs0, zero_mul, zero_mul, add_zero] at e₁ e₂
      obtain ⟨h1, h2⟩ := eq_zero_of_det2 (u := sprev) (v := ε 0)
        (by linear_combination e₁) (by linear_combination e₂) hd
      refine ⟨h1, fun t => ?_, fun t => ?_⟩
      · refine Fin.cases h2 (fun t' => ?_) t
        exact hε' t'
      · refine Fin.cases hs0 (fun t' => ?_) t
        exact hs' t'

/-- **The rank conditions give `Rigid`.** If `LinkDet` holds from the second round on, the
system `Link` of the level has no solution besides the claim update. -/
theorem rigid_of_linkDet {L : ℕ} {deep : Fin (L + 1) → ℕ} (c : Coins B M (L + 1) deep)
    (st : Batch B M (L + 1)) (h : LinkDet c.tail (st.next c)) : Rigid c st := by
  rintro ε s ⟨_, hlink⟩
  obtain ⟨hs0, hε', hs'⟩ := eq_zero_of_linkDet c.tail (st.next c) h _ _ _ hlink
  refine ⟨fun t => ?_, fun t ht => ?_⟩
  · refine Fin.cases hs0 (fun t' => ?_) t
    exact hs' t'
  · obtain ⟨t', rfl⟩ := (Fin.exists_succ_eq (x := t)).mpr (fun e => ht (by rw [e]; rfl))
    exact hε' t'

/-- The `2 × 2` determinant of `LinkDet` for two vectors in the round after their first, up to
the factors `δ` of that round: `scale * wt₁ * wt₂ * (a₂ - a₁) * (1 - a₁ * a₂) / (δ₁ * δ₂)` for
their directions `a₁`, `a₂` on the bit folded first. For the two binding points of the note,
with `a i = z i`, this is the condition `(z₁ + z₂) (1 + z₁ z₂) ≠ 0`. -/
theorem link_mul_wt_sub {L : ℕ} {deep : Fin (L + 1) → ℕ} (c : Coins B M (L + 1) deep)
    (st : Batch B M (L + 1)) (q₁ q₂ : st.Q)
    (h₁ : delta (c.x 0) ((st.pt q₁).1 0) ≠ 0) (h₂ : delta (c.x 0) ((st.pt q₂).1 0) ≠ 0) :
    (st.next c).link (Sum.inl q₁) * (st.next c).wt (Sum.inl q₂) -
        (st.next c).wt (Sum.inl q₁) * (st.next c).link (Sum.inl q₂) =
      c.scale 0 * st.wt q₁ * st.wt q₂ * ((st.pt q₂).1 0 - (st.pt q₁).1 0) *
        (1 - (st.pt q₁).1 0 * (st.pt q₂).1 0) /
          (delta (c.x 0) ((st.pt q₁).1 0) * delta (c.x 0) ((st.pt q₂).1 0)) := by
  change st.wt q₁ * (1 + (st.pt q₁).1 0) ^ 2 / delta (c.x 0) ((st.pt q₁).1 0) *
      (c.scale 0 * theta (c.x 0) ((st.pt q₂).1 0) * st.wt q₂) -
    c.scale 0 * theta (c.x 0) ((st.pt q₁).1 0) * st.wt q₁ *
      (st.wt q₂ * (1 + (st.pt q₂).1 0) ^ 2 / delta (c.x 0) ((st.pt q₂).1 0)) = _
  rw [div_mul_eq_mul_div, mul_div_assoc', div_sub_div _ _ h₁ h₂, div_left_inj' (mul_ne_zero h₁ h₂)]
  have e₁ := theta_mul_delta (c.x 0) ((st.pt q₁).1 0)
  have e₂ := theta_mul_delta (c.x 0) ((st.pt q₂).1 0)
  linear_combination (c.scale 0 * st.wt q₁ * st.wt q₂ * (1 + (st.pt q₁).1 0) ^ 2) * e₂ -
    (c.scale 0 * st.wt q₁ * st.wt q₂ * (1 + (st.pt q₂).1 0) ^ 2) * e₁

/-! ## Tools for checking the predicates -/

/-- The table that holds a value of `N` at one lane and zero elsewhere has entries in `N`. -/
theorem single_mem_cube (N : Submodule B M) {L : ℕ} (lam : Fin L → Fin 2) {u : M} (hu : u ∈ N) :
    (Pi.single lam u : Tab L M) ∈ cube N L := by
  refine Submodule.mem_pi.mpr fun mu _ => ?_
  by_cases h : mu = lam
  · rw [h, Pi.single_eq_same]
    exact hu
  · rw [Pi.single_eq_of_ne h]
    exact zero_mem _

/-- Functionals with a dual family of vectors in `U` are linearly independent on `U`. -/
theorem linearIndependent_domRestrict_of_eval {κ V : Type*} [DecidableEq κ] [AddCommGroup V]
    [Module B V] (U : Submodule B V) (f : κ → Dual B V) (u : κ → V) (hu : ∀ j, u j ∈ U)
    (h : ∀ i j, f i (u j) = if i = j then 1 else 0) :
    LinearIndependent B fun i => (f i).domRestrict U := by
  rw [linearIndependent_iff']
  intro s g hg j hj
  have h1 := LinearMap.congr_fun hg ⟨u j, hu j⟩
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.domRestrict_apply, h,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', hj, ite_true,
    LinearMap.zero_apply] at h1
  exact h1

end PQZcash.Hinoki.ZK.Level0
