module

public import PQZcash.Hinoki.ZK.GoodProbLevel

@[expose] public section

/-!
# One round of `Level.Good`, from a family with one index for each functional

`Level.Good` asks, at each round of a level, that the distinct upper functionals of the round
and the two halves of the weights are linearly independent on the tables with entries in `N`.
Some of these functionals depend on no field coin: the opened lanes, and the upper functionals
of the singles that are opened columns of the level before. This file separates them from the
rest, and reduces one round of `Level.Good` to statements about a family with one index for
each functional. It is deterministic, and it is part of the completeness of the retry policy.

## Objects

* `fixedUppers ρ S`: the opened lanes and the upper functionals of the singles `S`.
* `carryFixed S`: the singles of `S` that another single of `S` carries to the next round.
* `CoinFree N ρ S`: at every round, the functionals `fixedUppers` of the singles carried so
  far are linearly independent on the tables with entries in `N`. No coin enters it.
* `roundFam`: the functionals `fixedUppers` together with a family `w`, restricted to the
  tables with entries in `N`.

## Results

* `good_succ_of`: one round of `Level.Good` for the singles `Sfix ∪ range pc`, when the fold
  challenge and the scalar are nonzero, no single is carried by the fold direction, the family
  of `fixedUppers Sfix`, the DEEP points, the points `pc` and the two halves is linearly
  independent, and `Level.Good` holds after the round for `carryFixed Sfix` and the DEEP
  points.
* `linearIndependent_sum_pair`: two vectors `g₀`, `g₁` extend an independent family when
  `a₀ g₀ - g₁` and `a₁ g₀ - g₁` do, one after the other, for `a₀ ≠ a₁`.
* `stepWeight_add_smul_evalPt`: a tensor point in the weights folds to a multiple of its upper
  functional.
* `ncard_affine_mem_le_one`: a line `C + s D` with `D ∉ W` meets `W` at most once.
-/

namespace PQZcash.Hinoki.ZK.GoodProb

open PQZcash.Oracle LinearMap Module Fold Peel Level

section Defs

variable {K M ι : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- The upper functionals of a round that depend on no coin: the opened lanes and the upper
functionals of the singles `S`. Equal functionals are one element. -/
def fixedUppers (ρ : ι → Dual K M) {L : ℕ} (S : Set (Point K M (L + 1))) :
    Set (Dual K (Tab L M)) :=
  (Set.range fun p : ι × (Fin L → Fin 2) => openColumn (ρ p.1) p.2) ∪
    (fun p => evalPt (tailPt p)) '' S

/-- The singles of `S` that are carried to the next round by another single of `S`: one with
the same upper functional and another direction on the folded bit. -/
def carryFixed {L : ℕ} (S : Set (Point K M (L + 1))) : Set (Point K M L) :=
  tailPt '' {p | p ∈ S ∧ ∃ p' ∈ S, evalPt (tailPt p') = evalPt (tailPt p) ∧ p'.1 0 ≠ p.1 0}

/-- The part of `Level.Good` without a coin: at every round the opened lanes and the distinct
upper functionals of the singles carried so far are linearly independent on the tables with
entries in `N`. -/
def CoinFree (N : Submodule K M) (ρ : ι → Dual K M) : {L : ℕ} → Set (Point K M L) → Prop
  | 0, _ => True
  | L + 1, S =>
      LinearIndependent K (fun ψ : ↥(fixedUppers ρ S) =>
        (ψ : Dual K (Tab L M)).domRestrict (cube N L)) ∧ CoinFree N ρ (carryFixed S)

/-- The functionals `fixedUppers` and a family `w`, on the tables with entries in `N`. -/
def roundFam (N : Submodule K M) (ρ : ι → Dual K M) {L : ℕ} (S : Set (Point K M (L + 1)))
    {P : Type*} (w : P → Dual K (Tab L M)) : ↥(fixedUppers ρ S) ⊕ P → Dual K ↥(cube N L) :=
  fun i => (Sum.elim (fun ψ : ↥(fixedUppers ρ S) => (ψ : Dual K (Tab L M))) w i).domRestrict
    (cube N L)

/-- The singles carried to the next round are finitely many when the singles of this round are.
Keeps the finiteness hypothesis of the round bounds alive along the recursion of `good_fail_prob_le`
(`GoodProbLevelBound.lean`, also `GoodProbLevelHalf.lean`, `CoinFreeDegree.lean`). -/
theorem carryFixed_finite {L : ℕ} {S : Set (Point K M (L + 1))} (h : S.Finite) :
    (carryFixed S).Finite :=
  (h.subset fun _ hp => hp.1).image _

/-- A round carries at most as many singles as it has. This keeps the bound `nf` on the number of
singles valid at the next round of `good_fail_prob_le`. -/
theorem ncard_carryFixed_le {L : ℕ} {S : Set (Point K M (L + 1))} (h : S.Finite) :
    (carryFixed S).ncard ≤ S.ncard :=
  (Set.ncard_image_le (h.subset fun _ hp => hp.1)).trans
    (Set.ncard_le_ncard (fun _ hp => hp.1) h)

/-- With finitely many columns and singles, the functionals `fixedUppers ρ S` are finitely many.
Gives the `Fintype` instance on `fixedUppers` in `good_fail_prob_le` and `GoodProbLevelHalf.lean`.
-/
theorem fixedUppers_finite [Finite ι] (ρ : ι → Dual K M) {L : ℕ}
    {S : Set (Point K M (L + 1))} (h : S.Finite) : (fixedUppers ρ S).Finite :=
  (Set.finite_range _).union (h.image _)

/-- The functionals `fixedUppers` are at most the opened lanes plus the singles. -/
theorem ncard_fixedUppers_le [Fintype ι] (ρ : ι → Dual K M) {L : ℕ}
    {S : Set (Point K M (L + 1))} (h : S.Finite) :
    (fixedUppers ρ S).ncard ≤ Fintype.card ι * 2 ^ L + S.ncard := by
  refine (Set.ncard_union_le _ _).trans (add_le_add ?_ (Set.ncard_image_le h))
  rw [← Set.image_univ]
  refine (Set.ncard_image_le Set.finite_univ).trans_eq ?_
  rw [Set.ncard_univ, Nat.card_eq_fintype_card]
  simp [Fintype.card_prod]

/-- **One round of `Level.Good` from a family with one index for each functional.** For the
singles `Sfix ∪ range pc`. Conditions: the fold challenge and the scalar are nonzero; no
single is carried by the fold direction (`hdf`, `hdc`); the family of `fixedUppers ρ Sfix`,
the DEEP points, the upper functionals of the points `pc` and the two halves of `h` is
linearly independent on the tables with entries in `N` (`hli`); and `Level.Good` holds after
the round for `carryFixed Sfix` and the DEEP points (`hrec`). -/
theorem good_succ_of (N : Submodule K M) (ρ : ι → Dual K M) {L : ℕ} {deep : Fin (L + 1) → ℕ}
    (c : Coins K M (L + 1) deep) (h : Dual K (Tab (L + 1) M)) (Sfix : Set (Point K M (L + 1)))
    {Qc : Type*} (pc : Qc → Point K M (L + 1)) (hx : c.x 0 ≠ 0) (hs : c.scale 0 ≠ 0)
    (hdf : ∀ p ∈ Sfix, skew (c.x 0) ![1, p.1 0] ≠ 0)
    (hdc : ∀ q, skew (c.x 0) ![1, (pc q).1 0] ≠ 0)
    (hli : LinearIndependent K (Sum.elim
      (roundFam N ρ Sfix (Sum.elim (fun m : Fin (deep 0) => evalPt (deepPt c m))
        fun q : Qc => evalPt (tailPt (pc q))))
      fun b : Fin 2 => (halves h b).domRestrict (cube N L)))
    (hrec : Good N ρ c.tail (stepWeight c h) (carryFixed Sfix ∪ Set.range (deepPt c))) :
    Good N ρ c h (Sfix ∪ Set.range pc) := by
  rw [Good]
  set w : Fin (deep 0) ⊕ Qc → Dual K (Tab L M) :=
    Sum.elim (fun m : Fin (deep 0) => evalPt (deepPt c m)) fun q : Qc => evalPt (tailPt (pc q))
    with hw
  have hinj := hli.injective
  refine ⟨hx, hs, ?_, Good.mono N ρ c.tail _ ?_ hrec⟩
  · have hsec : ∀ ψ : ↥(uppers ρ c (Sfix ∪ Set.range pc)), ∃ i : ↥(fixedUppers ρ Sfix) ⊕
        (Fin (deep 0) ⊕ Qc), Sum.elim (fun ψ : ↥(fixedUppers ρ Sfix) =>
          (ψ : Dual K (Tab L M))) w i = (ψ : Dual K (Tab L M)) := by
      rintro ⟨ψ, (⟨p, rfl⟩ | ⟨m, rfl⟩) | ⟨p, hp | ⟨q, rfl⟩, rfl⟩⟩
      · exact ⟨.inl ⟨_, Or.inl ⟨p, rfl⟩⟩, rfl⟩
      · exact ⟨.inr (.inl m), rfl⟩
      · exact ⟨.inl ⟨_, Or.inr ⟨p, hp, rfl⟩⟩, rfl⟩
      · exact ⟨.inr (.inr q), rfl⟩
    choose sec hsec using hsec
    have hsinj : Function.Injective sec := fun ψ ψ' e =>
      Subtype.ext (by rw [← hsec ψ, ← hsec ψ', e])
    have h1 := hli.comp (Sum.map sec _root_.id)
      (Function.Injective.sumMap hsinj Function.injective_id)
    convert h1 using 1
    funext i
    rcases i with ψ | b
    · simp only [Function.comp_apply, Sum.map_inl, Sum.elim_inl, roundFam, hsec]
    · rfl
  · -- The carried singles are those of `Sfix` carried by another single of `Sfix`.
    have hne : ∀ (p : Point K M (L + 1)) (hp : p ∈ Sfix) (q : Qc),
        evalPt (tailPt (pc q)) ≠ evalPt (tailPt p) := by
      intro p hp q e
      have h2 : Sum.elim (roundFam N ρ Sfix w)
          (fun b : Fin 2 => (halves h b).domRestrict (cube N L))
            (Sum.inl (Sum.inr (Sum.inr q))) =
          Sum.elim (roundFam N ρ Sfix w)
            (fun b : Fin 2 => (halves h b).domRestrict (cube N L))
            (Sum.inl (Sum.inl ⟨evalPt (tailPt p), Or.inr ⟨p, hp, rfl⟩⟩)) := by
        simp only [Sum.elim_inl, roundFam, Sum.elim_inr, hw, e]
      exact absurd (hinj h2) (by simp)
    rintro p (⟨m, rfl⟩ | ⟨p₀, ⟨hp₀, hcar⟩, rfl⟩)
    · exact Or.inr ⟨m, rfl⟩
    · left
      rcases hcar with h0 | ⟨p', hp', he, hdir⟩
      · rcases hp₀ with hp₀ | ⟨q, rfl⟩
        · exact absurd h0 (hdf _ hp₀)
        · exact absurd h0 (hdc q)
      · rcases hp₀ with hp₀ | ⟨q, rfl⟩
        · rcases hp' with hp' | ⟨q', rfl⟩
          · exact ⟨p₀, ⟨hp₀, p', hp', he, hdir⟩, rfl⟩
          · exact absurd he (hne p₀ hp₀ q')
        · rcases hp' with hp' | ⟨q', rfl⟩
          · exact absurd he.symm (hne p' hp' q)
          · have h2 : Sum.elim (roundFam N ρ Sfix w)
                (fun b : Fin 2 => (halves h b).domRestrict (cube N L))
                  (Sum.inl (Sum.inr (Sum.inr q'))) =
                Sum.elim (roundFam N ρ Sfix w)
                  (fun b : Fin 2 => (halves h b).domRestrict (cube N L))
                  (Sum.inl (Sum.inr (Sum.inr q))) := by
              simp only [Sum.elim_inl, roundFam, Sum.elim_inr, hw, he]
            have hq : q' = q := by simpa using hinj h2
            rw [hq] at hdir
            exact absurd rfl hdir

end Defs

/-! ## The two halves of the weights -/

section Halves

variable {K : Type*} [Field K]

/-- A line `C + s D` whose direction is not in `W` meets `W` in at most one point. -/
theorem ncard_affine_mem_le_one [Finite K] {V : Type*} [AddCommGroup V] [Module K V]
    (W : Submodule K V) (C D : V) (hD : D ∉ W) : {s : K | C + s • D ∈ W}.ncard ≤ 1 := by
  refine (Set.ncard_le_one (Set.toFinite _)).mpr fun s hs t ht => ?_
  by_contra hne
  have h1 : (s - t) • D ∈ W := by
    have h2 := W.sub_mem hs ht
    rwa [add_sub_add_left_eq_sub, ← sub_smul] at h2
  have h3 := W.smul_mem (s - t)⁻¹ h1
  rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at h3
  exact hD h3

/-- **Two vectors extend an independent family when two of their combinations do.** Let `u`
be linearly independent and `a₀ ≠ a₁`. If `a₀ g₀ - g₁` is not in the span of `u`, and
`a₁ g₀ - g₁` is not in the span of `u` and `a₀ g₀ - g₁`, then `u`, `g₀`, `g₁` are linearly
independent. -/
theorem linearIndependent_sum_pair {V I : Type*} [Fintype I] [AddCommGroup V] [Module K V]
    (u : I → V) (g : Fin 2 → V) (a₀ a₁ : K) (hu : LinearIndependent K u) (ha : a₀ ≠ a₁)
    (h1 : a₀ • g 0 - g 1 ∉ Submodule.span K (Set.range u))
    (h2 : a₁ • g 0 - g 1 ∉ Submodule.span K (insert (a₀ • g 0 - g 1) (Set.range u))) :
    LinearIndependent K (Sum.elim u g) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro r hr
  rw [Fintype.sum_sum_type, Fin.sum_univ_two] at hr
  simp only [Sum.elim_inl, Sum.elim_inr] at hr
  set s := r (Sum.inr 0) with hsdef
  set t := r (Sum.inr 1) with htdef
  set U := ∑ i, r (Sum.inl i) • u i with hU
  have hUmem : U ∈ Submodule.span K (Set.range u) :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  -- `(a₁ - a₀) (s g₀ + t g₁) = (s + t a₀) v₁ - (s + t a₁) v₀`.
  have key : (s + t * a₀) • (a₁ • g 0 - g 1) - (s + t * a₁) • (a₀ • g 0 - g 1) =
      -((a₁ - a₀) • U) := by
    have hst : s • g 0 + t • g 1 = -U := by
      rw [eq_neg_iff_add_eq_zero, add_comm]
      exact hr
    have e : (s + t * a₀) • (a₁ • g 0 - g 1) - (s + t * a₁) • (a₀ • g 0 - g 1) =
        (a₁ - a₀) • (s • g 0 + t • g 1) := by
      module
    rw [e, hst, smul_neg]
  have hle : Submodule.span K (Set.range u) ≤
      Submodule.span K (insert (a₀ • g 0 - g 1) (Set.range u)) :=
    Submodule.span_mono (Set.subset_insert _ _)
  have hz1 : s + t * a₀ = 0 := by
    by_contra hne
    refine h2 ?_
    have h3 : (s + t * a₀) • (a₁ • g 0 - g 1) ∈
        Submodule.span K (insert (a₀ • g 0 - g 1) (Set.range u)) := by
      have e : (s + t * a₀) • (a₁ • g 0 - g 1) =
          -((a₁ - a₀) • U) + (s + t * a₁) • (a₀ • g 0 - g 1) := by
        rw [← key]
        abel
      rw [e]
      exact Submodule.add_mem _ (Submodule.neg_mem _ (Submodule.smul_mem _ _ (hle hUmem)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
    have h4 := Submodule.smul_mem _ (s + t * a₀)⁻¹ h3
    rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at h4
  have hz2 : s + t * a₁ = 0 := by
    by_contra hne
    refine h1 ?_
    have h3 : (s + t * a₁) • (a₀ • g 0 - g 1) ∈ Submodule.span K (Set.range u) := by
      have e : (s + t * a₁) • (a₀ • g 0 - g 1) = (a₁ - a₀) • U := by
        have h5 := key
        rw [hz1, zero_smul, zero_sub, neg_inj] at h5
        exact h5
      rw [e]
      exact Submodule.smul_mem _ _ hUmem
    have h4 := Submodule.smul_mem _ (s + t * a₁)⁻¹ h3
    rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at h4
  have ht0 : t = 0 := by
    have h5 : t * (a₀ - a₁) = 0 := by linear_combination hz1 - hz2
    rcases mul_eq_zero.mp h5 with h6 | h6
    · exact h6
    · exact absurd (sub_eq_zero.mp h6) ha
  have hs0 : s = 0 := by rw [ht0, zero_mul, add_zero] at hz1; exact hz1
  have hU0 : U = 0 := by
    rw [hs0, ht0, zero_smul, zero_smul, add_zero, add_zero] at hr
    exact hr
  have hall := Fintype.linearIndependent_iff.mp hu (fun i => r (Sum.inl i)) hU0
  rintro (i | b)
  · exact hall i
  · fin_cases b
    · exact hs0
    · exact ht0

end Halves

/-! ## A tensor point in the weights -/

section Weights

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- The halves of the functional of a tensor point are multiples of its upper functional. -/
theorem halves_evalPt {L : ℕ} (p : Point K M (L + 1)) (b : Fin 2) :
    halves (evalPt p) b = (![1, p.1 0] : Fin 2 → K) b • evalPt (tailPt p) := by
  refine LinearMap.ext fun T => ?_
  rw [evalPt_eq_bracket]
  fin_cases b <;>
    simp [halves, bracket_apply]

/-- **A tensor point in the weights folds to a multiple of its upper functional.** The factor
is the scalar of the round times `theta` at its direction on the folded bit. -/
theorem stepWeight_add_smul_evalPt {L : ℕ} {deep : Fin (L + 1) → ℕ}
    (c : Coins K M (L + 1) deep) (h : Dual K (Tab (L + 1) M)) (a : K)
    (q : Point K M (L + 1)) :
    stepWeight c (h + a • evalPt q) =
      stepWeight c h + (a * (c.scale 0 * theta (c.x 0) (q.1 0))) • evalPt (tailPt q) := by
  have hh : halves (h + a • evalPt q) =
      halves h + fun b => (a * (![1, q.1 0] : Fin 2 → K) b) • evalPt (tailPt q) := by
    funext b
    have h1 := halves_evalPt q b
    unfold halves at h1 ⊢
    rw [Pi.add_apply, LinearMap.add_comp, LinearMap.smul_comp, h1, smul_smul]
  unfold stepWeight
  rw [hh, map_add, smul_add, add_right_comm]
  congr 1
  rw [foldPair_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_smul, ← add_smul, theta]
  congr 1
  ring

end Weights

end PQZcash.Hinoki.ZK.GoodProb
