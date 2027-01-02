module

public import PQZcash.Hinoki.ZK.CoinFreeBound
public import PQZcash.Hinoki.ZK.CoinFreeDegreeStep
public import PQZcash.Hinoki.ZK.GoodProbLevelHalf
public import PQZcash.Hinoki.ZK.PruneComplete

@[expose] public section

/-!
# The part of `Level.Good` without a coin fails rarely: a degree count

`CoinFreeBound.coinFreeBad_prob_le` bounds the probability, over the opened positions, that the
part of `Level.Good` at level 1 that reads no field coin fails. It needs
`queries₀ + queries₁` at most the number of final words outside the block-pad blocks, which the
key switch does not have (54 + 32 against 53). This file proves a bound that needs less room.
**It has a free parameter `d`.** Every `d` with `d + queries₁` at most the number of those
final words and `queries₀ * 2 ≤ d * 2 ^ lanes₁` gives a bound; the bound grows with `d`, so
the least such `d` gives the best one. The count runs on the final vectors supported on the
first `d + queries₁` coordinates, and independence there gives independence on all of them, so
`d` need not be all the final words outside the opened columns. It is completeness of the retry
policy and says nothing about hiding.

The bound is, with `E = queries₁ · d / (N₁ + 1 - queries₁)`,

`E · 2 ^ (lanes₁ - 1) + P₂ · E · (2 ^ (lanes₁ - 1) - 1)`,
`P₂ = (queries₀ · (queries₀ - 1) / 2) / (N₀ + 1 - queries₀)`.

The first term is the first round. The other rounds have singles only when two opened
positions of level 0 have the same value of `Shat β 1`, which has probability at most `P₂`.
The hypotheses on the basis are its linear independence over `ZMod 2` and nothing else: the
modulus of the field is not used. A bound that ignores the basis cannot be small
(`notes/cantor.md`): this one is for the set without the pruning, and for a basis equal to its
twist that set has probability about `queries₀ · queries₁ / N₁` (`notes/generic-geometry.md`
§9.4 (d), an argument on paper). At the key switch that is `0.23`, and the bound here is
`13 / 50` at `d = 14`: below `1`, which is what a retry loop needs, and far above the rate that
is measured (`notes/keyswitch-completeness.md`). At the other sizes the least `d` gives more
than the bounds they have.

## The argument

For one round, a set of opened positions of level 1 is built one position at a time, the columns
not yet placed being at infinity (`CoinFreeDegreeStep.lean`): with no column placed the functionals
are independent (`DegreeCount.stage_zero`), and each column placed breaks independence for at most
`d · 2 ^ L` positions (`DegreeCount.stage_step`). The count of the sets built this way is
`DegreeCount.posLaw_not_good_le`. The singles of a round are at most half those of the round
before (`GoodProb.ncard_carryFixed_le_half`), which is why the room of the first round is
enough for the others.

## Results

* `posLaw_not_round_le`: one round.
* `posLaw_not_coinFree_le`: all the rounds, `queries₁ · d · (2 ^ L - 1) / (N₁ + 1 - queries₁)`.
* `posLaw_not_coinFree_le_of_no_pair`: the first round only, when no two singles have the same
  value of `Shat β 1`.
* `coinFreeBad_degree_prob_le`, `coinFreeBadPruned_degree_prob_le`: the bound for all the
  singles and for the pruned singles of the public check.
-/

namespace PQZcash.Hinoki.ZK.DegreeCount

open PQZcash.Oracle PQZcash.Fields LinearMap Module Polynomial Level Disclosures LayoutS Novel
  NovelRows NovelCoins GoodProb CoinFreeBound

open scoped ENNReal

/-! ## Facts used below -/

/-- Functionals that are linearly independent on a submodule are so on a larger one. -/
theorem linearIndependent_domRestrict_mono {K V J : Type*} [Field K] [AddCommGroup V]
    [Module K V] {U U' : Submodule K V} (h : U' ≤ U) (f : J → Dual K V)
    (hf : LinearIndependent K fun j => (f j).domRestrict U') :
    LinearIndependent K fun j => (f j).domRestrict U := by
  refine LinearIndependent.of_comp (Submodule.inclusion h).dualMap ?_
  convert hf using 1
  exact funext fun j => LinearMap.ext fun v => rfl

/-- **An event of an independent pair, with two bounds by its first part.** If the event has
probability at most `ε₀` over `b` for `a` outside `A` and at most `ε₀ + ε₁` for `a` in `A`, it
has probability at most `ε₀` plus `ε₁` times the probability of `A`. -/
theorem prodLaw_prob_le_mix {α β : Type*} (μ : PMF α) (ν : PMF β) (E : Set (α × β))
    (A : Set α) {ε₀ ε₁ : ℝ≥0∞} (h0 : ∀ a, a ∉ A → ν.toOuterMeasure {b | (a, b) ∈ E} ≤ ε₀)
    (h1 : ∀ a, a ∈ A → ν.toOuterMeasure {b | (a, b) ∈ E} ≤ ε₀ + ε₁) :
    (prodLaw μ ν).toOuterMeasure E ≤ ε₀ + μ.toOuterMeasure A * ε₁ := by
  classical
  rw [prodLaw, PMF.toOuterMeasure_bind_apply]
  have hterm : ∀ a, μ a * (ν.map (Prod.mk a)).toOuterMeasure E ≤
      μ a * ε₀ + A.indicator μ a * ε₁ := by
    intro a
    rw [PMF.toOuterMeasure_map_apply]
    by_cases ha : a ∈ A
    · rw [Set.indicator_of_mem ha, ← mul_add]
      exact mul_le_mul_right (h1 a ha) _
    · rw [Set.indicator_of_notMem ha, zero_mul, add_zero]
      exact mul_le_mul_right (h0 a ha) _
  refine (ENNReal.tsum_le_tsum hterm).trans ?_
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, μ.tsum_coe, one_mul,
    PMF.toOuterMeasure_apply]

/-- Arithmetic step: from `d * 2 ^ (c + a) ≤ 2 ^ n` get `d * 2 ^ a ≤ 2 ^ (n - c)`. Turns the
room hypothesis of all the rounds into the one of the first round
(`posLaw_not_round_le`), in `posLaw_not_coinFree_le` and `posLaw_not_coinFree_le_of_no_pair`. -/
theorem le_two_pow_sub {d a c n : ℕ} (hc : c ≤ n) (h : d * 2 ^ (c + a) ≤ 2 ^ n) :
    d * 2 ^ a ≤ 2 ^ (n - c) := by
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.two_pow_pos c)
  calc d * 2 ^ a * 2 ^ c = d * 2 ^ (c + a) := by
        rw [pow_add]
        ring
    _ ≤ 2 ^ n := h
    _ = 2 ^ (n - c) * 2 ^ c := by rw [← pow_add, Nat.sub_add_cancel hc]

section Empty

variable {K M ι : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- The empty set of points has independent weights at every number of lanes. The base case
of `coinFree_empty` here and in `CoinFreeTier2.lean`. -/
theorem weightsIndep_empty : ∀ L : ℕ, WeightsIndep (∅ : Set (Point K M L))
  | 0 => trivial
  | L + 1 => by
    rw [WeightsIndep]
    refine ⟨fun ψ => ?_, ?_⟩
    · have : IsEmpty ↥(weightSet (∅ : Set (Point K M (L + 1))) ψ) :=
        ⟨fun u => by
          obtain ⟨_, p, hp, -⟩ := u
          exact hp⟩
      exact linearIndependent_empty_type
    · rw [Set.image_empty]
      exact weightsIndep_empty L

/-- With no single, the part of `Level.Good` without a coin holds when the columns are linearly
independent. -/
theorem coinFree_empty (N : Submodule K M) (ρ : ι → Dual K M)
    (hρ : LinearIndependent K fun i => (ρ i).domRestrict N) (L : ℕ) :
    CoinFree N ρ (∅ : Set (Point K M L)) := by
  refine coinFree_of_indep N ρ ∅ ?_ ∅ (by simp) (weightsIndep_empty L)
  have h1 := hρ.comp (Equiv.sumEmpty ι ↥(∅ : Set (Dual K M)))
    (Equiv.injective _)
  convert h1 using 1
  funext x
  rcases x with i | ⟨_, h⟩
  · rfl
  · exact absurd h (Set.notMem_empty _)

end Empty

section Rounds

variable {B : Type*} [Field B] [CharP B 2] [Module (ZMod 2) B] (β : ℕ → B) {n : ℕ}

omit [CharP B 2] [Module (ZMod 2) B] in
/-- The value functional of a shifted point is nonzero: it is `1` on the unit vector at
coordinate `0`. This is the hypothesis of `GoodProb.ncard_carryFixed_le_half` in
`posLaw_not_coinFree_le`. -/
theorem snd_shiftPoint_ne_zero (s L : ℕ) {m : ℕ} (hm : 0 < m) (y : B) :
    (shiftPoint β s L m y).2 ≠ 0 := fun h => by
  have h1 := LinearMap.congr_fun h (Pi.single ⟨0, hm⟩ 1)
  have h2 : typeVal β (s + L) m y (Pi.single ⟨0, hm⟩ 1) = 1 := by
    rw [typeVal_single, Nat.mul_zero, xVal_eq, Xpoly_zero, eval_one]
  exact one_ne_zero (h2.symm.trans h1)

omit [CharP B 2] [Module (ZMod 2) B] in
/-- The upper functional of `shiftPoint β s L m y` on the table with one entry `1`, at lane
`lam` and index `i`. -/
theorem evalPt_shiftPoint_single (s L m : ℕ) (y : B) (lam : Fin L → Fin 2) (i : Fin m) :
    evalPt (shiftPoint β s L m y) (Pi.single lam (Pi.single i 1) : Tab L (Fin m → B)) =
      (Xpoly β (2 ^ s * (laneVal lam + 2 ^ L * i))).eval y := by
  classical
  rw [evalPt_shiftPoint, Finset.sum_eq_single lam, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · intro h
    exact absurd (Finset.mem_univ _) h
  · intro mu _ hmu
    simp [Pi.single_eq_of_ne hmu]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **One round.** Let the singles `S` of a round be at most `d · 2 ^ L` points
`shiftPoint β k (L + 1) m y`, and let `N` contain the vectors supported on the first `d + q`
coordinates. Then for a uniform set of `q` positions among `P`, the lanes of the columns at the
positions and the upper functionals of `S` are linearly dependent on the tables with entries in
`N` with probability at most `q · d · 2 ^ L / (P + 1 - q)`. -/
theorem posLaw_not_round_le (hβ : LinearIndependent (ZMod 2) fun i : Fin n => β i)
    {m d L q P k : ℕ} (hk : k + 1 < n) (hw : d + q ≤ 2 ^ n) (hm : d + q ≤ m)
    (hd : d * 2 ^ L ≤ 2 ^ (n - (k + 1))) (hP : P ≤ 2 ^ n) (h : q ≤ P)
    (N : Submodule B (Fin m → B))
    (hN : ∀ u : Fin m → B, (∀ i : Fin m, d + q ≤ (i : ℕ) → u i = 0) → u ∈ N)
    (S : Set (Point B (Fin m → B) (L + 1)))
    (hS : ∀ p ∈ S, ∃ y, p = shiftPoint β k (L + 1) m y) (hfin : S.Finite)
    (hcard : S.ncard ≤ d * 2 ^ L) :
    (posLaw P q h).toOuterMeasure {s | ¬ LinearIndependent B
        fun ψ : ↥(fixedUppers (fun a => typeVal β 0 m (posOf β s a)) S) =>
          (ψ : Dual B (Tab L (Fin m → B))).domRestrict (cube N L)} ≤
      ((q * (d * 2 ^ L) : ℕ) : ℝ≥0∞) / ((P + 1 - q : ℕ) : ℝ≥0∞) := by
  classical
  have hγ : LinearIndependent (ZMod 2) fun j : Fin (n - (k + 1)) => twistBasis β (k + 1) j :=
    linearIndependent_twistBasis β hβ hk (by omega)
  have hS' : ∀ p : Point B (Fin m → B) (L + 1), ∃ y, p ∈ S → p = shiftPoint β k (L + 1) m y :=
    fun p => by
      by_cases hp : p ∈ S
      · obtain ⟨y, hy⟩ := hS p hp
        exact ⟨y, fun _ => hy⟩
      · exact ⟨0, fun h => absurd h hp⟩
  choose yOf hyOf using hS'
  let T : Finset B := hfin.toFinset.image fun p => (Shat β (k + 1)).eval (yOf p)
  have hT : T.card ≤ d * 2 ^ L :=
    Finset.card_image_le.trans (by
      rw [← Set.ncard_eq_toFinset_card S hfin]
      exact hcard)
  let Φ : ↥T → Dual B (Tab L (Fin m → B)) := fun τ =>
    tabEv (twistBasis β (k + 1)) L m (τ : B)
  have hupper : ∀ p ∈ S, evalPt (tailPt p) =
      tabEv (twistBasis β (k + 1)) L m ((Shat β (k + 1)).eval (yOf p)) := fun p hp => by
    have e : tailPt p = shiftPoint β (k + 1) L m (yOf p) :=
      (congrArg tailPt (hyOf p hp)).trans (tailPt_shiftPoint β k L m (yOf p))
    rw [e, evalPt_shiftPoint_eq_tabEv β hβ hk]
  have hinj : ∀ i j : Fin P, bitsPoint β (i : ℕ) = bitsPoint β (j : ℕ) → i = j := fun i j hij =>
    Fin.ext (bitsPoint_inj β hβ (i.isLt.trans_le hP) (j.isLt.trans_le hP) hij)
  let Good : Finset (Fin P) → Prop := fun Q => ∃ x : Fin q → B,
    (∀ j ∈ Q, ∃ a : Fin q, (a : ℕ) < Q.card ∧ x a = bitsPoint β (j : ℕ)) ∧
      LinearIndependent B (stageFam β m d L Φ x Q.card)
  have h0 : Good ∅ := by
    refine ⟨fun _ => 0, fun j hj => absurd hj (Finset.notMem_empty j), ?_⟩
    rw [Finset.card_empty]
    exact stage_zero β (twistBasis β (k + 1)) hγ hd hm T hT _
  have hstep : ∀ Q : Finset (Fin P), Q.card < q → Good Q →
      ∃ Bad : Finset (Fin P), Bad.card ≤ d * 2 ^ L ∧
        ∀ y, y ∉ Q → y ∉ Bad → Good (insert y Q) := by
    rintro Q hQ ⟨x, hx, hli⟩
    obtain ⟨Bad, hBad, hgood⟩ := stage_step β hβ hw hm Φ x ⟨Q.card, hQ⟩ hli
      (Q.image fun j : Fin P => bitsPoint β (j : ℕ)) (by
        intro r hr
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
        exact hx j hj)
    have hRc : (Q.image fun j : Fin P => bitsPoint β (j : ℕ)).card = Q.card :=
      Finset.card_image_of_injective _ fun i j hij => hinj i j hij
    rw [hRc] at hBad
    refine ⟨Finset.univ.filter fun j : Fin P => bitsPoint β (j : ℕ) ∈ Bad, ?_,
      fun y hyQ hyB => ?_⟩
    · have h1 : (Finset.univ.filter fun j : Fin P => bitsPoint β (j : ℕ) ∈ Bad).card ≤
          Bad.card :=
        Finset.card_le_card_of_injOn (fun j : Fin P => bitsPoint β (j : ℕ))
          (fun j hj => (Finset.mem_filter.mp hj).2) fun i _ j _ hij => hinj i j hij
      have h2 : 2 ^ L * (d + Q.card) = d * 2 ^ L + 2 ^ L * Q.card := by ring
      change Bad.card + 2 ^ L * Q.card ≤ 2 ^ L * (d + Q.card) at hBad
      rw [h2] at hBad
      omega
    · have hyR : bitsPoint β (y : ℕ) ∉ Q.image fun j : Fin P => bitsPoint β (j : ℕ) :=
        fun hmem => by
          obtain ⟨j, hj, hjy⟩ := Finset.mem_image.mp hmem
          rw [hinj j y hjy] at hj
          exact hyQ hj
      have hyB' : bitsPoint β (y : ℕ) ∉ Bad := fun hmem =>
        hyB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
      have hli' := hgood _ hyR hyB'
      refine ⟨Function.update x ⟨Q.card, hQ⟩ (bitsPoint β (y : ℕ)), fun j hj => ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hyQ]
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact ⟨⟨Q.card, hQ⟩, Nat.lt_succ_self _, Function.update_self _ _ _⟩
        · obtain ⟨a, ha, hxa⟩ := hx j hj
          refine ⟨a, Nat.lt_succ_of_lt ha, ?_⟩
          rw [Function.update_of_ne (fun e => by
            rw [e] at ha
            exact lt_irrefl _ ha), hxa]
      · rw [Finset.card_insert_of_notMem hyQ]
        exact hli'
  have hmain := posLaw_not_good_le h Good (fun _ => d * 2 ^ L) h0 hstep
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hmain
  refine (prob_mono _ fun s hs => ?_).trans hmain
  intro hgood
  refine hs ?_
  obtain ⟨x, hx, hli⟩ := hgood
  rw [s.2] at hli
  let g : (Fin q × (Fin L → Fin 2)) ⊕ ↥T → Dual B (Tab L (Fin m → B)) :=
    Sum.elim (fun p => openColumn (slotRow β m d x q p.1) p.2) Φ
  have hcube : cube (lowSub (B := B) m (d + q)) L ≤ cube N L := fun t ht =>
    Submodule.mem_pi.mpr fun lam hl => hN _ (Submodule.mem_pi.mp ht lam hl)
  have hli2 : LinearIndependent B fun j => (g j).domRestrict (cube N L) :=
    linearIndependent_domRestrict_mono hcube g hli
  refine linearIndependent_subtype_of_subset_range
    (fun φ : Dual B (Tab L (Fin m → B)) => φ.domRestrict (cube N L)) g ?_ hli2
  rintro φ (⟨⟨a, lam⟩, rfl⟩ | ⟨p, hp, rfl⟩)
  · obtain ⟨a', -, ha'⟩ := hx (s.1.orderEmbOfFin s.2 a) (Finset.orderEmbOfFin_mem _ _ _)
    refine ⟨.inl (a', lam), ?_⟩
    change openColumn (slotRow β m d x q a') lam = openColumn (typeVal β 0 m (posOf β s a)) lam
    rw [slotRow_of_lt β a'.isLt, ha', typeVal_zero]
    rfl
  · exact ⟨.inr ⟨(Shat β (k + 1)).eval (yOf p),
      Finset.mem_image.mpr ⟨p, hfin.mem_toFinset.mpr hp, rfl⟩⟩, (hupper p hp).symm⟩

/-- **All the rounds.** Let the singles `S` be points `shiftPoint β k L m y`, at most
`d · 2 ^ (L - 1)` of them, with `d · 2 ^ (k + L) ≤ 2 ^ n`. Then for a uniform set of `q`
positions among `P` the part of `Level.Good` without a coin fails with probability at most
`q · d · (2 ^ L - 1) / (P + 1 - q)`. -/
theorem posLaw_not_coinFree_le (hβ : LinearIndependent (ZMod 2) fun i : Fin n => β i)
    {m d q P : ℕ} (hw : d + q ≤ 2 ^ n) (hm : d + q ≤ m) (hm0 : 0 < m) (hP : P ≤ 2 ^ n)
    (h : q ≤ P) (N : Submodule B (Fin m → B))
    (hN : ∀ u : Fin m → B, (∀ i : Fin m, d + q ≤ (i : ℕ) → u i = 0) → u ∈ N) :
    ∀ (L k : ℕ) (S : Set (Point B (Fin m → B) L)), k + L < n → d * 2 ^ (k + L) ≤ 2 ^ n →
      (∀ p ∈ S, ∃ y, p = shiftPoint β k L m y) → S.Finite → S.ncard * 2 ≤ d * 2 ^ L →
      (posLaw P q h).toOuterMeasure
          {s | ¬ CoinFree N (fun a => typeVal β 0 m (posOf β s a)) S} ≤
        ((q * (d * (2 ^ L - 1)) : ℕ) : ℝ≥0∞) / ((P + 1 - q : ℕ) : ℝ≥0∞)
  | 0, _, _, _, _, _, _, _ => by
    simp [CoinFree]
  | L + 1, k, S, hkL, hdn, hS, hfin, hcard => by
    have hsub : {s : PosSet P q | ¬ CoinFree N (fun a => typeVal β 0 m (posOf β s a)) S} ⊆
        {s | ¬ LinearIndependent B
          fun ψ : ↥(fixedUppers (fun a => typeVal β 0 m (posOf β s a)) S) =>
            (ψ : Dual B (Tab L (Fin m → B))).domRestrict (cube N L)} ∪
        {s | ¬ CoinFree N (fun a => typeVal β 0 m (posOf β s a)) (carryFixed S)} :=
      fun s hs => by
        by_contra hno
        rw [Set.mem_union, not_or] at hno
        exact hs ⟨not_not.mp hno.1, not_not.mp hno.2⟩
    refine (prob_mono _ hsub).trans ((prob_union_le _ _ _).trans ?_)
    have hpow : d * 2 ^ (L + 1) = d * 2 ^ L * 2 := by ring
    have h1 := posLaw_not_round_le β hβ (k := k) (L := L) (by omega) hw hm
      (le_two_pow_sub (by omega) (by rwa [show k + 1 + L = k + (L + 1) by omega])) hP h N hN
      S hS hfin (by omega)
    have hS0 : ∀ p ∈ S, p.2 ≠ 0 := fun p hp => by
      obtain ⟨y, rfl⟩ := hS p hp
      exact snd_shiftPoint_ne_zero β k (L + 1) hm0 y
    have hhalf := ncard_carryFixed_le_half hfin hS0
    have h2 := posLaw_not_coinFree_le hβ hw hm hm0 hP h N hN L (k + 1) (carryFixed S)
      (by omega) (by rwa [show k + 1 + L = k + (L + 1) by omega])
      (fun p hp => by
        obtain ⟨p₀, hp₀, rfl⟩ := carryFixed_subset S hp
        obtain ⟨y, rfl⟩ := hS p₀ hp₀
        exact ⟨y, tailPt_shiftPoint β k L m y⟩)
      (carryFixed_finite hfin) (by omega)
    refine (add_le_add h1 h2).trans_eq ?_
    rw [ENNReal.div_add_div_same]
    congr 1
    have h3 : 2 ^ L + (2 ^ L - 1) = 2 ^ (L + 1) - 1 := by
      have := Nat.one_le_two_pow (n := L)
      rw [pow_succ]
      omega
    rw [← Nat.cast_add, ← Nat.mul_add, ← Nat.mul_add, h3]

/-- **The first round only.** If no two singles have the same value of `Shat β 1`, no single is
carried to a later round, and the bound is that of the first round:
`q · d · 2 ^ (L - 1) / (P + 1 - q)`. -/
theorem posLaw_not_coinFree_le_of_no_pair
    (hβ : LinearIndependent (ZMod 2) fun i : Fin n => β i) {m d q P : ℕ} (hw : d + q ≤ 2 ^ n)
    (hm : d + q ≤ m) (hm0 : 0 < m) (hP : P ≤ 2 ^ n) (h : q ≤ P) (N : Submodule B (Fin m → B))
    (hN : ∀ u : Fin m → B, (∀ i : Fin m, d + q ≤ (i : ℕ) → u i = 0) → u ∈ N) (L : ℕ)
    (hL : L < n) (hdn : d * 2 ^ L ≤ 2 ^ n) {q₀ : ℕ} (p₀ : Fin q₀ → B)
    (hcard : q₀ * 2 ≤ d * 2 ^ L)
    (hpair : ¬ ∃ a a', a ≠ a' ∧ (Shat β 1).eval (p₀ a) = (Shat β 1).eval (p₀ a')) :
    (posLaw P q h).toOuterMeasure
        {s | ¬ CoinFree N (fun a => typeVal β 0 m (posOf β s a))
          (Set.range fun a => shiftPoint β 0 L m (p₀ a))} ≤
      ((q * (d * 2 ^ (L - 1)) : ℕ) : ℝ≥0∞) / ((P + 1 - q : ℕ) : ℝ≥0∞) := by
  classical
  have hfin : ∀ L' : ℕ, (Set.range fun a => shiftPoint β 0 L' m (p₀ a)).Finite := fun L' =>
    Set.finite_range _
  have hnc : ∀ L' : ℕ, (Set.range fun a => shiftPoint β 0 L' m (p₀ a)).ncard ≤ q₀ := fun L' =>
    (Set.ncard_le_ncard (s := Set.range fun a => shiftPoint β 0 L' m (p₀ a))
      (t := (fun a => shiftPoint β 0 L' m (p₀ a)) '' Set.univ) (by rw [Set.image_univ])
      (Set.toFinite _)).trans ((Set.ncard_image_le (Set.toFinite _)).trans (by simp))
  rcases L with _ | L
  · simp [CoinFree]
  rcases L with _ | L
  · have h1 := posLaw_not_coinFree_le β hβ hw hm hm0 hP h N hN 1 0 _ (by omega)
      (by simpa using hdn) (fun p hp => by
        obtain ⟨a, rfl⟩ := hp
        exact ⟨_, rfl⟩) (hfin 1) ((Nat.mul_le_mul_right 2 (hnc 1)).trans hcard)
    simpa using h1
  · have hce : carryFixed (Set.range fun a => shiftPoint β 0 (L + 1 + 1) m (p₀ a)) = ∅ := by
      by_contra hne
      obtain ⟨_, p, ⟨⟨a, rfl⟩, p', ⟨a', rfl⟩, heq, hdir⟩, -⟩ := Set.nonempty_iff_ne_empty.mpr hne
      refine hpair ⟨a, a', fun e => hdir (by rw [e]), ?_⟩
      let lam₁ : Fin (L + 1) → Fin 2 := fun b => if (b : ℕ) = 0 then 1 else 0
      have hlam : laneVal lam₁ = 1 := by
        rw [laneVal, Finset.sum_eq_single (0 : Fin (L + 1))]
        · simp [lam₁]
        · intro b _ hb
          simp [lam₁, hb]
        · intro h0
          exact absurd (Finset.mem_univ _) h0
      have hval : ∀ y : B, evalPt (tailPt (shiftPoint β 0 (L + 1 + 1) m y))
          (Pi.single lam₁ (Pi.single ⟨0, hm0⟩ 1) : Tab (L + 1) (Fin m → B)) =
          (Shat β 1).eval y := fun y => by
        rw [tailPt_shiftPoint, evalPt_shiftPoint_single, hlam, ← Xpoly_two_pow]
        simp
      rw [← hval (p₀ a), ← hval (p₀ a'), heq]
    have hsub : {s : PosSet P q | ¬ CoinFree N (fun a => typeVal β 0 m (posOf β s a))
          (Set.range fun a => shiftPoint β 0 (L + 1 + 1) m (p₀ a))} ⊆
        {s | ¬ LinearIndependent B
          fun ψ : ↥(fixedUppers (fun a => typeVal β 0 m (posOf β s a))
              (Set.range fun a => shiftPoint β 0 (L + 1 + 1) m (p₀ a))) =>
            (ψ : Dual B (Tab (L + 1) (Fin m → B))).domRestrict (cube N (L + 1))} :=
      fun s hs hli => by
        refine hs ⟨hli, ?_⟩
        rw [hce]
        refine coinFree_empty N _ ?_ _
        have h1 := linearIndependent_evalFun_domRestrict β hβ hw hm N hN (posOf β s)
          (posOf_injective β hβ hP s) (by simp)
        simpa only [typeVal_zero] using h1
    refine (prob_mono _ hsub).trans ?_
    have hpow : d * 2 ^ (L + 1 + 1) = d * 2 ^ (L + 1) * 2 := by ring
    have h1 := posLaw_not_round_le β hβ (k := 0) (L := L + 1) (by omega) hw hm
      (le_two_pow_sub (by omega) (by rwa [show 0 + 1 + (L + 1) = L + 1 + 1 by omega])) hP h N
      hN _ (fun p hp => by
        obtain ⟨a, rfl⟩ := hp
        exact ⟨_, rfl⟩) (hfin _) (by
        have := hnc (L + 1 + 1)
        omega)
    exact h1

end Rounds

/-! ## The bound -/

section Bound

variable {B : Type*} [Field B] [CharP B 2] [Module (ZMod 2) B] (β : ℕ → B) {G : Geometry}

/-- **The part of `Level.Good` at level 1 without a coin fails with probability at most
`E · 2 ^ (lanes₁ - 1) + P₂ · E · (2 ^ (lanes₁ - 1) - 1)` over the opened positions**, where
`E = queries₁ · d / (N₁ + 1 - queries₁)` and
`P₂ = (queries₀ · (queries₀ - 1) / 2) / (N₀ + 1 - queries₀)`. Conditions: the basis elements
`β 0, …, β (n - 1)` are linearly independent over `ZMod 2`; `d + queries₁ ≤ finalWords` and
`lowFinal S` contains the final vectors supported on the first `d + queries₁` coordinates;
`queries₀ * 2 ≤ d * 2 ^ lanes₁` (`hroom`) and `0 < queries₀`; and the sizes fit in `2 ^ n`.
**`d` is free**: the bound grows with it, so the least `d` with `hroom` is the best choice.
Nothing is assumed about the positions, and nothing about the basis beyond its independence.
The set is the one for all the singles of level 0. At `lanes₁ = 0` the set is empty and the
bound is `E`, not sharp. -/
theorem coinFreeBad_degree_prob_le (S : Placement G) {n : ℕ}
    (hβ : LinearIndependent (ZMod 2) fun i : Fin n => β i) {d : ℕ} (hL : G.lanes₁ < n)
    (h1n : 1 < n) (hdn : d * 2 ^ G.lanes₁ ≤ 2 ^ n) (hdq : d + G.queries₁ ≤ 2 ^ n)
    (hdm : d + G.queries₁ ≤ G.finalWords)
    (hN : ∀ u : Final B G,
      (∀ i : Fin G.finalWords, d + G.queries₁ ≤ (i : ℕ) → u i = 0) → u ∈ lowFinal S)
    (N₀ N₁ : ℕ) (h₀ : G.queries₀ ≤ N₀) (h₁ : G.queries₁ ≤ N₁) (hN₀ : N₀ ≤ 2 ^ n)
    (hN₁ : N₁ ≤ 2 ^ n) (hq₀ : 0 < G.queries₀) (hroom : G.queries₀ * 2 ≤ d * 2 ^ G.lanes₁) :
    (patternLaw N₀ N₁ h₀ h₁).toOuterMeasure (coinFreeBad β S N₀ N₁) ≤
      ((G.queries₁ * (d * 2 ^ (G.lanes₁ - 1)) : ℕ) : ℝ≥0∞) /
          ((N₁ + 1 - G.queries₁ : ℕ) : ℝ≥0∞) +
        ((G.queries₀ * (G.queries₀ - 1) / 2 : ℕ) : ℝ≥0∞) /
            ((N₀ + 1 - G.queries₀ : ℕ) : ℝ≥0∞) *
          (((G.queries₁ * (d * (2 ^ (G.lanes₁ - 1) - 1)) : ℕ) : ℝ≥0∞) /
            ((N₁ + 1 - G.queries₁ : ℕ) : ℝ≥0∞)) := by
  classical
  have hd0 : 0 < d := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, Nat.zero_mul] at hroom
    omega
  have hm0 : 0 < G.finalWords := by omega
  -- No two positions of a set have the same value of `Shat β 1`.
  let Good : Finset (Fin N₀) → Prop := fun Q => ∀ j ∈ Q, ∀ j' ∈ Q, j ≠ j' →
    (Shat β 1).eval (bitsPoint β (j : ℕ)) ≠ (Shat β 1).eval (bitsPoint β (j' : ℕ))
  have hpt : ∀ i j : Fin N₀, i ≠ j → bitsPoint β (i : ℕ) ≠ bitsPoint β (j : ℕ) :=
    fun i j hij e => hij (Fin.ext
      (bitsPoint_inj β hβ (i.isLt.trans_le hN₀) (j.isLt.trans_le hN₀) e))
  have hA : (posLaw N₀ G.queries₀ h₀).toOuterMeasure {s | ¬ Good s.1} ≤
      ((G.queries₀ * (G.queries₀ - 1) / 2 : ℕ) : ℝ≥0∞) /
        ((N₀ + 1 - G.queries₀ : ℕ) : ℝ≥0∞) := by
    have hmain := posLaw_not_good_le h₀ Good (fun t => t)
      (fun j hj => absurd hj (Finset.notMem_empty j)) fun Q _ hQ => by
        let Bad : Finset (Fin N₀) := Finset.univ.filter fun y => y ∉ Q ∧ ∃ j ∈ Q,
          (Shat β 1).eval (bitsPoint β (y : ℕ)) = (Shat β 1).eval (bitsPoint β (j : ℕ))
        have hBad : ∀ y ∈ Bad, ∃ j ∈ Q,
            (Shat β 1).eval (bitsPoint β (y : ℕ)) = (Shat β 1).eval (bitsPoint β (j : ℕ)) :=
          fun y hy => (Finset.mem_filter.mp hy).2.2
        have hBadQ : ∀ y ∈ Bad, y ∉ Q := fun y hy => (Finset.mem_filter.mp hy).2.1
        refine ⟨Bad, ?_, fun y hyQ hyB j hj j' hj' hjj => ?_⟩
        · have : Nonempty (Fin N₀) := ⟨⟨0, by omega⟩⟩
          choose! f hfQ hfeq using hBad
          refine Finset.card_le_card_of_injOn f (fun j hj => hfQ j hj) ?_
          intro j₁ h₁' j₂ h₂' he
          by_contra hne
          have hj₁ : j₁ ∉ Q := hBadQ j₁ h₁'
          have hj₂ : j₂ ∉ Q := hBadQ j₂ h₂'
          set c := (Shat β 1).eval (bitsPoint β ((f j₁ : Fin N₀) : ℕ)) with hc
          have hdeg : (Shat β 1 - C c).natDegree = 2 := by
            rw [natDegree_sub_C, natDegree_Shat β hβ h1n, pow_one]
          have hne0 : Shat β 1 - C c ≠ 0 := fun h0 => by
            rw [h0, natDegree_zero] at hdeg
            omega
          have hroot : ∀ j : Fin N₀, (Shat β 1).eval (bitsPoint β (j : ℕ)) = c →
              bitsPoint β (j : ℕ) ∈ (Shat β 1 - C c).roots := fun j hj => by
            rw [mem_roots hne0, IsRoot.def, eval_sub, eval_C, hj, sub_self]
          have h3 := card_le_degree_of_subset_roots (p := Shat β 1 - C c)
            (Z := {bitsPoint β (j₁ : ℕ), bitsPoint β (j₂ : ℕ),
              bitsPoint β ((f j₁ : Fin N₀) : ℕ)})
            (fun z hz => by
              have hz' : z ∈ ({bitsPoint β (j₁ : ℕ), bitsPoint β (j₂ : ℕ),
                  bitsPoint β ((f j₁ : Fin N₀) : ℕ)} : Finset B) := Finset.mem_val.mp hz
              rcases Finset.mem_insert.mp hz' with rfl | hz'
              · exact hroot j₁ (hfeq j₁ h₁')
              rcases Finset.mem_insert.mp hz' with rfl | hz'
              · exact hroot j₂ ((hfeq j₂ h₂').trans (by rw [← he]))
              · rw [Finset.mem_singleton.mp hz']
                exact hroot (f j₁) rfl)
          rw [hdeg, Finset.card_insert_of_notMem (by
            rw [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hpt _ _ hne, hpt _ _ fun e => hj₁ (e ▸ hfQ j₁ h₁')⟩),
            Finset.card_insert_of_notMem (by
              rw [Finset.mem_singleton]
              exact hpt _ _ fun e => hj₂ (e ▸ he ▸ hfQ j₂ h₂')),
            Finset.card_singleton] at h3
          omega
        · have hnb : ∀ i ∈ Q, (Shat β 1).eval (bitsPoint β (y : ℕ)) ≠
              (Shat β 1).eval (bitsPoint β (i : ℕ)) := fun i hi e =>
            hyB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyQ, i, hi, e⟩)
          rcases Finset.mem_insert.mp hj with hjy | hjQ
          · rcases Finset.mem_insert.mp hj' with hjy' | hjQ'
            · exact absurd (hjy.trans hjy'.symm) hjj
            · rw [hjy]
              exact hnb j' hjQ'
          · rcases Finset.mem_insert.mp hj' with hjy' | hjQ'
            · rw [hjy']
              exact (hnb j hjQ).symm
            · exact hQ j hjQ j' hjQ' hjj
    rw [Finset.sum_range_id] at hmain
    exact hmain
  have hnopair : ∀ s₀ : PosSet N₀ G.queries₀, s₀ ∉ {s : PosSet N₀ G.queries₀ | ¬ Good s.1} →
      ¬ ∃ a a', a ≠ a' ∧
        (Shat β 1).eval (posOf β s₀ a) = (Shat β 1).eval (posOf β s₀ a') := by
    rintro s₀ hs₀ ⟨a, a', haa, he⟩
    have hg : Good s₀.1 := not_not.mp hs₀
    exact hg _ (Finset.orderEmbOfFin_mem _ _ a) _ (Finset.orderEmbOfFin_mem _ _ a')
      (fun e => haa ((s₀.1.orderEmbOfFin s₀.2).injective e)) he
  have hpow : 2 ^ G.lanes₁ - 1 ≤ 2 ^ (G.lanes₁ - 1) + (2 ^ (G.lanes₁ - 1) - 1) := by
    obtain h | ⟨L', h⟩ : G.lanes₁ = 0 ∨ ∃ L', G.lanes₁ = L' + 1 := by
      rcases Nat.eq_zero_or_pos G.lanes₁ with h | h
      · exact Or.inl h
      · exact Or.inr ⟨G.lanes₁ - 1, by omega⟩
    · rw [h]
      simp
    · rw [h, Nat.add_sub_cancel, pow_succ]
      omega
  refine (prodLaw_prob_le_mix _ _ _ {s : PosSet N₀ G.queries₀ | ¬ Good s.1}
    (fun s₀ hs₀ => ?_) (fun s₀ _ => ?_)).trans (by gcongr)
  · exact posLaw_not_coinFree_le_of_no_pair β hβ hdq hdm hm0 hN₁ h₁ (lowFinal S) hN G.lanes₁ hL
      hdn (posOf β s₀) hroom (hnopair s₀ hs₀)
  · have h2 := posLaw_not_coinFree_le β hβ hdq hdm hm0 hN₁ h₁ (lowFinal S) hN G.lanes₁ 0
      (fixedSingles β G (posOf β s₀)) (by omega) (by simpa using hdn)
      (fun p hp => by
        obtain ⟨a, rfl⟩ := hp
        exact ⟨_, rfl⟩) (Set.finite_range _)
      ((Nat.mul_le_mul_right 2 ((Set.ncard_le_ncard
        (s := fixedSingles β G (posOf β s₀))
        (t := (fun a => shiftPoint β 0 G.lanes₁ G.finalWords (posOf β s₀ a)) '' Set.univ)
        (by rw [Set.image_univ]; rfl) (Set.toFinite _)).trans
        ((Set.ncard_image_le (Set.toFinite _)).trans (by simp)))).trans hroom)
    refine h2.trans ?_
    rw [ENNReal.div_add_div_same]
    refine ENNReal.div_le_div_right ?_ _
    rw [← Nat.cast_add, ← Nat.mul_add, ← Nat.mul_add]
    exact Nat.cast_le.mpr (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow))

/-- **The pruned singles of the public check**: the same bound for
`Prune.coinFreeBadPruned`, which is contained in `coinFreeBad`. -/
theorem coinFreeBadPruned_degree_prob_le (S : Placement G) {n : ℕ}
    (hβ : LinearIndependent (ZMod 2) fun i : Fin n => β i) {d : ℕ} (hL : G.lanes₁ < n)
    (h1n : 1 < n) (hdn : d * 2 ^ G.lanes₁ ≤ 2 ^ n) (hdq : d + G.queries₁ ≤ 2 ^ n)
    (hdm : d + G.queries₁ ≤ G.finalWords)
    (hN : ∀ u : Final B G,
      (∀ i : Fin G.finalWords, d + G.queries₁ ≤ (i : ℕ) → u i = 0) → u ∈ lowFinal S)
    (N₀ N₁ : ℕ) (h₀ : G.queries₀ ≤ N₀) (h₁ : G.queries₁ ≤ N₁) (hN₀ : N₀ ≤ 2 ^ n)
    (hN₁ : N₁ ≤ 2 ^ n) (hq₀ : 0 < G.queries₀) (hroom : G.queries₀ * 2 ≤ d * 2 ^ G.lanes₁) :
    (patternLaw N₀ N₁ h₀ h₁).toOuterMeasure (Prune.coinFreeBadPruned β S N₀ N₁) ≤
      ((G.queries₁ * (d * 2 ^ (G.lanes₁ - 1)) : ℕ) : ℝ≥0∞) /
          ((N₁ + 1 - G.queries₁ : ℕ) : ℝ≥0∞) +
        ((G.queries₀ * (G.queries₀ - 1) / 2 : ℕ) : ℝ≥0∞) /
            ((N₀ + 1 - G.queries₀ : ℕ) : ℝ≥0∞) *
          (((G.queries₁ * (d * (2 ^ (G.lanes₁ - 1) - 1)) : ℕ) : ℝ≥0∞) /
            ((N₁ + 1 - G.queries₁ : ℕ) : ℝ≥0∞)) :=
  (prob_mono _ (Prune.coinFreeBadPruned_subset β S N₀ N₁)).trans
    (coinFreeBad_degree_prob_le β S hβ hL h1n hdn hdq hdm hN N₀ N₁ h₀ h₁ hN₀ hN₁ hq₀ hroom)

end Bound

end PQZcash.Hinoki.ZK.DegreeCount
