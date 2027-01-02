module

public import PQZcash.Hinoki.ZK.GoodProbFinal
public import PQZcash.Hinoki.ZK.GoodProbRom

@[expose] public section

/-!
# The header events of the completeness bound

The bounds for the scalar part and the test of `H2` of the public check (`GoodProbScalarBound`,
`GoodProbFinal`) hold for binding points `z` that meet four conditions: two named points differ
(`hz`), their product is not `1` (`hz'`), all points differ (`hzinj`), and no
`z i ^ 2 ^ lanes₀` is the field element of a position index of level 0 (`hzp`). When
`z i ^ 2 ^ lanes₀` is an opened position the test of `H2` fails for all coins, so they are
not true for every header. Here they are events of the header, and their probability is added
to the bound. This is completeness of the retry policy. It says nothing about hiding.

## Results

* `HeaderBad`: the binding points that fail one of the four conditions.
* `headerBad_prob_le`: uniform binding points are in `HeaderBad` with probability at most
  `(n * n + 1 + n * N) / |B|`, for `n` points and `N` position indices.
* `Interactive.checkFailure_withCoins_header_le`: the late check of a game fails with
  probability at most `Pr[Bad] + ε`, when it fails with probability at most `ε` over the coins
  of the opening for every header coin outside `Bad`.
* `recovery_headerCount`: at Recovery with `2 ^ 17` positions the count is `5 + 2 ^ 18`.

`hzlaw` is the modelling hypothesis `hpts` of `recovery_pinFailure_prob_le`. It is proved for
no decoder.
-/

namespace PQZcash.Hinoki.ZK.GoodProb

open PQZcash.Oracle NovelCoins
open scoped ENNReal

section Header

variable {B : Type*} [Field B] {n : ℕ}

/-- The binding points `z` at which a condition of the bounds for the public check fails: two
points are equal, or `z i₀ * z i₁ = 1`, or some `z i ^ 2 ^ L` is the field element of a
position index below `N`. -/
def HeaderBad (β : ℕ → B) (N L : ℕ) (i₀ i₁ : Fin n) (z : Fin n → B) : Prop :=
  ¬ Function.Injective z ∨ z i₀ * z i₁ = 1 ∨ ∃ i j, j < N ∧ z i ^ 2 ^ L = bitsPoint β j

/-- Outside `HeaderBad` the binding points are pairwise distinct (`hzinj` of the module
docstring). The completeness bounds of `CoinFreeCantor`, `KeyOpeningComplete`,
`KeyOpeningSwitch` and `PruneComplete` take it from the header event this way. -/
theorem injective_of_not_headerBad {β : ℕ → B} {N L : ℕ} {i₀ i₁ : Fin n} {z : Fin n → B}
    (h : ¬ HeaderBad β N L i₀ i₁ z) : Function.Injective z :=
  not_not.mp fun h' => h (Or.inl h')

/-- Outside `HeaderBad` the two named binding points have product other than `1` (`hz'` of the
module docstring), as the same completeness bounds need. -/
theorem mul_ne_one_of_not_headerBad {β : ℕ → B} {N L : ℕ} {i₀ i₁ : Fin n} {z : Fin n → B}
    (h : ¬ HeaderBad β N L i₀ i₁ z) : z i₀ * z i₁ ≠ 1 :=
  fun h' => h (Or.inr (Or.inl h'))

/-- Outside `HeaderBad` no `z i ^ 2 ^ L` is the field element of a position index below `N`
(`hzp` of the module docstring), so the test of `H2` is not failed for every coin. -/
theorem pow_ne_bitsPoint_of_not_headerBad {β : ℕ → B} {N L : ℕ} {i₀ i₁ : Fin n}
    {z : Fin n → B} (h : ¬ HeaderBad β N L i₀ i₁ z) (i : Fin n) (j : ℕ) (hj : j < N) :
    z i ^ 2 ^ L ≠ bitsPoint β j :=
  fun h' => h (Or.inr (Or.inr ⟨i, j, hj, h'⟩))

variable [CharP B 2] [Fintype B]

/-- **Uniform binding points are in `HeaderBad` with probability at most
`(n * n + 1 + n * N) / |B|`.** Each equation `z a = z b`, `z i₀ * z i₁ = 1` and
`z i ^ 2 ^ L = c` has at most one solution in one of the points, for `i₀ ≠ i₁` and in
characteristic 2. -/
theorem headerBad_prob_le (β : ℕ → B) (N L : ℕ) (i₀ i₁ : Fin n) (hi : i₀ ≠ i₁) :
    (uniform (Fin n → B)).toOuterMeasure {z | HeaderBad β N L i₀ i₁ z} ≤
      ((n * n + 1 + n * N : ℕ) : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞)⁻¹ := by
  have h1 : (uniform (Fin n → B)).toOuterMeasure
      {z | ∃ p : Fin n × Fin n, p.1 ≠ p.2 ∧ z p.1 = z p.2} ≤
        ((∑ _p : Fin n × Fin n, 1 : ℕ) : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞)⁻¹ := by
    refine prob_exists_le _ _ _ fun p => ?_
    by_cases hp : p.1 = p.2
    · refine (prob_mono _ (t := ∅) fun z hz => hz.1 hp).trans ?_
      simp
    · refine (prob_mono _ fun z (hz : _ ∧ _) => hz.2).trans ?_
      refine coord_event_prob_le p.1 (fun f s => s = f p.2) (fun b t s => ?_) 1 fun b => ?_
      · rw [Function.update_of_ne (Ne.symm hp)]
      · exact (Set.ncard_le_one (Set.toFinite _)).mpr fun a ha c hc => ha.trans hc.symm
  have h2 : (uniform (Fin n → B)).toOuterMeasure {z | z i₀ * z i₁ = 1} ≤
      ((1 : ℕ) : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞)⁻¹ := by
    refine coord_event_prob_le i₀ (fun f s => s * f i₁ = 1) (fun b t s => ?_) 1 fun b => ?_
    · rw [Function.update_of_ne (Ne.symm hi)]
    · refine (Set.ncard_le_one (Set.toFinite _)).mpr fun a ha c hc => ?_
      rw [eq_inv_of_mul_eq_one_left ha, eq_inv_of_mul_eq_one_left hc]
  have h3 : (uniform (Fin n → B)).toOuterMeasure
      {z | ∃ q : Fin n × Fin N, z q.1 ^ 2 ^ L = bitsPoint β q.2} ≤
        ((∑ _q : Fin n × Fin N, 1 : ℕ) : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞)⁻¹ := by
    refine prob_exists_le _ _ _ fun q => ?_
    refine coord_event_prob_le q.1 (fun _ s => s ^ 2 ^ L = bitsPoint β q.2) (fun _ _ _ => Iff.rfl)
      1 fun _ => ?_
    exact (Set.ncard_le_one (Set.toFinite _)).mpr fun a ha c hc =>
      pow_two_pow_injective L (ha.trans hc.symm)
  refine (prob_mono _ ?_).trans ((prob_union_le_add _ h1 (prob_union_le_add _ h2 h3)).trans_eq ?_)
  · rintro z (hz | hz | ⟨i, j, hj, hz⟩)
    · left
      rw [Function.Injective] at hz
      push Not at hz
      obtain ⟨a, b, hab, hne⟩ := hz
      exact ⟨(a, b), hne, hab⟩
    · exact Or.inr (Or.inl hz)
    · exact Or.inr (Or.inr ⟨(i, ⟨j, hj⟩), hz⟩)
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      smul_eq_mul, mul_one]
    push_cast
    ring

end Header

/-- At Recovery with `2 ^ 17` position indices the count of `headerBad_prob_le` is
`5 + 2 ^ 18`. -/
theorem recovery_headerCount :
    Disclosures.Geometry.recovery.pins * Disclosures.Geometry.recovery.pins + 1 +
      Disclosures.Geometry.recovery.pins * 2 ^ 17 = 5 + 2 ^ 18 := by
  decide

end PQZcash.Hinoki.ZK.GoodProb

/-! ## The late check of a game, with an event of the header -/

namespace PQZcash.Hinoki.ZK.Interactive

open PQZcash.Oracle GoodProb
open scoped ENNReal

universe uRest

variable {B Stmt Wit HC Hd Pins TP TV CS Ab Pub Data Pads Words OC : Type*}
  {Rest : Hd × Pub × OC → Type uRest} [CommRing B]
  [AddCommGroup Data] [Module B Data] [AddCommGroup Pads] [Module B Pads]
  [AddCommGroup Words] [Module B Words] [AddCommGroup Pins] [Module B Pins]
  [∀ pub, AddCommGroup (Rest pub)] [∀ pub, Module B (Rest pub)]
  (G : PrefixGame B Stmt Wit HC Hd Pins TP TV CS Ab Pub Data)
  (O : OpeningLayout B Hd (Hd × Pub × OC) Data Pads Words Pins Rest) (τ : Tapes HC TP TV CS)
  (ν' : PMF OC) (good : Hd → Pins → Hd × Pub × OC → Bool) [Fintype Pads] [Fintype Pins]

/-- **The late check fails as often as the header coins are in `Bad`, plus as often as it fails over
the coins of the opening outside `Bad`.** The bound `h` is asked only for the header coins outside
the set `Bad`, whose probability under the law of the header coins is added. -/
theorem checkFailure_withCoins_header_le (x : Stmt) (Bad : Set HC) {ε : ℝ≥0∞}
    (h : ∀ hc, hc ∉ Bad → ∀ pins pub,
      ν'.toOuterMeasure {oc | good (G.header x hc) pins (G.header x hc, pub, oc) = false} ≤ ε) :
    checkFailure (G.withCoins OC) O (τ.withCoins ν') good x ≤
      τ.header.toOuterMeasure Bad + ε := by
  rw [checkFailure, Simulator.law, PMF.toOuterMeasure_map_apply]
  refine prodLaw_prob_le _ _ _ Bad fun hc hbad => ?_
  refine prodLaw_prob_le_of_forall_fst _ _ _ fun pins => ?_
  refine prodLaw_prob_le_of_forall_snd _ _ _ fun z => ?_
  refine prodLaw_prob_le_of_forall_fst _ _ _ fun cs => ?_
  cases hsim : G.sim x (G.header x hc) pins cs with
  | abort a =>
    refine (prob_mono _ (t := ∅) fun oc hoc => ?_).trans (by simp)
    obtain ⟨pub, hpub, -⟩ := checkFailed_simRun_withCoins G O good x hc pins cs oc z hoc
    rw [hsim] at hpub
    cases hpub
  | done pub =>
    refine (prob_mono _ fun oc hoc => ?_).trans (h hc hbad pins pub)
    obtain ⟨pub', hpub, hg⟩ := checkFailed_simRun_withCoins G O good x hc pins cs oc z hoc
    rw [hsim] at hpub
    cases hpub
    exact hg

end PQZcash.Hinoki.ZK.Interactive
