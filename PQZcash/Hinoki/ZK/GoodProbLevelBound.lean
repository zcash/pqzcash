module

public import PQZcash.Hinoki.ZK.GoodProbLevelStep

@[expose] public section

/-!
# `Level.Good` fails rarely, given its part without a coin

`Level.Good` is the rank condition of a level in the public predicate. This file bounds how
often it fails over uniform field coins, when the part of it that reads no coin holds
(`CoinFree`). It is completeness of the retry policy and says nothing about hiding.

## Setting

The coins `c f` of the level, the weights `h f` and the singles depend on uniform coins `f`.

* The singles are a fixed set `Sfix` and points `ptc q` read at the coin of `q`.
* DEEP point `m` of round `k` is the point `ptd k m` read at its coin.
* The fold challenge and the scalar of round `k` are the coins `cx k` and `cs k`.
* The weights are affine in two coins `cg 0`, `cg 1` (`hh`): changing `cg i` by `s` adds
  `s * κ i f` times the functional of a helper point `hp i`, read at its own coin. The helper
  points are not singles. The coins of the level and the factors `κ` do not read `cg i`.

## Results

* `good_fail_prob_le`: under `CoinFree N ρ Sfix`, bounds `d` on the roots of every point with
  a coin, a bound `e` on how often a helper point has a given direction, and `RoomL`, the
  event `κ 0 f ≠ 0 ∧ κ 1 f ≠ 0 ∧ ¬ Good …` has probability at most `goodCount … / |K|`.

Each round adds `nf + nq + e + 6 + (deep 0 + nq + 2) * d`, for `nf` fixed singles and `nq`
singles with a coin: the fold challenge and the scalar are zero (2), a single is carried by
the fold direction (`nf + nq`), a functional with a coin is in the span of the others
(`(deep 0 + nq + 2) * d`), the helper points have the same direction on the folded bit (`e`),
a half of the weights is in the span (2), and a factor `κ` vanishes after the fold (2). After
a round the singles with a coin are its DEEP points: the others are not carried.
-/

namespace PQZcash.Hinoki.ZK.GoodProb

open PQZcash.Oracle LinearMap Module Fold Peel Level
open scoped ENNReal

section Roots

variable {K : Type*} [Field K]

/-- The fold challenge at which a single with direction `a` is carried by the fold
direction. -/
theorem skew_root {t a : K} (h : skew t ![1, a] = 0) : t = -a / (1 + a) := by
  have h' : t * (1 + a) = -a := by
    simp only [skew, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    linear_combination h
  have hne : 1 + a ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h'
    have ha : a = 0 := by simpa using h'.symm
    rw [ha, add_zero] at h0
    exact one_ne_zero h0
  rw [eq_div_iff hne]
  exact h'

/-- The fold challenge at which the factor `theta` of a direction `a` vanishes. -/
theorem theta_root {t a : K} (h : theta t a = 0) : t = -1 / (1 + a) := by
  have h' : t * (1 + a) = -1 := by
    simp only [theta] at h
    linear_combination h
  have hne : 1 + a ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h'
    exact one_ne_zero (neg_eq_zero.mp h'.symm)
  rw [eq_div_iff hne]
  exact h'

omit [Field K] in
/-- One value of a coin hits a given element: `{s | s = a}` has at most one element. With
`coord_event_prob_le` it prices the events that a fold challenge or a batching scalar is `0` at
`1 / |K|`, in `good_fail_prob_le` and in `GoodProbLevelHalf.lean` and `KeyOpeningSwitch.lean`. -/
theorem ncard_setOf_eq_le_one (a : K) : {s : K | s = a}.ncard ≤ 1 := by
  rw [Set.ofPred_eq_eq_singleton, Set.ncard_singleton]

end Roots

section Weights

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- The halves of weights with a tensor point added. -/
theorem halves_add_smul_evalPt {L : ℕ} (h : Dual K (Tab (L + 1) M)) (a : K)
    (q : Point K M (L + 1)) :
    halves (h + a • evalPt q) =
      halves h + fun b => (a * (![1, q.1 0] : Fin 2 → K) b) • evalPt (tailPt q) := by
  funext b
  have h1 := halves_evalPt q b
  unfold halves at h1 ⊢
  rw [Pi.add_apply, LinearMap.add_comp, LinearMap.smul_comp, h1, smul_smul]

end Weights

section Bound

variable {K M ι σ : Type*} [Field K] [Fintype K] [AddCommGroup M] [Module K M]
  [Module.Finite K M] [Fintype ι] [Fintype σ] [DecidableEq σ]

/-- The count of `good_fail_prob_le`: at each round, with `nq` singles with a coin and `nf`
fixed singles, `nf + nq + e + 6 + (deep 0 + nq + 2) * d`. After a round the singles with a
coin are its DEEP points. -/
def goodCount (d e nf : ℕ) : {L : ℕ} → (Fin L → ℕ) → ℕ → ℕ
  | 0, _, _ => 0
  | _ + 1, deep, nq =>
      (nf + nq + e + 6 + (deep 0 + nq + 2) * d) + goodCount d e nf (Fin.tail deep) (deep 0)

/-- At every round of a level the opened lanes of `q` columns, `nf` fixed singles, the DEEP
points of the round, the `nq` singles with a coin and the two helper points are at most as
many as the dimension `2 ^ L * dimN` of the tables. -/
def RoomL (q dimN nf : ℕ) : {L : ℕ} → (Fin L → ℕ) → ℕ → Prop
  | 0, _, _ => True
  | L + 1, deep, nq =>
      q * 2 ^ L + nf + (deep 0 + nq + 2) ≤ 2 ^ L * dimN ∧ RoomL q dimN nf (Fin.tail deep) (deep 0)

/-- **`Level.Good` fails with probability at most `goodCount d e nf deep nq / |K|`, given its
part without a coin.** The setting is that of the module docstring. Conditions: the coins of
the points are different, and different from the coins `cx` of the fold challenges and the
two coins `cg` (`hcoin`, `hcx`, `hcg`); the level does not read `cg`, and the weights are
affine in them (`hcinv`, `hκinv`, `hh`); `Sfix` has at most `nf` points and `CoinFree` holds
for it; every point with a coin has at most `d` roots (`RootsFrom`); a helper point has a
given direction on a bit for at most `e` coins; and the family of every round fits in the
dimension (`RoomL`). The event bounded is `κ 0 f ≠ 0 ∧ κ 1 f ≠ 0 ∧ ¬ Good …`. -/
theorem good_fail_prob_le (N : Submodule K M) (ρ : ι → Dual K M) (d e nf : ℕ) :
    ∀ {L : ℕ} {deep : Fin L → ℕ} (c : (σ → K) → Coins K M L deep)
      (h : (σ → K) → Dual K (Tab L M)) (κ : Fin 2 → (σ → K) → K) (Sfix : Set (Point K M L))
      (Qc : Type) [Fintype Qc] (ptc : Qc → K → Point K M L)
      (ptd : (k : Fin L) → Fin (deep k) → K → Point K M L) (hp : Fin 2 → K → Point K M L)
      (coin : Qc ⊕ (Σ k : Fin L, Fin (deep k)) ⊕ Fin 2 → σ) (cx cs : Fin L → σ)
      (cg : Fin 2 → σ),
      Function.Injective coin → (∀ k j, cx k ≠ coin j) → (∀ i j, cg i ≠ coin j) →
      (∀ f k, (c f).x k = f (cx k)) → (∀ f k, (c f).scale k = f (cs k)) →
      (∀ f k m, ((c f).dir k m, (c f).base k m) = ptd k m (f (coin (.inr (.inl ⟨k, m⟩))))) →
      (∀ f i t, c (Function.update f (cg i) t) = c f) →
      (∀ f i j t, κ j (Function.update f (cg i) t) = κ j f) →
      (∀ f i t, h (Function.update f (cg i) t) =
        h f + ((t - f (cg i)) * κ i f) • evalPt (hp i (f (coin (.inr (.inr i)))))) →
      Sfix.Finite → Sfix.ncard ≤ nf → CoinFree N ρ Sfix → (∀ q, RootsFrom d 1 (ptc q)) →
      (∀ (k : Fin L) (m : Fin (deep k)), RootsFrom d ((k : ℕ) + 1) (ptd k m)) →
      (∀ i, RootsFrom d 1 (hp i)) →
      (∀ i (b : Fin L) (a : K), {t | (hp i t).1 b = a}.ncard ≤ e) →
      RoomL (Fintype.card ι) (finrank K ↥N) nf deep (Fintype.card Qc) →
      (uniform (σ → K)).toOuterMeasure
          {f | κ 0 f ≠ 0 ∧ κ 1 f ≠ 0 ∧ ¬ Good N ρ (c f) (h f)
            (Sfix ∪ Set.range fun q => ptc q (f (coin (.inl q))))} ≤
        ((goodCount d e nf deep (Fintype.card Qc) : ℕ) : ℝ≥0∞) *
          (Fintype.card K : ℝ≥0∞)⁻¹ := by
  intro L
  induction L with
  | zero =>
    intro deep c h κ Sfix Qc _ ptc ptd hp coin cx cs cg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    refine (prob_mono _ (t := ∅) fun f hf => hf.2.2 ?_).trans (by simp)
    rw [Good]
    trivial
  | succ L ih =>
    intro deep c h κ Sfix Qc _ ptc ptd hp coin cx cs cg hcoin hcx hcg hxc hsc hptd hcinv hκinv
      hh hfin hnf hfix hQ hD hH hdir hroom
    classical
    have : Fintype ↥(fixedUppers ρ Sfix) := (fixedUppers_finite ρ hfin).fintype
    rw [CoinFree] at hfix
    obtain ⟨hfix1, hfix2⟩ := hfix
    obtain ⟨hroom1, hroom2⟩ := hroom
    -- The points of the round at the coins `f`.
    let ph : Fin 2 → σ := fun i => coin (.inr (.inr i))
    have hphne : ph 1 ≠ ph 0 := fun e => by simpa using hcoin e
    let pcf : (σ → K) → Qc → Point K M (L + 1) := fun f q => ptc q (f (coin (.inl q)))
    let hpf : (σ → K) → Fin 2 → Point K M (L + 1) := fun f i => hp i (f (ph i))
    let av : (σ → K) → Fin 2 → K := fun f i => (hpf f i).1 0
    let wr : (σ → K) → Fin 2 → Dual K ↥(cube N L) := fun f i =>
      (evalPt (tailPt (hpf f i))).domRestrict (cube N L)
    let w₁ : (σ → K) → Fin (deep 0) ⊕ Qc → Dual K (Tab L M) := fun f =>
      Sum.elim (fun m => evalPt (deepPt (c f) m)) fun q => evalPt (tailPt (pcf f q))
    let u : (σ → K) → ↥(fixedUppers ρ Sfix) ⊕ (Fin (deep 0) ⊕ Qc) → Dual K ↥(cube N L) :=
      fun f => roundFam N ρ Sfix (w₁ f)
    let Φ : (σ → K) → ↥(fixedUppers ρ Sfix) ⊕ ((Fin (deep 0) ⊕ Qc) ⊕ Fin 2) →
        Dual K ↥(cube N L) := fun f =>
      roundFam N ρ Sfix (Sum.elim (w₁ f) fun i => evalPt (tailPt (hpf f i)))
    let gr : (σ → K) → Fin 2 → Dual K ↥(cube N L) := fun f b =>
      (halves (h f) b).domRestrict (cube N L)
    let v₀ : (σ → K) → Dual K ↥(cube N L) := fun f => av f 0 • gr f 0 - gr f 1
    let v₁ : (σ → K) → Dual K ↥(cube N L) := fun f => av f 1 • gr f 0 - gr f 1
    -- What the independence of `Φ` gives.
    have hΦu : ∀ f, LinearIndependent K (Φ f) → LinearIndependent K (u f) := fun f hA => by
      have h1 := hA.comp (Sum.map _root_.id Sum.inl)
        (Function.Injective.sumMap Function.injective_id Sum.inl_injective)
      convert h1 using 1
      funext i
      rcases i with ψ | j <;> rfl
    have hΦ0 : ∀ f, LinearIndependent K (Φ f) →
        wr f 0 ∉ Submodule.span K (Set.range (u f)) := fun f hA hmem => by
      have h1 := hA.notMem_span_image (s := {i | i ≠ Sum.inr (Sum.inr 0)})
        (x := Sum.inr (Sum.inr 0)) (by simp)
      refine h1 (Submodule.span_mono ?_ hmem)
      rintro _ ⟨j, rfl⟩
      exact ⟨Sum.map _root_.id Sum.inl j, by rcases j with ψ | j <;> simp,
        by rcases j with ψ | j <;> rfl⟩
    have hΦ1 : ∀ f, LinearIndependent K (Φ f) →
        wr f 1 ∉ Submodule.span K (insert (wr f 0) (Set.range (u f))) := fun f hA hmem => by
      have h1 := hA.notMem_span_image (s := {i | i ≠ Sum.inr (Sum.inr 1)})
        (x := Sum.inr (Sum.inr 1)) (by simp)
      refine h1 (Submodule.span_mono ?_ hmem)
      rintro _ (rfl | ⟨j, rfl⟩)
      · exact ⟨Sum.inr (Sum.inr 0), by simp, rfl⟩
      · exact ⟨Sum.map _root_.id Sum.inl j, by rcases j with ψ | j <;> simp,
          by rcases j with ψ | j <;> rfl⟩
    -- The coins `cg` are read by the weights only.
    have hupd : ∀ (f : σ → K) (i : Fin 2) (t : K) j,
        Function.update f (cg i) t (coin j) = f (coin j) := fun f i t j =>
      Function.update_of_ne (hcg i j).symm t f
    have hpcf : ∀ f i t, pcf (Function.update f (cg i) t) = pcf f := fun f i t =>
      funext fun q => by
        show ptc q _ = ptc q _
        rw [hupd]
    have hhpf : ∀ f i t, hpf (Function.update f (cg i) t) = hpf f := fun f i t =>
      funext fun j => by
        show hp j _ = hp j _
        rw [hupd]
    have hav : ∀ f i t, av (Function.update f (cg i) t) = av f := fun f i t => by
      show (fun j => (hpf (Function.update f (cg i) t) j).1 0) = _
      rw [hhpf]
    have hwr : ∀ f i t, wr (Function.update f (cg i) t) = wr f := fun f i t => by
      show (fun j => (evalPt (tailPt (hpf (Function.update f (cg i) t) j))).domRestrict
        (cube N L)) = _
      rw [hhpf]
    have hw₁ : ∀ f i t, w₁ (Function.update f (cg i) t) = w₁ f := fun f i t => by
      show Sum.elim (fun m => evalPt (deepPt (c (Function.update f (cg i) t)) m))
        (fun q => evalPt (tailPt (pcf (Function.update f (cg i) t) q))) = _
      rw [hcinv, hpcf]
    have hu : ∀ f i t, u (Function.update f (cg i) t) = u f := fun f i t => by
      show roundFam N ρ Sfix (w₁ (Function.update f (cg i) t)) = _
      rw [hw₁]
    have hΦinv : ∀ f i t, Φ (Function.update f (cg i) t) = Φ f := fun f i t => by
      show roundFam N ρ Sfix (Sum.elim (w₁ (Function.update f (cg i) t))
        fun j => evalPt (tailPt (hpf (Function.update f (cg i) t) j))) = _
      rw [hw₁, hhpf]
    have hgr : ∀ f i t b, gr (Function.update f (cg i) t) b =
        gr f b + ((t - f (cg i)) * κ i f * (![1, av f i] : Fin 2 → K) b) • wr f i := by
      intro f i t b
      show (halves (h (Function.update f (cg i) t)) b).domRestrict (cube N L) = _
      rw [hh, halves_add_smul_evalPt]
      rfl
    have hv₀1 : ∀ f t, v₀ (Function.update f (cg 1) t) =
        v₀ f + ((t - f (cg 1)) * κ 1 f * (av f 0 - av f 1)) • wr f 1 := by
      intro f t
      show av (Function.update f (cg 1) t) 0 • gr (Function.update f (cg 1) t) 0 -
        gr (Function.update f (cg 1) t) 1 = av f 0 • gr f 0 - gr f 1 + _
      rw [hav, hgr, hgr]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      module
    have hv₀0 : ∀ f t, v₀ (Function.update f (cg 0) t) = v₀ f := by
      intro f t
      show av (Function.update f (cg 0) t) 0 • gr (Function.update f (cg 0) t) 0 -
        gr (Function.update f (cg 0) t) 1 = av f 0 • gr f 0 - gr f 1
      rw [hav, hgr, hgr]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      module
    have hv₁0 : ∀ f t, v₁ (Function.update f (cg 0) t) =
        v₁ f + ((t - f (cg 0)) * κ 0 f * (av f 1 - av f 0)) • wr f 0 := by
      intro f t
      show av (Function.update f (cg 0) t) 1 • gr (Function.update f (cg 0) t) 0 -
        gr (Function.update f (cg 0) t) 1 = av f 1 • gr f 0 - gr f 1 + _
      rw [hav, hgr, hgr]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      module
    -- The events of the round.
    have hB1 : (uniform (σ → K)).toOuterMeasure {f | f (cx 0) = 0} ≤
        ((1 : ℕ) : ℝ≥0∞) * (Fintype.card K : ℝ≥0∞)⁻¹ :=
      coord_event_prob_le (cx 0) (fun _ s => s = 0) (fun _ _ _ => Iff.rfl) 1 fun _ =>
        ncard_setOf_eq_le_one 0
    have hB2 : (uniform (σ → K)).toOuterMeasure {f | f (cs 0) = 0} ≤
        ((1 : ℕ) : ℝ≥0∞) * (Fintype.card K : ℝ≥0∞)⁻¹ :=
      coord_event_prob_le (cs 0) (fun _ s => s = 0) (fun _ _ _ => Iff.rfl) 1 fun _ =>
        ncard_setOf_eq_le_one 0
    have hB3 : (uniform (σ → K)).toOuterMeasure
        {f | ∃ p ∈ Sfix, skew (f (cx 0)) ![1, p.1 0] = 0} ≤
        (nf : ℝ≥0∞) * (Fintype.card K : ℝ≥0∞)⁻¹ := by
      refine coord_event_prob_le (cx 0) (fun _ s => ∃ p ∈ Sfix, skew s ![1, p.1 0] = 0)
        (fun _ _ _ => Iff.rfl) nf fun _ => ?_
      refine (Set.ncard_le_ncard
        (t := (fun p : Point K M (L + 1) => -(p.1 0) / (1 + p.1 0)) '' Sfix) ?_
        (hfin.image _)).trans ((Set.ncard_image_le hfin).trans hnf)
      rintro s ⟨p, hp', hs⟩
      exact ⟨p, hp', (skew_root hs).symm⟩
    have hB4 : (uniform (σ → K)).toOuterMeasure
        {f | ∃ q, skew (f (cx 0)) ![1, (pcf f q).1 0] = 0} ≤
        ((∑ _q : Qc, 1 : ℕ) : ℝ≥0∞) * (Fintype.card K : ℝ≥0∞)⁻¹ := by
      refine prob_exists_le _ _ _ fun q => ?_
      refine coord_event_prob_le (cx 0) (fun f s => skew s ![1, (pcf f q).1 0] = 0)
        (fun b t s => ?_) 1 fun b => ?_
      · show skew s ![1, (ptc q (Function.update b (cx 0) t (coin (.inl q)))).1 0] = 0 ↔ _
        rw [Function.update_of_ne (hcx 0 _).symm]
      · exact (Set.ncard_le_one (Set.toFinite _)).mpr fun s hs s' hs' =>
          (skew_root hs).trans (skew_root hs').symm
    -- The functionals with a coin are not in the span of the others.
    let F : ↥(fixedUppers ρ Sfix) → Dual K ↥(cube N L) := fun ψ =>
      (ψ : Dual K (Tab L M)).domRestrict (cube N L)
    let coinP : (Fin (deep 0) ⊕ Qc) ⊕ Fin 2 → σ :=
      Sum.elim (Sum.elim (fun m => coin (.inr (.inl ⟨0, m⟩))) fun q => coin (.inl q)) ph
    let ψP : (Fin (deep 0) ⊕ Qc) ⊕ Fin 2 → K → Dual K ↥(cube N L) := fun j t =>
      (evalPt (tailPt (Sum.elim (Sum.elim (fun m => ptd 0 m) ptc) hp j t))).domRestrict
        (cube N L)
    have hcoinP : Function.Injective coinP := by
      rintro ((m | q) | i) ((m' | q') | i') e
      · have := hcoin e
        simp only [Sum.inr.injEq, Sum.inl.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at this
        rw [this]
      · exact absurd (hcoin e) (by simp)
      · exact absurd (hcoin e) (by simp)
      · exact absurd (hcoin e) (by simp)
      · have := hcoin e
        simp only [Sum.inl.injEq] at this
        rw [this]
      · exact absurd (hcoin e) (by simp)
      · exact absurd (hcoin e) (by simp)
      · exact absurd (hcoin e) (by simp)
      · have := hcoin e
        simp only [Sum.inr.injEq] at this
        rw [this]
    have hcardF : Fintype.card ↥(fixedUppers ρ Sfix) ≤ Fintype.card ι * 2 ^ L + nf := by
      rw [← Set.toFinset_card, ← Set.ncard_eq_toFinset_card']
      exact (ncard_fixedUppers_le ρ hfin).trans (Nat.add_le_add_left hnf _)
    have h5 : (uniform (σ → K)).toOuterMeasure
        {f | ¬ LinearIndependent K (Sum.elim F fun j => ψP j (f (coinP j)))} ≤
        ((Fintype.card ((Fin (deep 0) ⊕ Qc) ⊕ Fin 2) * d : ℕ) : ℝ≥0∞) *
          (Fintype.card K : ℝ≥0∞)⁻¹ := by
      refine indep_extend_fail_prob_le_of_finrank F hfix1 coinP hcoinP ψP d ?_ ?_
      · rw [finrank_cube]
        simp only [Fintype.card_sum, Fintype.card_fin]
        omega
      · intro j v hv
        have hv' : (v : Tab L M) ≠ 0 := fun e => hv (Subtype.ext e)
        have hsupp : ∀ lam : Fin (L + 1) → Fin 2,
            (∃ b : Fin (L + 1), (b : ℕ) < 1 ∧ lam b = 1) →
              tailEmb K L (v : Tab L M) lam = 0 := by
          rintro lam ⟨b, hb, hlam⟩
          have hb0 : b = 0 := Fin.ext (Nat.lt_one_iff.mp hb)
          have h1 : lam 0 = 1 := hb0 ▸ hlam
          simp [tailEmb_apply, h1]
        rcases j with (m | q) | i
        · have := hD 0 m (tailEmb K L (v : Tab L M)) (tailEmb_ne_zero L hv') hsupp
          simpa only [ψP, LinearMap.domRestrict_apply, Sum.elim_inl, evalPt_tailPt] using this
        · have := hQ q (tailEmb K L (v : Tab L M)) (tailEmb_ne_zero L hv') hsupp
          simpa only [ψP, LinearMap.domRestrict_apply, Sum.elim_inl, Sum.elim_inr,
            evalPt_tailPt] using this
        · have := hH i (tailEmb K L (v : Tab L M)) (tailEmb_ne_zero L hv') hsupp
          simpa only [ψP, LinearMap.domRestrict_apply, Sum.elim_inr, evalPt_tailPt] using this
    have hfamily : ∀ f, (Sum.elim F fun j => ψP j (f (coinP j))) = Φ f := by
      intro f
      funext i
      rcases i with ψ | (m | q) | i
      · rfl
      · show (evalPt (tailPt (ptd 0 m (f (coin (.inr (.inl ⟨0, m⟩))))))).domRestrict
          (cube N L) = (evalPt (deepPt (c f) m)).domRestrict (cube N L)
        rw [← hptd f 0 m]
        rfl
      · rfl
      · rfl
    have hB5 : (uniform (σ → K)).toOuterMeasure {f | ¬ LinearIndependent K (Φ f)} ≤
        ((Fintype.card ((Fin (deep 0) ⊕ Qc) ⊕ Fin 2) * d : ℕ) : ℝ≥0∞) *
          (Fintype.card K : ℝ≥0∞)⁻¹ := by
      simp only [hfamily] at h5
      exact h5
    have hB6 : (uniform (σ → K)).toOuterMeasure {f | av f 0 = av f 1} ≤
        (e : ℝ≥0∞) * (Fintype.card K : ℝ≥0∞)⁻¹ := by
      refine coord_event_prob_le (ph 0) (fun f s => (hp 0 s).1 0 = (hp 1 (f (ph 1))).1 0)
        (fun b t s => ?_) e fun b => hdir 0 0 _
      rw [Function.update_of_ne hphne]
    have hB9 : ∀ i, (uniform (σ → K)).toOuterMeasure {f | theta (f (cx 0)) (av f i) = 0} ≤
        ((1 : ℕ) : ℝ≥0∞) * (Fintype.card K : ℝ≥0∞)⁻¹ := by
      intro i
      refine coord_event_prob_le (cx 0) (fun f s => theta s (av f i) = 0) (fun b t s => ?_) 1
        fun b => ?_
      · show theta s ((hp i (Function.update b (cx 0) t (ph i))).1 0) = 0 ↔ _
        rw [Function.update_of_ne (hcx 0 _).symm]
      · exact (Set.ncard_le_one (Set.toFinite _)).mpr fun s hs s' hs' =>
          (theta_root hs).trans (theta_root hs').symm
    -- The two halves of the weights.
    have hB7 : (uniform (σ → K)).toOuterMeasure
        {f | LinearIndependent K (Φ f) ∧ av f 0 ≠ av f 1 ∧ κ 1 f ≠ 0 ∧
          v₀ f ∈ Submodule.span K (insert (wr f 0) (Set.range (u f)))} ≤
        ((1 : ℕ) : ℝ≥0∞) * (Fintype.card K : ℝ≥0∞)⁻¹ := by
      rw [← div_eq_mul_inv]
      refine uniform_coord_prob_le (cg 1) _ 1 fun b => ?_
      by_cases hb : LinearIndependent K (Φ b) ∧ av b 0 ≠ av b 1 ∧ κ 1 b ≠ 0
      · obtain ⟨hA, ha, hk⟩ := hb
        have hD' : (κ 1 b * (av b 0 - av b 1)) • wr b 1 ∉
            Submodule.span K (insert (wr b 0) (Set.range (u b))) := fun hmem => by
          refine hΦ1 b hA ?_
          have h3 := Submodule.smul_mem _ (κ 1 b * (av b 0 - av b 1))⁻¹ hmem
          rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero hk (sub_ne_zero.mpr ha)), one_smul] at h3
        refine (Set.ncard_le_ncard (fun t ht => ?_) (Set.toFinite _)).trans
          (ncard_affine_mem_le_one _
            (v₀ b - b (cg 1) • (κ 1 b * (av b 0 - av b 1)) • wr b 1) _ hD')
        obtain ⟨-, -, -, hmem⟩ := ht
        rw [hv₀1, hwr, hu] at hmem
        show v₀ b - b (cg 1) • (κ 1 b * (av b 0 - av b 1)) • wr b 1 +
          t • (κ 1 b * (av b 0 - av b 1)) • wr b 1 ∈
            Submodule.span K (insert (wr b 0) (Set.range (u b)))
        convert hmem using 1
        module
      · refine (Set.ncard_le_ncard (t := ∅) (fun t ht => ?_) (Set.toFinite _)).trans (by simp)
        obtain ⟨hA, ha, hk, -⟩ := ht
        rw [hΦinv] at hA
        rw [hav] at ha
        rw [hκinv] at hk
        exact hb ⟨hA, ha, hk⟩
    have hB8 : (uniform (σ → K)).toOuterMeasure
        {f | LinearIndependent K (Φ f) ∧ av f 0 ≠ av f 1 ∧ κ 0 f ≠ 0 ∧
          v₀ f ∉ Submodule.span K (insert (wr f 0) (Set.range (u f))) ∧
          v₁ f ∈ Submodule.span K (insert (v₀ f) (Set.range (u f)))} ≤
        ((1 : ℕ) : ℝ≥0∞) * (Fintype.card K : ℝ≥0∞)⁻¹ := by
      rw [← div_eq_mul_inv]
      refine uniform_coord_prob_le (cg 0) _ 1 fun b => ?_
      by_cases hb : LinearIndependent K (Φ b) ∧ av b 0 ≠ av b 1 ∧ κ 0 b ≠ 0 ∧
          v₀ b ∉ Submodule.span K (insert (wr b 0) (Set.range (u b)))
      · obtain ⟨hA, ha, hk, hv⟩ := hb
        have hD' : (κ 0 b * (av b 1 - av b 0)) • wr b 0 ∉
            Submodule.span K (insert (v₀ b) (Set.range (u b))) := fun hmem => by
          have h3 := Submodule.smul_mem _ (κ 0 b * (av b 1 - av b 0))⁻¹ hmem
          rw [smul_smul, inv_mul_cancel₀ (mul_ne_zero hk (sub_ne_zero.mpr ha.symm)),
            one_smul] at h3
          exact hv (mem_span_insert_exchange h3 (hΦ0 b hA))
        refine (Set.ncard_le_ncard (fun t ht => ?_) (Set.toFinite _)).trans
          (ncard_affine_mem_le_one _
            (v₁ b - b (cg 0) • (κ 0 b * (av b 1 - av b 0)) • wr b 0) _ hD')
        obtain ⟨-, -, -, -, hmem⟩ := ht
        rw [hv₁0, hv₀0, hu] at hmem
        show v₁ b - b (cg 0) • (κ 0 b * (av b 1 - av b 0)) • wr b 0 +
          t • (κ 0 b * (av b 1 - av b 0)) • wr b 0 ∈
            Submodule.span K (insert (v₀ b) (Set.range (u b)))
        convert hmem using 1
        module
      · refine (Set.ncard_le_ncard (t := ∅) (fun t ht => ?_) (Set.toFinite _)).trans (by simp)
        obtain ⟨hA, ha, hk, hv, -⟩ := ht
        rw [hΦinv] at hA
        rw [hav] at ha
        rw [hκinv] at hk
        rw [hv₀0, hwr, hu] at hv
        exact hb ⟨hA, ha, hk, hv⟩
    -- The later rounds.
    let κ' : Fin 2 → (σ → K) → K := fun i f =>
      κ i f * ((c f).scale 0 * theta ((c f).x 0) (av f i))
    let coin' : Fin (deep 0) ⊕ (Σ k : Fin L, Fin (Fin.tail deep k)) ⊕ Fin 2 → σ :=
      Sum.elim (fun m => coin (.inr (.inl ⟨0, m⟩)))
        (Sum.elim (fun km => coin (.inr (.inl ⟨km.1.succ, km.2⟩))) fun i => coin (.inr (.inr i)))
    have hcoin' : Function.Injective coin' := by
      rintro (m | ⟨k, m⟩ | i) (m' | ⟨k', m'⟩ | i') e
      · have := hcoin e
        simp only [Sum.inr.injEq, Sum.inl.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at this
        rw [this]
      · exact absurd (congrArg Sigma.fst (Sum.inl.inj (Sum.inr.inj (hcoin e)))).symm
          (Fin.succ_ne_zero k')
      · exact absurd (hcoin e) (by simp)
      · exact absurd (congrArg Sigma.fst (Sum.inl.inj (Sum.inr.inj (hcoin e))))
          (Fin.succ_ne_zero k)
      · have h1 := Sum.inl.inj (Sum.inr.inj (hcoin e))
        obtain rfl := Fin.succ_injective _ (congrArg Sigma.fst h1)
        have hm : m = m' := eq_of_heq (Sigma.mk.inj_iff.mp h1).2
        rw [hm]
      · exact absurd (hcoin e) (by simp)
      · exact absurd (hcoin e) (by simp)
      · exact absurd (hcoin e) (by simp)
      · have := hcoin e
        simp only [Sum.inr.injEq] at this
        rw [this]
    have hB10 := ih (deep := Fin.tail deep) (fun f => (c f).tail)
      (fun f => stepWeight (c f) (h f)) κ' (carryFixed Sfix) (Fin (deep 0))
      (fun m t => tailPt (ptd 0 m t)) (fun k m t => tailPt (ptd k.succ m t))
      (fun i t => tailPt (hp i t)) coin' (fun k => cx k.succ) (fun k => cs k.succ) cg hcoin'
      (by rintro k (m | km | i) <;> exact hcx _ _) (by rintro i (m | km | j) <;> exact hcg _ _)
      (fun f k => hxc f k.succ) (fun f k => hsc f k.succ)
      (fun f k m => congrArg tailPt (hptd f k.succ m)) (fun f i t => by rw [hcinv])
      (fun f i j t => by
        show κ j _ * ((c _).scale 0 * theta ((c _).x 0) (av _ j)) = _
        rw [hκinv, hcinv, hav])
      (fun f i t => by
        rw [hcinv, hh, stepWeight_add_smul_evalPt, mul_assoc]
        rfl)
      (carryFixed_finite hfin) ((ncard_carryFixed_le hfin).trans hnf) hfix2
      (fun m => (RootsFrom.tail (hD 0 m)).mono (Nat.zero_le 1))
      (fun k m => RootsFrom.tail (by simpa using hD k.succ m))
      (fun i => RootsFrom.tail ((hH i).mono (by norm_num)))
      (fun i b a => hdir i b.succ a) (by simpa using hroom2)
    -- Outside these events the round is good.
    have hsub : {f | κ 0 f ≠ 0 ∧ κ 1 f ≠ 0 ∧ ¬ Good N ρ (c f) (h f)
          (Sfix ∪ Set.range fun q => ptc q (f (coin (.inl q))))} ⊆
        {f | f (cx 0) = 0} ∪ ({f | f (cs 0) = 0} ∪
          ({f | ∃ p ∈ Sfix, skew (f (cx 0)) ![1, p.1 0] = 0} ∪
          ({f | ∃ q, skew (f (cx 0)) ![1, (pcf f q).1 0] = 0} ∪
          ({f | ¬ LinearIndependent K (Φ f)} ∪ ({f | av f 0 = av f 1} ∪
          ({f | LinearIndependent K (Φ f) ∧ av f 0 ≠ av f 1 ∧ κ 1 f ≠ 0 ∧
              v₀ f ∈ Submodule.span K (insert (wr f 0) (Set.range (u f)))} ∪
          ({f | LinearIndependent K (Φ f) ∧ av f 0 ≠ av f 1 ∧ κ 0 f ≠ 0 ∧
              v₀ f ∉ Submodule.span K (insert (wr f 0) (Set.range (u f))) ∧
              v₁ f ∈ Submodule.span K (insert (v₀ f) (Set.range (u f)))} ∪
          ({f | theta (f (cx 0)) (av f 0) = 0} ∪ ({f | theta (f (cx 0)) (av f 1) = 0} ∪
          {f | κ' 0 f ≠ 0 ∧ κ' 1 f ≠ 0 ∧ ¬ Good N ρ (c f).tail (stepWeight (c f) (h f))
            (carryFixed Sfix ∪ Set.range fun m : Fin (deep 0) =>
              tailPt (ptd 0 m (f (coin' (.inl m)))))}))))))))) := by
      rintro f ⟨hk0, hk1, hng⟩
      by_contra hout
      have h1 : f (cx 0) ≠ 0 := fun hh => hout (Or.inl hh)
      have h2 : f (cs 0) ≠ 0 := fun hh => hout (Or.inr (Or.inl hh))
      have h3 : ¬ ∃ p ∈ Sfix, skew (f (cx 0)) ![1, p.1 0] = 0 := fun hh =>
        hout (Or.inr (Or.inr (Or.inl hh)))
      have h4 : ¬ ∃ q, skew (f (cx 0)) ![1, (pcf f q).1 0] = 0 := fun hh =>
        hout (Or.inr (Or.inr (Or.inr (Or.inl hh))))
      have hA : LinearIndependent K (Φ f) := not_not.mp fun hh =>
        hout (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hh)))))
      have ha : av f 0 ≠ av f 1 := fun hh =>
        hout (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hh))))))
      have hv0 : v₀ f ∉ Submodule.span K (insert (wr f 0) (Set.range (u f))) := fun hm =>
        hout (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hA, ha, hk1, hm⟩)))))))
      have hv1 : v₁ f ∉ Submodule.span K (insert (v₀ f) (Set.range (u f))) := fun hm =>
        hout (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨hA, ha, hk0, hv0, hm⟩))))))))
      have h90 : theta (f (cx 0)) (av f 0) ≠ 0 := fun hh =>
        hout (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hh)))))))))
      have h91 : theta (f (cx 0)) (av f 1) ≠ 0 := fun hh =>
        hout (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl hh))))))))))
      have h10 : ¬ (κ' 0 f ≠ 0 ∧ κ' 1 f ≠ 0 ∧ ¬ Good N ρ (c f).tail (stepWeight (c f) (h f))
          (carryFixed Sfix ∪ Set.range fun m : Fin (deep 0) =>
            tailPt (ptd 0 m (f (coin' (.inl m)))))) := fun hh =>
        hout (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr hh))))))))))
      have hx : (c f).x 0 ≠ 0 := by rw [hxc]; exact h1
      have hs : (c f).scale 0 ≠ 0 := by rw [hsc]; exact h2
      have hli := linearIndependent_sum_pair (u f) (gr f) (av f 0) (av f 1) (hΦu f hA) ha
        (fun hm => hv0 (Submodule.span_mono (Set.subset_insert _ _) hm)) hv1
      have hdeep : (fun m : Fin (deep 0) => tailPt (ptd 0 m (f (coin' (.inl m))))) =
          deepPt (c f) := funext fun m => by
        show tailPt (ptd 0 m (f (coin (.inr (.inl ⟨0, m⟩))))) = _
        rw [← hptd f 0 m]
        rfl
      refine hng (good_succ_of N ρ (c f) (h f) Sfix (pcf f) hx hs ?_ ?_ hli ?_)
      · intro p hp'
        rw [hxc]
        exact fun hh => h3 ⟨p, hp', hh⟩
      · intro q
        rw [hxc]
        exact fun hh => h4 ⟨q, hh⟩
      · by_contra hg
        refine h10 ⟨mul_ne_zero hk0 (mul_ne_zero hs ?_), mul_ne_zero hk1 (mul_ne_zero hs ?_), ?_⟩
        · rw [hxc]
          exact h90
        · rw [hxc]
          exact h91
        · rw [hdeep]
          exact hg
    refine (prob_mono _ hsub).trans ((prob_union_le_add _ hB1 (prob_union_le_add _ hB2
      (prob_union_le_add _ hB3 (prob_union_le_add _ hB4 (prob_union_le_add _ hB5
      (prob_union_le_add _ hB6 (prob_union_le_add _ hB7 (prob_union_le_add _ hB8
      (prob_union_le_add _ (hB9 0) (prob_union_le_add _ (hB9 1) hB10)))))))))).trans_eq ?_)
    simp only [← add_mul]
    congr 1
    simp only [goodCount, Fintype.card_sum, Fintype.card_fin, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, mul_one]
    push_cast
    ring

end Bound

end PQZcash.Hinoki.ZK.GoodProb
