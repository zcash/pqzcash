module

public import PQZcash.Hinoki.ZK.PositionsLoopLaw
public import PQZcash.Hinoki.ZK.GoodProbCoins
public import PQZcash.Hinoki.ZK.GoodProbDecoder
public import PQZcash.Hinoki.ZK.SaltSeedBlake2s
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

/-!
# The cap of the loop of the positions

The Rust draws the opened positions of a level by a loop without a cap
(`pcs/beep/mod.rs:687-693`). The model gives the loop a tape of `K` squeezes
(`PositionsLoopLaw.lean`). This file bounds the probability that the tape ends before the loop
stops, and compares the set that the capped loop gives with the model law `GoodProb.posLaw`. It
is about the law of the coins: an input of the completeness bounds. It says nothing about hiding.

## Results

* `loopLaw_none_le`: for `q ≤ n` positions among `n`, the loop does not stop within `K`
  squeezes with probability at most `C(n, q - 1) · ((q - 1) / n) ^ K`. The proof is the union
  bound over the sets of `q - 1` positions that hold all `K` squeezes.
* `capBound_recovery₀`, `capBound_recovery₁`: at the two draws of Recovery, `q = 37` among
  `2 ^ 17` and `q = 28` among `2 ^ 16`, and the cap `K = 64`, the bound is at most `2 ^ -280`
  and `2 ^ -380`.
* `loopSetOr dflt l`: the set of the loop, or the set `dflt` when the tape ends before the stop.
* `loopSetOr_eventClose_posLaw`: the law of `loopSetOr dflt` of a uniform tape of `K` positions
  is `loopLaw q K none`-close on events to `GoodProb.posLaw`, the uniform law on sets of `q`
  positions.

The cap is a difference from the Rust. With it the law of the positions is not exactly the
model law: the set `dflt` has more than its share, by the probability of the cap.
-/

namespace PQZcash.Hinoki.ZK.PositionsLoop

open PQZcash.Oracle GoodProb
open scoped ENNReal

section Cap

variable {α : Type} [DecidableEq α]

/-- A tape on which the loop does not stop holds fewer than `q` distinct positions. -/
theorem card_toFinset_lt_of_loopSet_eq_none {q : ℕ} {l : List α} (h : loopSet q l = none) :
    l.toFinset.card < q := by
  unfold loopSet at h
  split_ifs at h with hq
  rcases cutTape_eq_or (posStop q) l with e | e
  · rw [e] at hq
    omega
  · rw [posStop, decide_eq_true_eq] at e
    omega

/-- The set of the loop reads the tape up to the stop: a tape that continues the consumed
positions of `l` after a stop gives the same set. -/
theorem loopSet_append_of_stop {q : ℕ} (l t : List α) (h : posStop q l = true) :
    loopSet q (l ++ t) = loopSet q l := by
  have hc : cutTape (posStop q) (l ++ t) = cutTape (posStop q) l := by
    have hp := List.prefix_iff_eq_take.mp (cutTape_prefix (posStop q) l)
    have hlen := cutTape_length_le (posStop q) l
    rw [cutTape_eq_take (posStop q) (l ++ t) (t := (cutTape (posStop q) l).length)
        (by rw [List.length_append]; omega) (fun i hi => by
          rw [List.take_append_of_le_length (by omega)]
          exact cutTape_running (posStop q) l hi)
        (Or.inl (by
          rw [List.take_append_of_le_length hlen, ← hp]
          rcases cutTape_eq_or (posStop q) l with e | e
          · rw [e]
            exact h
          · exact e)),
      List.take_append_of_le_length hlen, ← hp]
  unfold loopSet
  rw [hc]

variable [Fintype α] [Nonempty α]

/-- All `K` positions of a uniform tape are in a set `A` with probability `(|A| / n) ^ K`. -/
theorem uniform_forall_mem (K : ℕ) (A : Finset α) :
    (uniform (Fin K → α)).toOuterMeasure {b | ∀ i, b i ∈ A} =
      ((A.card : ℝ≥0∞) / Fintype.card α) ^ K := by
  have hcard : {b : Fin K → α | ∀ i, b i ∈ A}.ncard = A.card ^ K := by
    rw [Set.ncard_eq_toFinset_card']
    have hset : {b : Fin K → α | ∀ i, b i ∈ A}.toFinset = Fintype.piFinset fun _ => A := by
      ext b
      simp
    rw [hset, Fintype.card_piFinset]
    simp
  rw [uniform_apply_set, hcard, Fintype.card_fun, Fintype.card_fin, ENNReal.div_eq_inv_mul,
    ENNReal.div_eq_inv_mul, mul_pow, ← ENNReal.inv_pow]
  push_cast
  rfl

/-- **The loop reaches the cap with probability at most `C(n, q - 1) · ((q - 1) / n) ^ K`**,
for `q ≤ n` positions among `n` and a tape of `K` uniform squeezes. If the loop does not stop,
the `K` positions are in a set of `q - 1` positions. -/
theorem loopLaw_none_le (q K : ℕ) (hq : q ≤ Fintype.card α) :
    loopLaw (α := α) q K none ≤
      ((Fintype.card α).choose (q - 1) : ℝ≥0∞) *
        (((q - 1 : ℕ) : ℝ≥0∞) / Fintype.card α) ^ K := by
  have hle : loopLaw (α := α) q K none ≤ (uniform (Fin K → α)).toOuterMeasure
      (⋃ A : {A : Finset α // A.card = q - 1}, {b | ∀ i, b i ∈ A.1}) := by
    rw [loopLaw, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    refine prob_mono _ fun b hb => ?_
    have h := card_toFinset_lt_of_loopSet_eq_none (Set.mem_singleton_iff.mp hb)
    obtain ⟨A, hA, hcard⟩ := Finset.exists_superset_card_eq (s := (List.ofFn b).toFinset)
      (n := q - 1) (by omega) (by omega)
    exact Set.mem_iUnion.mpr ⟨⟨A, hcard⟩, fun i => hA (by simp)⟩
  refine hle.trans ?_
  have h := prob_iUnion_le_card (uniform (Fin K → α))
    (fun A : {A : Finset α // A.card = q - 1} => {b | ∀ i, b i ∈ A.1})
    (ε := (((q - 1 : ℕ) : ℝ≥0∞) / Fintype.card α) ^ K) fun A => by
      rw [uniform_forall_mem, A.2]
  rwa [Fintype.card_finset_len] at h

end Cap

/-! ## The cap at Recovery -/

/-- The bound of `loopLaw_none_le` as a number: `C(n, q - 1) · ((q - 1) / n) ^ K`. -/
noncomputable def capBound (n q K : ℕ) : ℝ≥0∞ :=
  (n.choose (q - 1) : ℝ≥0∞) * (((q - 1 : ℕ) : ℝ≥0∞) / n) ^ K

/-- The bound of the cap for the positions `Fin P`. -/
theorem loopLaw_none_le_capBound {P : ℕ} [NeZero P] (q K : ℕ) (hq : q ≤ P) :
    loopLaw (α := Fin P) q K none ≤ capBound P q K := by
  have h := loopLaw_none_le (α := Fin P) q K (by rw [Fintype.card_fin]; exact hq)
  rwa [Fintype.card_fin] at h

/-- A bound of the form `C(n, r) · (r / n) ^ K ≤ 2 ^ -e` from an inequality of natural numbers
that does not hold the binomial coefficient: `r ^ K · n ^ r · 2 ^ e ≤ r! · n ^ K`. -/
theorem capBound_le_of_nat {n q K e : ℕ} (hn : 0 < n)
    (h : (q - 1) ^ K * n ^ (q - 1) * 2 ^ e ≤ (q - 1).factorial * n ^ K) :
    capBound n q K ≤ ((2 : ℝ≥0∞) ^ e)⁻¹ := by
  have hch : n.choose (q - 1) * (q - 1).factorial ≤ n ^ (q - 1) := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow n (q - 1)
  have hnat : n.choose (q - 1) * (q - 1) ^ K * 2 ^ e ≤ n ^ K := by
    have hf : 0 < (q - 1).factorial := Nat.factorial_pos _
    refine Nat.le_of_mul_le_mul_left ?_ hf
    calc (q - 1).factorial * (n.choose (q - 1) * (q - 1) ^ K * 2 ^ e)
        = n.choose (q - 1) * (q - 1).factorial * ((q - 1) ^ K * 2 ^ e) := by ring
      _ ≤ n ^ (q - 1) * ((q - 1) ^ K * 2 ^ e) := Nat.mul_le_mul_right _ hch
      _ = (q - 1) ^ K * n ^ (q - 1) * 2 ^ e := by ring
      _ ≤ (q - 1).factorial * n ^ K := h
  have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hnt : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have h2 : ((2 : ℝ≥0∞) ^ e) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2t : ((2 : ℝ≥0∞) ^ e) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  rw [capBound, ENNReal.le_inv_iff_mul_le, ENNReal.div_eq_inv_mul, mul_pow, ← ENNReal.inv_pow]
  have hcast : (n.choose (q - 1) : ℝ≥0∞) * (((q - 1 : ℕ) : ℝ≥0∞)) ^ K * 2 ^ e ≤ (n : ℝ≥0∞) ^ K := by
    exact_mod_cast hnat
  calc (n.choose (q - 1) : ℝ≥0∞) * (((n : ℝ≥0∞) ^ K)⁻¹ * ((q - 1 : ℕ) : ℝ≥0∞) ^ K) * 2 ^ e
      = ((n : ℝ≥0∞) ^ K)⁻¹ * ((n.choose (q - 1) : ℝ≥0∞) * ((q - 1 : ℕ) : ℝ≥0∞) ^ K * 2 ^ e) := by
        ring
    _ ≤ ((n : ℝ≥0∞) ^ K)⁻¹ * (n : ℝ≥0∞) ^ K := mul_le_mul' le_rfl hcast
    _ = 1 := ENNReal.inv_mul_cancel (pow_ne_zero _ hn0) (ENNReal.pow_ne_top hnt)

/-- **The cap of the positions of level 0 at Recovery.** For `37` positions among `2 ^ 17` and
a cap of `64` squeezes, the bound of `loopLaw_none_le` is at most `2 ^ -280`. -/
theorem capBound_recovery₀ : capBound (2 ^ 17) 37 64 ≤ ((2 : ℝ≥0∞) ^ 280)⁻¹ :=
  capBound_le_of_nat (by norm_num) (by decide +kernel)

/-- **The cap of the positions of level 1 at Recovery.** For `28` positions among `2 ^ 16` and
a cap of `64` squeezes, the bound of `loopLaw_none_le` is at most `2 ^ -380`. -/
theorem capBound_recovery₁ : capBound (2 ^ 16) 28 64 ≤ ((2 : ℝ≥0∞) ^ 380)⁻¹ :=
  capBound_le_of_nat (by norm_num) (by decide +kernel)

/-! ## The set of the capped loop against the model law -/

section Close

variable {P q : ℕ}

/-- The set of the positions that the loop draws from the tape `l`, or the set `dflt` when the
tape ends before the loop stops. The Rust has no cap and no such set. -/
def loopSetOr (dflt : PosSet P q) (l : List (Fin P)) : PosSet P q :=
  ⟨(loopSet q l).getD dflt.1, by
    cases h : loopSet q l with
    | none => exact dflt.2
    | some A => exact loopSet_card h⟩

/-- When the loop stops on the tape, `loopSetOr` is the set it drew, whatever the default. Splits
the law of the capped loop on whether it stopped, in `map_loopSetOr_fresh` and
`loopSetOr_eventClose_posLaw`. -/
theorem loopSetOr_of_some (dflt : PosSet P q) {l : List (Fin P)} {A : Finset (Fin P)}
    (h : loopSet q l = some A) : (loopSetOr dflt l).1 = A := by
  simp [loopSetOr, h]

/-- When the tape ends before the loop stops, `loopSetOr` is the default set. The other case of the
split in `map_loopSetOr_fresh`. -/
theorem loopSetOr_of_none (dflt : PosSet P q) {l : List (Fin P)} (h : loopSet q l = none) :
    loopSetOr dflt l = dflt :=
  Subtype.ext (by simp [loopSetOr, h])

/-- The set of the capped loop does not read the tape after a stop. -/
theorem loopSetOr_append_of_stop (dflt : PosSet P q) (l t : List (Fin P))
    (h : posStop q l = true) : loopSetOr dflt (l ++ t) = loopSetOr dflt l :=
  Subtype.ext (by simp only [loopSetOr, loopSet_append_of_stop l t h])

variable [NeZero P]

/-- **The set of the loop with a fresh uniform set at the cap is a uniform set of `q`
positions.** The function is not a decoder: it reads a set that no squeeze gives. It is the
function of `eventClose_of_agree` whose law is the model law. -/
theorem map_loopSetOr_fresh (K : ℕ) (hq : q ≤ P) :
    haveI := posSet_nonempty hq
    (uniform ((Fin K → Fin P) × PosSet P q)).map (fun x => loopSetOr x.2 (List.ofFn x.1)) =
      posLaw P q hq := by
  have := posSet_nonempty hq
  classical
  obtain ⟨d₀⟩ := posSet_nonempty hq
  -- The law is a mixture over the result of the loop.
  let κ : Option (Finset (Fin P)) → PMF (PosSet P q) := fun o =>
    match o with
    | none => uniform (PosSet P q)
    | some A => PMF.pure (if h : A.card = q then ⟨A, h⟩ else d₀)
  have hmix : (uniform ((Fin K → Fin P) × PosSet P q)).map
      (fun x => loopSetOr x.2 (List.ofFn x.1)) = (loopLaw (α := Fin P) q K).bind κ := by
    rw [uniform_prod, PMF.map_bind, loopLaw, PMF.bind_map]
    refine congrArg _ (funext fun b => ?_)
    rw [PMF.map_comp]
    change (uniform (PosSet P q)).map (fun d => loopSetOr d (List.ofFn b)) =
      κ (loopSet q (List.ofFn b))
    cases h : loopSet q (List.ofFn b) with
    | none =>
      have : (fun d : PosSet P q => loopSetOr d (List.ofFn b)) = id :=
        funext fun d => loopSetOr_of_none d h
      rw [this, PMF.map_id]
    | some A =>
      have : (fun d : PosSet P q => loopSetOr d (List.ofFn b)) =
          fun _ => (⟨A, loopSet_card h⟩ : PosSet P q) :=
        funext fun d => Subtype.ext (loopSetOr_of_some d h)
      rw [this]
      refine (PMF.map_const (uniform (PosSet P q)) _).trans ?_
      change PMF.pure _ = PMF.pure (if h : A.card = q then ⟨A, h⟩ else d₀)
      rw [dite_eq_left (loopSet_card h)]
  rw [hmix]
  refine PMF.ext fun s => ?_
  have hsum : ∑ A : Finset (Fin P), loopLaw (α := Fin P) q K (some A) * κ (some A) s =
      loopLaw (α := Fin P) q K (some s.1) := by
    rw [Finset.sum_eq_single s.1]
    · change _ * (PMF.pure (if h : s.1.card = q then ⟨s.1, h⟩ else d₀) : PMF (PosSet P q)) s = _
      rw [dite_eq_left s.2, PMF.pure_apply, ite_eq_left rfl, mul_one]
    · intro A _ hA
      by_cases hc : A.card = q
      · change _ * (PMF.pure (if h : A.card = q then ⟨A, h⟩ else d₀) : PMF (PosSet P q)) s = _
        rw [dite_eq_left hc, PMF.pure_apply,
          ite_eq_right fun e => hA (congrArg Subtype.val e).symm, mul_zero]
      · rw [loopLaw_apply_eq_zero q K hc, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hchoose := loopLaw_apply_mul_choose (α := Fin P) q K s.2
  rw [Fintype.card_fin] at hchoose
  have hC : Fintype.card (PosSet P q) = P.choose q := by
    rw [Fintype.card_finset_len, Fintype.card_fin]
  have hC0 : ((P.choose q : ℕ) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hq).ne'
  have hCt : ((P.choose q : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have ha : loopLaw (α := Fin P) q K (some s.1) =
      (1 - loopLaw (α := Fin P) q K none) * ((P.choose q : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [← hchoose, mul_assoc, ENNReal.mul_inv_cancel hC0 hCt, mul_one]
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_option, hsum, ha]
  change loopLaw (α := Fin P) q K none * (uniform (PosSet P q)) s + _ = (uniform (PosSet P q)) s
  rw [uniform_apply, hC, ← add_mul,
    add_tsub_cancel_of_le (PMF.coe_le_one _ _), one_mul]

/-- **The set of the capped loop is close to the model law of the positions.** For a uniform
tape of `K` positions among `P`, the law of `loopSetOr dflt` is `loopLaw q K none`-close on
events to `GoodProb.posLaw P q`, the uniform law on the sets of `q` positions. The distance is
the probability that the loop does not stop within `K` squeezes, which `loopLaw_none_le`
bounds. Exact equality does not hold for a tape of a fixed length. -/
theorem loopSetOr_eventClose_posLaw (dflt : PosSet P q) (K : ℕ) (hq : q ≤ P) :
    EventClose ((uniform (Fin K → Fin P)).map fun b => loopSetOr dflt (List.ofFn b))
      (posLaw P q hq) (loopLaw (α := Fin P) q K none) := by
  have := posSet_nonempty hq
  have hfst : (uniform ((Fin K → Fin P) × PosSet P q)).map Prod.fst = uniform (Fin K → Fin P) :=
    map_uniform_fst
  have h := eventClose_of_agree (uniform ((Fin K → Fin P) × PosSet P q))
    (fun x => loopSetOr dflt (List.ofFn x.1)) (fun x => loopSetOr x.2 (List.ofFn x.1))
    {x | loopSet q (List.ofFn x.1) = none} (fun x hx => by
      obtain ⟨A, hA⟩ := Option.ne_none_iff_exists'.mp hx
      exact Subtype.ext ((loopSetOr_of_some dflt hA).trans (loopSetOr_of_some x.2 hA).symm))
    (posLaw P q hq) (map_loopSetOr_fresh K hq) (δ := loopLaw (α := Fin P) q K none) (by
      have e : {x : (Fin K → Fin P) × PosSet P q | loopSet q (List.ofFn x.1) = none} =
          Prod.fst ⁻¹' ((fun b : Fin K → Fin P => loopSet q (List.ofFn b)) ⁻¹' {none}) := rfl
      rw [e, ← PMF.toOuterMeasure_map_apply, hfst, ← PMF.toOuterMeasure_map_apply,
        PMF.toOuterMeasure_apply_singleton]
      exact le_rfl)
  have e : (uniform ((Fin K → Fin P) × PosSet P q)).map
      (fun x => loopSetOr dflt (List.ofFn x.1)) =
        (uniform (Fin K → Fin P)).map fun b => loopSetOr dflt (List.ofFn b) := by
    rw [← hfst, PMF.map_comp]
    rfl
  rwa [e] at h

end Close

end PQZcash.Hinoki.ZK.PositionsLoop
