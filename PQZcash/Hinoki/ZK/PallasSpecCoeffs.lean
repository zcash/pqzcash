module

public import PQZcash.Hinoki.ZK.PallasSpecRounds

@[expose] public section

/-!
# The round coefficients of the specification's gate sumcheck are those of the model

`PallasRun.coeffs groups degree` is what the specification sends in a round of the gate
sumcheck: for each group and each pair of rows it multiplies the lines through the entries of
the two rows, one line per factor, and adds the constant coefficient and the coefficients of
`X ^ 2` and up. `Checks.sentRound` is the message of the model prover, from tables that are
functions into a field. `coeffs_sentRound` shows that message `k` of the first, cast to a
ring in which the modulus of the specification is zero, is message `k` of the second on the
casts of the entries, at the degrees of the groups.

## Hypotheses

`GroupOk` for every group (rows of the length of the degree, entries below the modulus),
degrees at least one, and at most `2 ^ (m + 1)` rows, where `m + 1` is the number of rounds
left. A group with an odd number of rows has its last row paired with zeros on both sides.

## What is not claimed

* Nothing about the program `PallasRun.rounds`, which calls `coeffs` on its loop variable.
* Nothing about the masks added to the coefficients, about bytes, or about the Rust prover.
* The coefficient of `X` is not sent on either side, and nothing is said of it.

## How

The five nested loops of `coeffs` are named from the inside (`polyStep`, `pairPoly`,
`addPoly`, `groupSums`) and `coeffs_eq` writes `coeffs` with them: a `rfl` between the
unfolded `do` block and the named loops after `simp only` has rewritten the ranges. Each loop
has a statement of what it computes (`polyStep_spec`, `pairPoly_spec`, `addPoly_spec`,
`groupSums_spec`), proved with the loop invariants of `PallasSpecRounds.lean`; `pairPoly_spec`
is against `Checks.lineCoeffs` by `Checks.getD_mulLine`. `coeffs_cast` puts them together as a
double sum, and `coeffs_sentRound` matches it with `Checks.roundCoeff`, where the model sums
over `2 ^ m` pairs and the pairs past the rows are zero lines.
-/

namespace PQZcash.Hinoki.ZK.PallasSpec

open PQZcash.Hinoki.Spec.FieldRelation (modulus)
open PQZcash.Hinoki.ZK.RelationModel Checks Finset

/-! ## The loops of `PallasRun.coeffs`, named -/

/-- The polynomial times one line `v + δ X`: the two innermost loops of `PallasRun.coeffs`. -/
def polyStep (v δ : ℕ) (poly : Array ℕ) : Array ℕ :=
  (forIn (m := Id) (List.range' 0 poly.size) (poly.push 0) fun rev p =>
    ForInStep.yield (p.set! (poly.size - rev)
      ((v * p[poly.size - rev]! + δ * p[poly.size - rev - 1]!) % Spec.PallasRun.q))).modify 0
    (Spec.PallasRun.mul v)

/-- The product of the lines of a pair of rows. -/
def pairPoly (deg : ℕ) (a b : Array ℕ) : Array ℕ :=
  forIn (m := Id) (List.range' 0 deg) #[1] fun k poly =>
    ForInStep.yield (polyStep a[k]! (Spec.PallasRun.minus (b.getD k 0) a[k]!) poly)

/-- The sums with the sent coefficients of one polynomial added. -/
def addPoly (deg : ℕ) (sums poly : Array ℕ) : Array ℕ :=
  forIn (m := Id) (List.range' 1 (deg - 1)) (sums.modify 0 (· + poly[0]!)) fun i s =>
    ForInStep.yield (s.modify i (· + poly[i + 1]!))

/-- The sums with the pairs of rows of one group added. -/
def groupSums (G : Spec.PallasRun.Group) (sums : Array ℕ) : Array ℕ :=
  forIn (m := Id) (List.range' 0 ((G.rows.size + 1) / 2) 2) sums fun j s =>
    ForInStep.yield (addPoly G.degree s (pairPoly G.degree G.rows[j]! (G.rows.getD (j + 1) #[])))

/-- `PallasRun.coeffs` as the composition of its loops. -/
theorem coeffs_eq (groups : Array Spec.PallasRun.Group) (degree : ℕ) :
    Spec.PallasRun.coeffs groups degree =
      (forIn (m := Id) groups.toList (Array.replicate degree 0) fun G s =>
        ForInStep.yield (groupSums G s)).map (· % Spec.PallasRun.q) := by
  unfold Spec.PallasRun.coeffs
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', range2_size, range1_size,
    ReadPair.range_size, ← Array.forIn_toList]
  rfl

/-! ## Entries of changed arrays -/

/-- An entry after `set!`. -/
theorem getD_set (s : Array ℕ) (i j x : ℕ) :
    (s.set! i x).getD j 0 = if i = j ∧ i < s.size then x else s.getD j 0 := by
  rw [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds,
    Array.getD_eq_getD_getElem?]
  by_cases h : i = j
  · by_cases h' : i < s.size
    · simp only [h, ↓reduceIte, and_self, Option.getD_some, h ▸ h']
    · subst h
      simp only [h', ↓reduceIte, and_false, Option.getD_none,
        Array.getElem?_eq_none (Nat.le_of_not_lt h')]
  · simp only [h, ↓reduceIte, false_and]

/-- An entry after `modify`. -/
theorem getD_modify (s : Array ℕ) (i j : ℕ) (f : ℕ → ℕ) :
    (s.modify i f).getD j 0 = if i = j ∧ j < s.size then f (s.getD j 0) else s.getD j 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_modify, Array.getD_eq_getD_getElem?]
  by_cases h : i = j
  · by_cases h' : j < s.size
    · simp only [h, h', ↓reduceIte, and_self, Array.getElem?_eq_getElem h', Option.map_some,
        Option.getD_some]
    · simp only [h, h', ↓reduceIte, and_false, Array.getElem?_eq_none (Nat.le_of_not_lt h'),
        Option.map_none]
  · simp only [h, ↓reduceIte, false_and]

/-- An entry after a zero was pushed. -/
theorem getD_push0 (s : Array ℕ) (i : ℕ) : (s.push 0).getD i 0 = s.getD i 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_push, Array.getD_eq_getD_getElem?]
  by_cases h : i = s.size
  · simp only [h, ↓reduceIte, Option.getD_some, Array.getElem?_eq_none (Nat.le_refl _),
      Option.getD_none]
  · simp only [h, ↓reduceIte]

/-! ## What the loops compute, cast -/

section Cast

variable {K : Type} [CommRing K] (hp : ((modulus : ℕ) : K) = 0)
include hp

/-- **One line.** `polyStep v δ poly` has one more entry, and its entries cast to the
coefficients of the polynomial of `poly` times `v + δ X`. -/
theorem polyStep_spec (v δ : ℕ) (poly : Array ℕ) :
    (polyStep v δ poly).size = poly.size + 1 ∧
      ∀ i, (((polyStep v δ poly).getD i 0 : ℕ) : K) =
        (if i = 0 then 0 else ((poly.getD (i - 1) 0 : ℕ) : K) * (δ : K)) +
          ((poly.getD i 0 : ℕ) : K) * (v : K) := by
  obtain ⟨hsize, hlow, hhigh⟩ := range_id_inv
    (fun k (s : Array ℕ) => s.size = poly.size + 1 ∧
      (∀ i, i ≤ poly.size - k → s.getD i 0 = poly.getD i 0) ∧
      ∀ i, poly.size - k < i → ((s.getD i 0 : ℕ) : K) =
        ((poly.getD (i - 1) 0 : ℕ) : K) * (δ : K) + ((poly.getD i 0 : ℕ) : K) * (v : K))
    (fun rev p => ForInStep.yield (p.set! (poly.size - rev)
      ((v * p[poly.size - rev]! + δ * p[poly.size - rev - 1]!) % Spec.PallasRun.q)))
    0 poly.size 1 (poly.push 0)
    ⟨Array.size_push _, fun i _ => getD_push0 poly i, fun i hi => by
      rw [getD_push0, getD_of_le (by omega : poly.size ≤ i),
        getD_of_le (by omega : poly.size ≤ i - 1), Nat.cast_zero, zero_mul, zero_mul,
        add_zero]⟩
    (fun k hk s ⟨hsize, hlow, hhigh⟩ => ⟨_, rfl, by
      rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
      exact hsize, fun i hi => by
      rw [getD_set, ifNeg (fun h => absurd h.1 (by omega))]
      exact hlow i (by omega), fun i hi => by
      obtain rfl | hne := eq_or_ne (poly.size - (0 + 1 * k)) i
      · rw [getD_set, ifPos ⟨rfl, by omega⟩]
        unfold Spec.PallasRun.q
        rw [cast_mod hp, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, getBang, getBang,
          hlow _ (by omega), hlow _ (by omega)]
        ring
      · rw [getD_set, ifNeg (fun h => hne h.1)]
        exact hhigh i (by omega)⟩)
  unfold polyStep
  refine ⟨by rw [Array.size_modify]; exact hsize, fun i => ?_⟩
  rw [getD_modify]
  by_cases hi : i = 0
  · subst hi
    rw [ifPos ⟨rfl, by omega⟩, mul_cast' hp, hlow 0 (Nat.zero_le _), ifPos rfl, zero_add,
      mul_comm]
  · rw [ifNeg (fun h => hi h.1.symm), ifNeg hi]
    exact hhigh i (by omega)

/-- **The lines of a pair of rows.** `pairPoly deg a b` has `deg + 1` entries, which cast to
the coefficients of the product of the `deg` lines from `a k` to `b k`
(`Checks.lineCoeffs`). The entries of `a` are at most the modulus. -/
theorem pairPoly_spec (deg : ℕ) (a b : Array ℕ) (ha : ∀ k, a.getD k 0 ≤ modulus) :
    (pairPoly deg a b).size = deg + 1 ∧ ∀ i, (((pairPoly deg a b).getD i 0 : ℕ) : K) =
      (lineCoeffs (fun k => ((a.getD k 0 : ℕ) : K))
        (fun k => ((b.getD k 0 : ℕ) : K) - ((a.getD k 0 : ℕ) : K)) deg).getD i 0 := by
  unfold pairPoly
  refine range_id_inv (fun k (poly : Array ℕ) => poly.size = k + 1 ∧
      ∀ i, ((poly.getD i 0 : ℕ) : K) = (lineCoeffs (fun k => ((a.getD k 0 : ℕ) : K))
        (fun k => ((b.getD k 0 : ℕ) : K) - ((a.getD k 0 : ℕ) : K)) k).getD i 0) _ 0 deg 1 #[1]
    ⟨rfl, fun i => ?_⟩ (fun k _ poly ⟨hs, hc⟩ => ⟨_, rfl, ?_, fun i => ?_⟩)
  · cases i <;> simp [lineCoeffs]
  · exact (polyStep_spec hp _ _ poly).1.trans (by rw [hs])
  · simp only [Nat.zero_add, Nat.one_mul]
    rw [(polyStep_spec hp _ _ poly).2 i, lineCoeffs, getD_mulLine, hc (i - 1), hc i, getBang,
      minus_cast hp _ (ha _)]

end Cast

/-- A loop of `Id` over a list keeps an invariant indexed by the number of steps. -/
theorem list_id_inv {ι σ : Type} (Inv : ℕ → σ → Prop) (f : ι → σ → Id (ForInStep σ))
    (l : List ι) (s : σ) (h0 : Inv 0 s)
    (step : ∀ (j : ℕ) (hj : j < l.length) (s : σ), Inv j s →
      ∃ s', f l[j] s = ForInStep.yield s' ∧ Inv (j + 1) s') :
    Inv l.length (forIn l s f : Id σ) := by
  have key := forIn_id_inv Inv f l 0 s h0 (fun j hj t hI => by
    rw [Nat.zero_add] at hI ⊢
    exact step j hj t hI)
  rwa [Nat.zero_add] at key

/-- **The sent coefficients of one polynomial are added.** Entry `k` of the sums gains the
constant coefficient for `k = 0` and coefficient `k + 1` for `0 < k < deg`; an entry past the
sums does not exist. -/
theorem addPoly_spec (deg : ℕ) (sums poly : Array ℕ) :
    (addPoly deg sums poly).size = sums.size ∧ ∀ k, (addPoly deg sums poly).getD k 0 =
      sums.getD k 0 + (if k < sums.size ∧ k ≤ deg - 1 then
        poly.getD (if k = 0 then 0 else k + 1) 0 else 0) := by
  unfold addPoly
  refine range_id_inv (fun t (s : Array ℕ) => s.size = sums.size ∧ ∀ k, s.getD k 0 =
      sums.getD k 0 + (if k < sums.size ∧ k ≤ t then
        poly.getD (if k = 0 then 0 else k + 1) 0 else 0)) _ 1 (deg - 1) 1 _
    ⟨Array.size_modify, fun k => ?_⟩
    (fun t _ s ⟨hs, hc⟩ => ⟨_, rfl, by rw [Array.size_modify]; exact hs, fun k => ?_⟩)
  · rw [getD_modify]
    by_cases hk : 0 = k
    · subst hk
      by_cases h2 : 0 < sums.size
      · rw [ifPos ⟨rfl, h2⟩, ifPos ⟨h2, Nat.le_refl _⟩, ifPos rfl, getBang]
      · rw [ifNeg (fun h => h2 h.2), ifNeg (fun h => h2 h.1), Nat.add_zero]
    · rw [ifNeg (fun h => hk h.1), ifNeg (fun h => hk (by omega)), Nat.add_zero]
  · have e : 1 + 1 * t = t + 1 := by omega
    rw [e, getD_modify]
    by_cases hk : t + 1 = k
    · subst hk
      by_cases h2 : t + 1 < sums.size
      · rw [ifPos ⟨rfl, hs ▸ h2⟩]
        show s.getD (t + 1) 0 + poly[t + 1 + 1]! = _
        rw [hc, ifNeg (fun h => absurd h.2 (by omega)), ifPos ⟨h2, Nat.le_refl _⟩,
          ifNeg (Nat.succ_ne_zero t), getBang, Nat.add_zero]
      · rw [ifNeg (fun h => h2 (hs ▸ h.2)), hc, ifNeg (fun h => h2 h.1),
          ifNeg (fun h => h2 h.1)]
    · rw [ifNeg (fun h => hk h.1), hc]
      by_cases h3 : k < sums.size ∧ k ≤ t
      · rw [ifPos h3, ifPos (show k < sums.size ∧ k ≤ t + 1 from ⟨h3.1, by omega⟩)]
      · rw [ifNeg h3, ifNeg (fun h : k < sums.size ∧ k ≤ t + 1 => h3 ⟨h.1, by omega⟩)]

/-- The index of the coefficient that message `k` of a round carries: the constant one, then
those of `X ^ 2` and up. -/
def sentIdx (k : ℕ) : ℕ := if k = 0 then 0 else k + 1

/-- Coefficient `κ` of the product of the lines of pair `i` of the rows of a group, in a
ring. -/
def pairCoeff (K : Type) [CommRing K] (G : Spec.PallasRun.Group) (i κ : ℕ) : K :=
  (lineCoeffs (fun j => (((G.rows.getD (2 * i) #[]).getD j 0 : ℕ) : K))
    (fun j => (((G.rows.getD (2 * i + 1) #[]).getD j 0 : ℕ) : K) -
      (((G.rows.getD (2 * i) #[]).getD j 0 : ℕ) : K)) G.degree).getD κ 0

section Cast

variable {K : Type} [CommRing K] (hp : ((modulus : ℕ) : K) = 0)
include hp

/-- **The pairs of rows of one group are added.** -/
theorem groupSums_spec {G : Spec.PallasRun.Group} (hG : GroupOk G) (sums : Array ℕ) :
    (groupSums G sums).size = sums.size ∧ ∀ k, (((groupSums G sums).getD k 0 : ℕ) : K) =
      ((sums.getD k 0 : ℕ) : K) + ∑ i ∈ range ((G.rows.size + 1) / 2),
        if k < sums.size ∧ k ≤ G.degree - 1 then pairCoeff K G i (sentIdx k) else 0 := by
  unfold groupSums
  refine range_id_inv (fun t (s : Array ℕ) => s.size = sums.size ∧
      ∀ k, ((s.getD k 0 : ℕ) : K) = ((sums.getD k 0 : ℕ) : K) + ∑ i ∈ range t,
        if k < sums.size ∧ k ≤ G.degree - 1 then pairCoeff K G i (sentIdx k) else 0)
    _ 0 _ 2 sums ⟨rfl, fun k => by rw [sum_range_zero, add_zero]⟩
    (fun t _ s ⟨hs, hc⟩ => ⟨_, rfl, (addPoly_spec _ _ _).1.trans hs, fun k => ?_⟩)
  simp only [Nat.zero_add, rowBang]
  rw [(addPoly_spec _ _ _).2 k, Nat.cast_add, hc k, sum_range_succ, ← add_assoc, hs]
  rw [add_right_inj]
  by_cases hk : k < sums.size ∧ k ≤ G.degree - 1
  · rw [ifPos hk, ifPos hk]
    exact (pairPoly_spec hp _ _ _ fun j => Nat.le_of_lt (hG.lt _ _)).2 _
  · rw [ifNeg hk, ifNeg hk, Nat.cast_zero]

/-- **The coefficients that the specification sends in a round, cast.** Message `k` is the
sum, over the groups and the pairs of rows, of the coefficient of index `sentIdx k` of the
product of the lines of the pair, for the groups of degree above `k`. -/
theorem coeffs_cast {groups : Array Spec.PallasRun.Group}
    (hG : ∀ G ∈ groups.toList, GroupOk G) (degree k : ℕ) (hk : k < degree) :
    (((Spec.PallasRun.coeffs groups degree).getD k 0 : ℕ) : K) =
      ∑ g ∈ range groups.size, ∑ i ∈ range (((groups.getD g default).rows.size + 1) / 2),
        if k ≤ (groups.getD g default).degree - 1 then
          pairCoeff K (groups.getD g default) i (sentIdx k) else 0 := by
  obtain ⟨-, hc⟩ := list_id_inv (fun t (s : Array ℕ) => s.size = degree ∧
      ∀ k, ((s.getD k 0 : ℕ) : K) = ∑ g ∈ range t,
        ∑ i ∈ range (((groups.getD g default).rows.size + 1) / 2),
          if k < degree ∧ k ≤ (groups.getD g default).degree - 1 then
            pairCoeff K (groups.getD g default) i (sentIdx k) else 0)
    (fun G s => ForInStep.yield (groupSums G s)) groups.toList (Array.replicate degree 0)
    ⟨Array.size_replicate, fun k => by
      have h0 : (Array.replicate degree 0).getD k 0 = 0 := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
        by_cases h : k < degree <;> simp only [h, ↓reduceIte, Option.getD_some, Option.getD_none]
      rw [h0, sum_range_zero, Nat.cast_zero]⟩
    (fun j hj s ⟨hs, hc⟩ => by
      have hj' : j < groups.size := by rwa [Array.length_toList] at hj
      have e : groups.getD j default = groups.toList[j] := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj', Option.getD_some,
          Array.getElem_toList]
      have hGj := hG _ (List.getElem_mem hj)
      refine ⟨_, rfl, (groupSums_spec hp hGj s).1.trans hs, fun k => ?_⟩
      rw [(groupSums_spec hp hGj s).2 k, hc k, sum_range_succ, hs, e])
  rw [coeffs_eq]
  unfold Spec.PallasRun.q
  rw [getD_map_modulus, cast_mod hp, hc k, Array.length_toList]
  simp only [hk, true_and]

end Cast

/-! ## The coefficients of the model -/

section Model

variable {K : Type} [CommRing K]

/-- The length of `mulLine`. -/
theorem length_mulLine (a b : K) : ∀ (c : List K) (r : K),
    (mulLine a b r c).length = c.length + 1
  | [], _ => rfl
  | c :: cs, r => by
    rw [mulLine, List.length_cons, length_mulLine a b cs, List.length_cons]

/-- The product of `n` lines has `n + 1` coefficients. -/
theorem length_lineCoeffs (a b : ℕ → K) : ∀ n, (lineCoeffs a b n).length = n + 1
  | 0 => rfl
  | n + 1 => by rw [lineCoeffs, length_mulLine, length_lineCoeffs a b n]

/-- A product of at least one zero line has zero coefficients. -/
theorem lineCoeffs_zero {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (lineCoeffs (fun _ => (0 : K)) (fun _ => 0) n).getD k 0 = 0 := by
  rw [getD_lineCoeffs, Finset.prod_eq_zero (mem_range.mpr hn) (by simp), Polynomial.coeff_zero]

end Model

section Cast

variable {K : Type} [CommRing K] (hp : ((modulus : ℕ) : K) = 0)
include hp

/-- **The coefficients that the specification sends in a round are those of the model.**
Let the groups have rows of one length with entries below the modulus (`GroupOk`), degrees
at least one, and at most `2 ^ (m + 1)` rows. Then message `k` of `PallasRun.coeffs`, cast to
a ring in which the modulus is zero, is message `k` of `Checks.sentRound` at the degrees of
the groups, on the casts of the entries. The entries of the model past the rows of a group
are zero, and the specification leaves those rows out. -/
theorem coeffs_sentRound {groups : Array Spec.PallasRun.Group}
    (hG : ∀ G ∈ groups.toList, GroupOk G) (hdeg : ∀ G ∈ groups.toList, 1 ≤ G.degree) (m : ℕ)
    (hm : ∀ G ∈ groups.toList, G.rows.size ≤ 2 ^ (m + 1)) (degree : ℕ) (k : Fin degree) :
    (((Spec.PallasRun.coeffs groups degree).getD k 0 : ℕ) : K) =
      sentRound degree (groups.toList.map (·.degree)) m
        (fun g j i => ((entry groups g j i : ℕ) : K)) k := by
  have hs : sentRound degree (groups.toList.map (·.degree)) m
      (fun g j i => ((entry groups g j i : ℕ) : K)) k =
      roundCoeff (groups.toList.map (·.degree)) m
        (fun g j i => ((entry groups g j i : ℕ) : K)) (sentIdx k) := by
    by_cases h : (k : ℕ) = 0 <;> simp only [sentRound, sentIdx, h, ↓reduceIte]
  rw [coeffs_cast hp hG degree k k.isLt, hs]
  unfold roundCoeff
  rw [sum_map_range', List.length_map, Array.length_toList]
  refine sum_congr rfl fun g hg => ?_
  have hg' : g < groups.size := mem_range.mp hg
  have hGe : groups.getD g default = groups[g] := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hg', Option.getD_some]
  have hmem : groups.getD g default ∈ groups.toList := by
    rw [hGe]
    exact Array.mem_toList_iff.mpr (Array.getElem_mem hg')
  have hdsg : (groups.toList.map (·.degree)).getD g 0 = (groups.getD g default).degree := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, Array.getElem?_toList,
      Array.getElem?_eq_getElem hg', hGe]
    rfl
  have hle : ((groups.getD g default).rows.size + 1) / 2 ≤ 2 ^ m := by
    have := hm _ hmem
    rw [pow_succ] at this
    omega
  rw [sum_map_range', hdsg]
  refine Eq.trans (sum_congr rfl fun i _ => ?_)
    (sum_subset (range_subset_range.mpr hle) fun i _ hi => ?_)
  · by_cases hk : (k : ℕ) ≤ (groups.getD g default).degree - 1
    · rw [ifPos hk]
      rfl
    · rw [ifNeg hk]
      have hidx : sentIdx k = k + 1 := by
        unfold sentIdx
        rw [ifNeg (by have := hdeg _ hmem; omega)]
      refine (List.getD_eq_default _ _ ?_).symm
      rw [length_lineCoeffs, hidx]
      have := hdeg _ hmem
      omega
  · have hi' : (groups.getD g default).rows.size ≤ 2 * i := by
      have := mt mem_range.mpr hi
      omega
    have ha : (fun j => ((entry groups g j (2 * i) : ℕ) : K)) = fun _ => (0 : K) :=
      funext fun j => by
        show ((((groups.getD g default).rows.getD (2 * i) #[]).getD j 0 : ℕ) : K) = 0
        rw [row_of_le hi', getD_of_le (Nat.zero_le _), Nat.cast_zero]
    have hb : (fun j => ((entry groups g j (2 * i + 1) : ℕ) : K) -
        ((entry groups g j (2 * i) : ℕ) : K)) = fun _ => (0 : K) :=
      funext fun j => by
        show ((((groups.getD g default).rows.getD (2 * i + 1) #[]).getD j 0 : ℕ) : K) -
          ((((groups.getD g default).rows.getD (2 * i) #[]).getD j 0 : ℕ) : K) = 0
        rw [row_of_le hi', row_of_le (by omega), getD_of_le (Nat.zero_le _), Nat.cast_zero,
          sub_zero]
    show (lineCoeffs (fun j => ((entry groups g j (2 * i) : ℕ) : K))
      (fun j => ((entry groups g j (2 * i + 1) : ℕ) : K) -
        ((entry groups g j (2 * i) : ℕ) : K)) (groups.getD g default).degree).getD
          (sentIdx k) 0 = 0
    rw [ha, hb]
    exact lineCoeffs_zero (hdeg _ hmem) _

end Cast

end PQZcash.Hinoki.ZK.PallasSpec
