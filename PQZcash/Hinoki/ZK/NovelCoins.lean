module

public import PQZcash.Hinoki.ZK.NovelRows

@[expose] public section

/-!
# The coins of an opening, from the field elements of the transcript

`Disclosures.Coins` takes every evaluation vector of the opening as an abstract tensor point.
This file builds those coins from what the transcript of `prove_or_verify` produces: points and
scalars of the field (zakura-core `common/crates/hinoki/src/pcs/beep/mod.rs:740-995`). The
construction is computable, so the public check of `PruneCheck` can be run on its result.

## Objects

* `sVal β b y`, `shatVal β b y` and `xVal β i y` compute the values at `y` of `Novel.S`,
  `Novel.Shat` and `Novel.Xpoly` with field operations only (`sVal_eq`, `shatVal_eq`,
  `xVal_eq`). `sVal` is the loop of `NovelBasis::subspace` (`pcs/commitment.rs:238-243`).
* `typeVal β k m y` is `NovelRows.typeFun β k m y`, computably (`typeVal_eq`).
* `shiftPoint β s L m y` is the tensor point on `L` lane bits whose lane bit `b` has the direction
  `Shat β (s + b) y` and whose values functional is `typeFun β (s + L) m y`. These are the entries
  `X_(2^s i)(y)` of `NovelBasis::at`: the part of `basis.at(log, y)` that is left after `s` lower
  index bits are split off (`evalPt_shiftPoint`).
* `Raw B G` holds the field elements of one opening, and `novelCoins β raw` is the
  `Disclosures.Coins` they give.

## Which point becomes which vector

| point | Rust | tensor point |
|---|---|---|
| binding point `z` | `batch_interleaved`, `:775-782` | lane bit `b`: `z^(2^b)`; values: `shiftPoint` with `s = 0` at `z^(2^lanes₀)` |
| DEEP point `ζ`, round 0 of level 0 | `interleaved_evaluation_weights`, `:796-800` | lane bit `b ≥ 1`: `ζ^(2^(b-1))`; values: `shiftPoint` with `s = 0` at `ζ^(2^(lanes₀-1))` |
| DEEP point `ζ`, round `k ≥ 1` of level 0 | `basis.at(log, ζ)`, `:801-808` | lane bit `b > k`: `Shat β (b-k-1) ζ`; values: `shiftPoint` with `s = lanes₀-k-1` |
| binding point at the switch, opened position of level 0 | `basis.at`, `:887-892`, `basis.scaled_at`, `:962-971` | `shiftPoint` with `s = 0` at the point |
| DEEP point `ζ`, round `k` of level 1 | `basis.at(log, ζ)`, `:801-808` | lane bit `b > k`: `Shat β (b-k-1) ζ`; values: `typeFun β (lanes₁-k-1)` |
| opened position of level 1 | `basis.at`, `:917-920` | `evalFun` at the position |

Only round 0 of level 0 is `initial_fold` in the Rust (`:796`), so the first round of level 1
uses `basis.at` like the later rounds. The positions are the field elements
`F::from_bits(index)`; `Raw` holds them as field elements.

## What is proved

* `evalPt_shiftPoint`: a DEEP point of a round `k ≥ 1` reads the entry at index `i` of the folded
  table against `X_i(ζ)`.

Every vector of the Rust is a tensor point of the shape that `Disclosures.Coins` asks for. The
DEEP points of the rounds are stated for the points, not for the iterated `Level.Coins.tail`.
Nothing here says that the coins satisfy the public predicate `Prune.GoodSPruned`.
-/

namespace PQZcash.Hinoki.ZK.NovelCoins

open LinearMap Module Polynomial Fold Peel Level Disclosures Novel NovelRows

/-! ## The values of the basis polynomials -/

section Values

variable {B : Type*} [Field B] (β : ℕ → B)

/-- The value of the subspace polynomial `S β b` at `y`: the loop `value *= value + normalizer`
of `NovelBasis::subspace`. -/
def sVal : ℕ → B → B
  | 0, y => y
  | b + 1, y => sVal b y * (sVal b y + sVal b (β b))

/-- The computable loop `sVal` gives the value of the subspace polynomial `S β b` at `y`. It moves
the computed coins to the polynomial statements of `Novel`. -/
theorem sVal_eq (b : ℕ) (y : B) : sVal β b y = (S β b).eval y := by
  induction b generalizing y with
  | zero => simp [sVal, S_zero]
  | succ b ih => rw [sVal, eval_S_succ, normalizer, ih, ih]

/-- The value of the normalized subspace polynomial `Shat β b` at `y`. -/
def shatVal (b : ℕ) (y : B) : B := sVal β b y * (sVal β b (β b))⁻¹

/-- The computable `shatVal` gives the value of `Shat β b` at `y`. The directions of `shiftPoint`
are then values of `Shat`, as the coin-free and rank bounds need. -/
theorem shatVal_eq (b : ℕ) (y : B) : shatVal β b y = (Shat β b).eval y := by
  rw [shatVal, eval_Shat, normalizer, sVal_eq, sVal_eq]

/-- The value of the basis polynomial `Xpoly β i` at `y`: the product of `shatVal β b y` over
the set bits `b` of `i`. -/
def xVal (i : ℕ) (y : B) : B :=
  (((List.range i).filter fun b => i.testBit b).map fun b => shatVal β b y).prod

/-- The computable `xVal` gives the value of the basis polynomial `Xpoly β i` at `y`. This is how a
computed row is read as a polynomial value in the degree counts and the coin-free bounds. -/
theorem xVal_eq (i : ℕ) (y : B) : xVal β i y = (Xpoly β i).eval y := by
  have h : (Finset.range i).filter (fun b => i.testBit b) =
      ((List.range i).filter fun b => i.testBit b).toFinset := by
    ext b
    simp
  rw [Xpoly, eval_prod, h, List.prod_toFinset _ (List.nodup_range.filter _), xVal]
  simp only [shatVal_eq]

/-- `NovelRows.typeFun`, with the values of the basis polynomials computed by `xVal`. -/
def typeVal (k m : ℕ) (y : B) : Dual B (Fin m → B) where
  toFun u := ∑ i, u i * xVal β (2 ^ k * i) y
  map_add' u v := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' a u := by simp [Finset.mul_sum, mul_assoc]

/-- The computable `typeVal` is `NovelRows.typeFun`. So the values functional of `shiftPoint` is the
one that the statements about tensor points read. -/
theorem typeVal_eq (k m : ℕ) (y : B) : typeVal β k m y = typeFun β k m y :=
  LinearMap.ext fun u => by simp [typeVal, typeFun, xVal_eq]

/-- The tensor point of the entries `X_(2^s i)(y)`: lane bit `b` has the direction
`Shat β (s + b) y`, and the values are read against `i ↦ X_(2^(s + L) i)(y)`. -/
def shiftPoint (s L m : ℕ) (y : B) : Point B (Fin m → B) L :=
  (fun b => shatVal β (s + b) y, typeVal β (s + L) m y)

/-- The basis polynomial of `2^s` times the number of a lane is the product of `Shat β (s + b)`
over the set bits `b` of the lane. -/
theorem Xpoly_two_pow_mul_laneVal (s : ℕ) : ∀ {L : ℕ} (lam : Fin L → Fin 2),
    Xpoly β (2 ^ s * laneVal lam) = ∏ b : Fin L, if lam b = 1 then Shat β (s + b) else 1
  | 0, lam => by simp [laneVal, Xpoly_zero]
  | L + 1, lam => by
    have ih := Xpoly_two_pow_mul_laneVal s (fun b : Fin L => lam b.castSucc)
    have hlt : laneVal (fun b : Fin L => lam b.castSucc) < 2 ^ L := sum_bits_lt _
    have hsplit : laneVal lam = laneVal (fun b : Fin L => lam b.castSucc) +
        (lam (Fin.last L)).val * 2 ^ L := by
      simp [laneVal, Fin.sum_univ_castSucc]
    rw [Fin.prod_univ_castSucc, hsplit]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← ih]
    obtain h | h : lam (Fin.last L) = 0 ∨ lam (Fin.last L) = 1 := by
      generalize lam (Fin.last L) = c
      fin_cases c <;> simp
    · simp [h]
    · simp only [h, ↓reduceIte]
      have hlt' : 2 ^ s * laneVal (fun b : Fin L => lam b.castSucc) < 2 ^ (s + L) := by
        rw [pow_add]
        exact Nat.mul_lt_mul_of_pos_left hlt (Nat.two_pow_pos s)
      have e : 2 ^ s * (laneVal (fun b : Fin L => lam b.castSucc) + (1 : Fin 2).val * 2 ^ L) =
          2 ^ s * laneVal (fun b : Fin L => lam b.castSucc) + 2 ^ (s + L) := by
        rw [pow_add]
        simp [mul_add]
      rw [e, Xpoly_add_two_pow β hlt']

/-- The lane coefficient of the directions `Shat β (s + b) y` is `X_(2^s lam)(y)`. -/
theorem laneWeight_shatVal (s : ℕ) {L : ℕ} (y : B) (lam : Fin L → Fin 2) :
    laneWeight (fun b : Fin L => shatVal β (s + b) y) lam =
      (Xpoly β (2 ^ s * laneVal lam)).eval y := by
  rw [Xpoly_two_pow_mul_laneVal, eval_prod, laneWeight]
  refine Finset.prod_congr rfl fun b _ => ?_
  split_ifs <;> simp [shatVal_eq]

end Values

/-! ## The coins -/

section Coins

variable {B : Type*} [Field B] (β : ℕ → B) {G : Geometry}

/-- The field elements that the transcript of one opening produces, in the order of
`prove_or_verify`. A position is the field element `F::from_bits(index)`. -/
structure Raw (B : Type*) (G : Geometry) where
  /-- The binding points (`Policy::binding_points`, `pcs/beep/mod.rs:769`). -/
  pinPoint : Fin G.pins → B
  /-- The scalar of the claim in the first batch (`gamma[0]`, `:773`). -/
  pinScale : B
  /-- The scalars of the binding points in the first batch (`gamma[1..]`, `:773`). -/
  pinCoeff : Fin G.pins → B
  /-- The fold challenges of level 0 (`:836`). -/
  x₀ : Fin G.lanes₀ → B
  /-- The scalars of the weights after each round of level 0 (`gamma[0]`, `:852`). -/
  scale₀ : Fin G.lanes₀ → B
  /-- The DEEP points of level 0 (`:790`). -/
  deepPoint₀ : (k : Fin G.lanes₀) → Fin (G.deep₀ k) → B
  /-- The scalars of the DEEP points of level 0 (`gamma[1..]`, `:852`). -/
  coeff₀ : (k : Fin G.lanes₀) → Fin (G.deep₀ k) → B
  /-- The scalar of the claim in the batch at the switch (`gamma[0]`, `:957`). -/
  switchScale : B
  /-- The binding points at the switch (`:887-892`). -/
  switchPoint : Fin G.switchPins → B
  /-- The scalars of the binding points at the switch (`:957`). -/
  switchCoeff : Fin G.switchPins → B
  /-- The opened positions of level 0 (`:912`), as field elements. -/
  pos₀ : Fin G.queries₀ → B
  /-- The scalars of the opened positions of level 0 at the switch (`:962-971`). -/
  columnCoeff : Fin G.queries₀ → B
  /-- The fold challenges of level 1. -/
  x₁ : Fin G.lanes₁ → B
  /-- The scalars of the weights after each round of level 1. -/
  scale₁ : Fin G.lanes₁ → B
  /-- The DEEP points of level 1. -/
  deepPoint₁ : (k : Fin G.lanes₁) → Fin (G.deep₁ k) → B
  /-- The scalars of the DEEP points of level 1. -/
  coeff₁ : (k : Fin G.lanes₁) → Fin (G.deep₁ k) → B
  /-- The opened positions of level 1 (`:912`), as field elements. -/
  pos₁ : Fin G.queries₁ → B

/-- The coins of an opening for the novel basis `β`, from the field elements of the transcript.
The table in the module docstring says which Rust vector each tensor point is. -/
def novelCoins (raw : Raw B G) : Coins B G where
  pinScale := raw.pinScale
  pinCoeff := raw.pinCoeff
  pinDir := fun i b => raw.pinPoint i ^ 2 ^ (b : ℕ)
  pinMid := fun i => shiftPoint β 0 G.lanes₁ G.finalWords (raw.pinPoint i ^ 2 ^ G.lanes₀)
  x₀ := raw.x₀
  scale₀ := raw.scale₀
  coeff₀ := raw.coeff₀
  dir₀ := fun k m b =>
    if (k : ℕ) = 0 then raw.deepPoint₀ k m ^ 2 ^ ((b : ℕ) - 1)
    else shatVal β ((b : ℕ) - (k + 1)) (raw.deepPoint₀ k m)
  mid₀ := fun k m =>
    if (k : ℕ) = 0 then
      shiftPoint β 0 G.lanes₁ G.finalWords (raw.deepPoint₀ k m ^ 2 ^ (G.lanes₀ - 1))
    else shiftPoint β (G.lanes₀ - (k + 1)) G.lanes₁ G.finalWords (raw.deepPoint₀ k m)
  switchScale := raw.switchScale
  switchCoeff := raw.switchCoeff
  switchPin := fun i => shiftPoint β 0 G.lanes₁ G.finalWords (raw.switchPoint i)
  columnCoeff := raw.columnCoeff
  column₀ := fun a => shiftPoint β 0 G.lanes₁ G.finalWords (raw.pos₀ a)
  level₁ :=
    { x := raw.x₁
      scale := raw.scale₁
      coeff := raw.coeff₁
      dir := fun k m b => shatVal β ((b : ℕ) - (k + 1)) (raw.deepPoint₁ k m)
      base := fun k m => typeVal β (G.lanes₁ - (k + 1)) G.finalWords (raw.deepPoint₁ k m) }
  column₁ := fun a => typeVal β 0 G.finalWords (raw.pos₁ a)

end Coins

/-! ## The DEEP points of the rounds -/

section Deep

variable {B : Type*} [Field B] (β : ℕ → B)

/-- The functional of `shiftPoint` reads the entry at lane `lam` and index `i` against
`X_(2^s (lam + 2^L i))(y)`. -/
theorem evalPt_shiftPoint (s L m : ℕ) (y : B) (T : Tab L (Fin m → B)) :
    evalPt (shiftPoint β s L m y) T =
      ∑ lam, ∑ i : Fin m, T lam i * (Xpoly β (2 ^ s * (laneVal lam + 2 ^ L * i))).eval y := by
  rw [evalPt, tens_apply]
  refine Finset.sum_congr rfl fun lam _ => ?_
  have hlane : laneVal lam < 2 ^ L := sum_bits_lt lam
  change laneWeight (fun b : Fin L => shatVal β (s + b) y) lam * typeVal β (s + L) m y (T lam) = _
  rw [laneWeight_shatVal, typeVal_eq, typeFun, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hlt : 2 ^ s * laneVal lam < 2 ^ (s + L) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_left hlane (Nat.two_pow_pos s)
  have e : 2 ^ s * (laneVal lam + 2 ^ L * (i : ℕ)) =
      2 ^ s * laneVal lam + 2 ^ (s + L) * (i : ℕ) := by
    rw [pow_add]
    ring
  rw [e, Xpoly_add_two_pow_mul β hlt, eval_mul]
  ring

end Deep

end PQZcash.Hinoki.ZK.NovelCoins
