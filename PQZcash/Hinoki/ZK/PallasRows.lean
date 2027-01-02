module

public import PQZcash.Hinoki.ZK.PallasSum
public import PQZcash.Hinoki.ZK.Fp64Rows

@[expose] public section

/-!
# Rows 2 to 10 and the Pallas congruence, from the committed bits

`Fp64Rows` leaves two things as parameters of a `Bridge`: the lifted Pallas congruence of row 15
and the clear values of the masked messages of the Pallas reduction. This file defines both, and
the terms of the column sums of row 11, from public data and the committed bits. The rows are
those of `notes/schedule.md`, and its "Seventh pass" has the reading of the Rust
(`proof/reductions/masked_pallas.rs`, `proof/reductions/pallas_gate_sumcheck/mod.rs`,
`pcs/bitz/mod.rs:316-349`, zakura-core at `aebabca8`).

This is a model, by reading, of the designed prover with placement S. The pad words of the
Pallas reduction are listed in the order of their draws (`padList`), and the address of word `i`
is the parameter `Pallas.pallasPad`. The third word of a triple is the product of the first two.

## The two branches of the products

The Rust checks the products of row 5 in one of two ways (`batch_products`,
`masked_pallas.rs:44-48`, READ at zakura-core `8fd5d966`, as are the lines of this section).
With four products or more it runs the product sumcheck of rows 7 to 9 over all of them, with
one sacrifice at the end. Below four it runs one sacrifice for each product inside row 5
(`Exchange::mul`, `:240-251`) and has no rows 7 to 9 (`finish`, `:368-389`). A product then has
six pad words, the checked triple and the sacrificed one (`product_stride`, `:50-56`;
`prepare`, `:85-98`), and its record has the masked operands, the challenge and the two
differences. The replay has both: `opStep` is `masked_product` (`:253-272`) in either branch,
`sacStep` is `sacrifice` (`:274-299`), and `finalStep` asks for the checks of row 9 only when
the products are batched.

## The public replay

`gnext` is one record of the log, and `gfold` the state `GState` after a log. The state keeps
the affine forms in the pad words that the Rust verifier keeps: the linear message, the claim of
the gate sumcheck, the terminal factors and their products, the checks, the claim after the
projection, the claim of the product sumcheck, and the final claim `out`. A step of a later row
clears what an earlier row would have to redo, so each form is defined only when the rows before
it came in an order that gives it a meaning. The state stops at row 11 (`frozen`).

## The invariant

`PInv` says, for every vector of pad words that begins with the words drawn so far, what each
form of the state evaluates to: the clear linear value, the sum of the gate on the bound tables,
the clear factors and products, zero for every check, and the witness under the final weights
`GState.words` for the claim after the projection and for `out`. The theorems `PInv.linear` to
`PInv.final` are its steps, one for each row. They are statements about forms and values, with
no schedule; `PallasBridge` runs them along a reachable state.

## What is a parameter

`Gate`: the batched relation at an equation point, with the factor tables as linear forms in the
witness slots. `Pallas.limbs`: where the slots are in the committed bits. `Pallas.C`: the
canonical representatives of the field.
-/

namespace PQZcash.Hinoki.ZK.Recovery

open PQZcash.Oracle PQZcash.Fields Schedule Checks Finset

/-! ## The batched relation -/

/-- The batched Pallas relation at one equation point, as public data (`batch`,
`proof/mod.rs:214-235`; `Layout::tables`, `pallas_gate_sumcheck/mod.rs:150-185`). Entry `i` of
factor `j` of group `g` is the linear form `∑ s, coef g j i s * v s` in the values `v` of the
witness slots. -/
structure Gate (K : Type) where
  /-- The weights of the linear part. -/
  words : ℕ → K
  /-- The constant. -/
  constant : K
  /-- The coefficients of the factor tables: group, factor, entry, slot. -/
  coef : ℕ → ℕ → ℕ → ℕ → K

namespace Gate

variable {K : Type} [CommRing K] (G : Gate K)

/-- The factor tables on the slot values `v`. -/
def table (slots : ℕ) (v : ℕ → K) (g j i : ℕ) : K := ∑ s ∈ range slots, G.coef g j i s * v s

/-- The linear part on the slot values `v`. -/
def linear (slots : ℕ) (v : ℕ → K) : K := ∑ s ∈ range slots, G.words s * v s

/-- The coefficient of slot `s` in factor `j` of group `g` at a point (`project_factors`,
`pallas_gate_sumcheck/mod.rs:239-292`). -/
def bound (point : List K) (g j s : ℕ) : K := tableAt point fun i => G.coef g j i s

/-- A factor at a point is the linear form of the bound coefficients. -/
theorem tableAt_table (slots : ℕ) (v : ℕ → K) (point : List K) (g j : ℕ) :
    tableAt point (G.table slots v g j) = ∑ s ∈ range slots, G.bound point g j s * v s :=
  tableAt_linear point slots _ v

end Gate

section Replay

variable {Fp : Type} [Field Fp] {p : Profile}

/-! ## The state of the public replay -/

/-- What rows 1 to 10 leave in the log, as the verifier keeps it: forms in the pad words
(`Exchange`, `masked_pallas.rs:176-197`). -/
structure GState (p : Profile) (Fp : Type) where
  /-- The number of pad words of the steps so far. -/
  n : ℕ
  /-- Row 11 has come, and the state no longer changes. -/
  frozen : Bool
  /-- The equation point of row 1. -/
  eq : Fin p.eqLog → Fp
  /-- Row 2 has come since row 1. -/
  linOk : Bool
  /-- The form of the linear message of row 2. -/
  lin : Affine Fp
  /-- The claim of the gate sumcheck. -/
  claim : Affine Fp
  /-- The challenges of the rounds of row 3. -/
  point : List Fp
  /-- Factor `j` of group `g` has come since the last round. -/
  facOk : ℕ → ℕ → Bool
  /-- The forms of the terminal factors of row 4. -/
  fac : ℕ → ℕ → Affine Fp
  /-- The number of factors in the product of group `g`, and zero when there is none. -/
  count : ℕ → ℕ
  /-- The form of the product of the first factors of group `g`. -/
  prod : ℕ → Affine Fp
  /-- The index of the first pad word of each product of row 5. -/
  starts : List ℕ
  /-- The forms that the verifier checks to be zero. -/
  checks : List (Affine Fp)
  /-- The scalar of row 6. -/
  eta : Fp
  /-- The claim after the projection of row 6. -/
  proj : Option (Affine Fp)
  /-- The coordinates of row 7. -/
  mix : List Fp
  /-- Row 7 has come since the last product, and the products fit the cube. -/
  bOk : Bool
  /-- The claim of the product sumcheck. -/
  bclaim : Affine Fp
  /-- The challenges of the rounds of row 8. -/
  bpoint : List Fp
  /-- Row 9 has come since row 7. -/
  tOk : Bool
  /-- The final claim of row 10. -/
  out : Option (Affine Fp)

namespace GState

/-- The state of an empty log. -/
def init : GState p Fp where
  n := 0
  frozen := false
  eq := fun _ => 0
  linOk := false
  lin := Affine.const 0
  claim := Affine.const 0
  point := []
  facOk := fun _ _ => false
  fac := fun _ _ => Affine.const 0
  count := fun _ => 0
  prod := fun _ => Affine.const 0
  starts := []
  checks := []
  eta := 0
  proj := none
  mix := []
  bOk := false
  bclaim := Affine.const 0
  bpoint := []
  tOk := false
  out := none

/-- Forget what rows 4 to 10 left. A new round does this. -/
def toRounds (st : GState p Fp) : GState p Fp :=
  { st with
    facOk := fun _ _ => false, count := fun _ => 0, starts := [], checks := [], proj := none,
    bOk := false, tOk := false, out := none }

/-- Forget what rows 6 to 10 left. A new factor or product does this. -/
def toFactors (st : GState p Fp) : GState p Fp :=
  { st with proj := none, bOk := false, tOk := false, out := none }

/-- The first table of the product sumcheck: the first pad of each product
(`masked_pallas.rs:315-318`). -/
def tableA (st : GState p Fp) (π : ℕ → Fp) (k : ℕ) : Fp :=
  if k < st.starts.length then π (st.starts.getD k 0) else 0

/-- The second table of the product sumcheck: the second pad of each product with its weight
(`masked_pallas.rs:319-323`). -/
def tableB (st : GState p Fp) (π : ℕ → Fp) (k : ℕ) : Fp :=
  if k < st.starts.length then π (st.starts.getD k 0 + 1) * eqW st.mix k else 0

/-- The claim of the product sumcheck before its rounds: the third pads with the weights of
`mix` (`masked_pallas.rs:304-313`). -/
def mixForm (st : GState p Fp) (mix : List Fp) : Affine Fp :=
  Affine.sumScaled ((List.range st.starts.length).map fun k =>
    (eqW mix k, Affine.word (st.starts.getD k 0 + 2)))

/-- The form of the first table at the point of the product sumcheck
(`masked_pallas.rs:338-345`). -/
def leftForm (st : GState p Fp) : Affine Fp :=
  Affine.sumScaled ((List.range st.starts.length).map fun k =>
    (eqW st.bpoint k, Affine.word (st.starts.getD k 0)))

/-- The form of the second table at the point of the product sumcheck
(`masked_pallas.rs:346-353`). -/
def rightForm (st : GState p Fp) : Affine Fp :=
  Affine.sumScaled ((List.range st.starts.length).map fun k =>
    (eqW st.bpoint k * eqW st.mix k, Affine.word (st.starts.getD k 0 + 1)))

/-- The final form for the scalar `η`: the claim `a` plus the checks with the powers of `η`
(`finish`, `masked_pallas.rs:371-377`). -/
def value (st : GState p Fp) (a : Affine Fp) (η : Fp) : Affine Fp :=
  a.addScaled (Affine.sumScaled ((List.range st.checks.length).map fun k =>
    (η ^ (k + 1), st.checks.getD k (Affine.const 0)))) 1

/-- The form `leftForm` evaluates to the first table of the product sumcheck at its point:
`tableAt st.bpoint (st.tableA π)`. It needs the products to fit in `2 ^ batchRounds` entries and the
point to be complete. Used by `PInv.terminal` for the checks of row 9. -/
theorem eval_leftForm (st : GState p Fp) (hsz : st.starts.length ≤ 2 ^ p.batchRounds)
    (hlen : st.bpoint.length = p.batchRounds) (π : ℕ → Fp) :
    st.leftForm.eval π = tableAt st.bpoint (st.tableA π) := by
  rw [leftForm, Affine.eval_sumScaled, List.map_map, sum_map_range', tableAt, hlen,
    ← sum_range_lt hsz]
  refine sum_congr rfl fun k _ => ?_
  by_cases hk : k < st.starts.length
  · simp only [tableA, Function.comp, Affine.eval_word, hk, ↓reduceIte]
  · simp only [tableA, hk, ↓reduceIte, mul_zero]

/-- The form `rightForm` evaluates to the second table of the product sumcheck at its point, under
the same hypotheses as `eval_leftForm`. Used by `PInv.terminal` for the checks of row 9. -/
theorem eval_rightForm (st : GState p Fp) (hsz : st.starts.length ≤ 2 ^ p.batchRounds)
    (hlen : st.bpoint.length = p.batchRounds) (π : ℕ → Fp) :
    st.rightForm.eval π = tableAt st.bpoint (st.tableB π) := by
  rw [rightForm, Affine.eval_sumScaled, List.map_map, sum_map_range', tableAt, hlen,
    ← sum_range_lt hsz]
  refine sum_congr rfl fun k _ => ?_
  by_cases hk : k < st.starts.length
  · simp only [tableB, Function.comp, Affine.eval_word, hk, ↓reduceIte]
    ring
  · simp only [tableB, hk, ↓reduceIte, mul_zero]

end GState

/-- The exponent of the scalar of row 6 for the first factor of group `g`, less one: the number
of factors of the groups before it. -/
def offset (p : Profile) (g : ℕ) : ℕ := (p.groups.take g).sum

/-- The weights of the witness slots in the final claim: those of the linear part, plus the
coefficients of each terminal factor at the point with its power of the scalar of row 6
(`project_factors`, `pallas_gate_sumcheck/mod.rs:239-292`). The column sums of row 11 read their
digits (`proof/prover.rs:86-95`). -/
def GState.words (st : GState p Fp) (G : Gate Fp) (s : ℕ) : Fp :=
  G.words s + ∑ g ∈ range p.groups.length, ∑ j ∈ range (p.groups.getD g 0),
    st.eta ^ (offset p g + j + 1) * G.bound st.point g j s

/-! ## The steps of the replay -/

/-- Row 2: the linear message `m` under pad word `n`, and the first claim
(`masked_pallas.rs:394-401`). -/
def linStep (gate : (Fin p.eqLog → Fp) → Gate Fp) (st : GState p Fp) (m : Fp) : GState p Fp :=
  { st.toRounds with
    linOk := true
    lin := Affine.unmask m st.n
    claim := (Affine.const (-(gate st.eq).constant)).addScaled (Affine.unmask m st.n) (-1)
    point := [] }

/-- A round of row 3: the coefficients `m` under the pad words from `n`, and the challenge `r`
(`pallas_gate_sumcheck/mod.rs:197-216`). -/
def gateStep (st : GState p Fp) (m : Fin p.degree → Fp) (r : Fp) : GState p Fp :=
  { st.toRounds with
    claim := Affine.gateForm r st.claim m st.n
    point := st.point ++ [r] }

/-- Row 4: factor `j` of group `g`, sent as `m` under pad word `n`. The first factor starts the
product of its group (`pallas_gate_sumcheck/mod.rs:218-233`). -/
def facStep (st : GState p Fp) (g j : ℕ) (m : Fp) : GState p Fp :=
  { st.toFactors with
    facOk := fun g' j' => if g' = g ∧ j' = j then true else st.facOk g' j'
    fac := fun g' j' => if g' = g ∧ j' = j then Affine.unmask m st.n else st.fac g' j'
    count := fun g' => if g' = g ∧ j = 0 then 1 else st.count g'
    prod := fun g' => if g' = g ∧ j = 0 then Affine.unmask m st.n else st.prod g' }

/-- Row 5: the product of group `g` gains factor `j`, from the masked operands
(`masked_product`, `masked_pallas.rs:249-268`). The product has a meaning when its `j` factors
and factor `j` came before; otherwise the group has no product. The step is the same in both
branches of the products. -/
def opStep (st : GState p Fp) (g j : ℕ) : Option (Fp × Fp) → GState p Fp
  | some (x, y) =>
    if st.count g = j ∧ 0 < j ∧ st.facOk g j = true then
      { st.toFactors with
        count := fun g' => if g' = g then j + 1 else st.count g'
        prod := fun g' => if g' = g then Affine.product x y st.n else st.prod g'
        starts := st.starts ++ [st.n]
        checks := st.checks ++
          [(Affine.unmask x st.n).addScaled (st.prod g) (-1),
            (Affine.unmask y (st.n + 1)).addScaled (st.fac g j) (-1)] }
    else { st.toFactors with count := fun g' => if g' = g then 0 else st.count g' }
  | none => { st.toFactors with count := fun g' => if g' = g then 0 else st.count g' }

/-- Row 5 below four products: the sacrifice of the product whose six pad words start at `n`,
for the challenge `τ` and the differences `d` and `e`. The three checks are those of the
sacrifice of row 9, on the words of this product (`sacrifice`, `masked_pallas.rs:274-299`, READ
at `8fd5d966`; `Exchange::mul` runs it after `masked_product` when the products are not batched,
`:240-251`). A record of the batched branch has no sacrifice, and the state is unchanged. -/
def sacStep (st : GState p Fp) (n : ℕ) : Option (Fp × Fp × Fp) → GState p Fp
  | some (τ, d, e) =>
    { st with
      checks := st.checks ++
        [((Affine.const d).addScaled (Affine.word n) (-1)).addScaled (Affine.word (n + 3)) τ,
          ((Affine.const e).addScaled (Affine.word (n + 1)) (-1)).addScaled
            (Affine.word (n + 4)) 1,
          ((((Affine.const (d * e)).addScaled (Affine.word (n + 2)) (-1)).addScaled
            (Affine.word (n + 5)) τ).addScaled (Affine.word (n + 3)) (τ * e)).addScaled
              (Affine.word (n + 4)) d] }
  | none => st

/-- Every group has its factors and the product of all of them. -/
def ready (p : Profile) (st : GState p Fp) : Bool :=
  (List.range p.groups.length).all fun g =>
    (decide (0 < p.groups.getD g 0) && decide (st.count g = p.groups.getD g 0)) &&
      (List.range (p.groups.getD g 0)).all fun j => st.facOk g j

/-- Row 6: the check that the products of the groups sum to the claim
(`pallas_gate_sumcheck/mod.rs:234-235`), and the claim for the scalar `η`: the linear message
plus the factors with the powers of `η` (`masked_pallas.rs:403-411`). -/
def projStep (st : GState p Fp) (η : Fp) : GState p Fp :=
  if st.linOk = true ∧ st.point.length = p.gateRounds ∧ ready p st = true then
    { st.toFactors with
      eta := η
      checks := st.checks ++
        [(Affine.sumScaled ((List.range p.groups.length).map fun g =>
          ((1 : Fp), st.prod g))).addScaled st.claim (-1)]
      proj := some (st.lin.addScaled (Affine.sumScaled ((List.range p.groups.length).map fun g =>
        ((1 : Fp), Affine.sumScaled ((List.range (p.groups.getD g 0)).map fun j =>
          (η ^ (offset p g + j + 1), st.fac g j))))) 1) }
  else { st.toFactors with eta := η }

/-- Row 7: the coordinates `mix`, and the claim of the product sumcheck
(`masked_pallas.rs:300-313`). -/
def mixStep (st : GState p Fp) (mix : List Fp) : GState p Fp :=
  { st with
    mix := mix
    bOk := decide (st.starts.length ≤ 2 ^ p.batchRounds)
    bclaim := st.mixForm mix
    bpoint := []
    tOk := false
    out := none }

/-- A round of row 8: the two coefficients under the pad words `n` and `n + 1`, and the
challenge `x` (`masked_pallas.rs:327-337`). -/
def broundStep (st : GState p Fp) (m₀ m₁ x : Fp) : GState p Fp :=
  { st with
    bclaim := Affine.roundForm x st.bclaim (Affine.unmask m₀ st.n) (Affine.unmask m₁ (st.n + 1))
    bpoint := st.bpoint ++ [x]
    tOk := false
    out := none }

/-- Row 9: the product of the two tables at the point, with its sacrifice. The six checks are
the two of the operands, the three of the sacrifice, and the product against the claim
(`masked_pallas.rs:338-360`, `270-295`). -/
def termStep (st : GState p Fp) (x y τ d e : Fp) : GState p Fp :=
  if st.bOk = true ∧ st.bpoint.length = p.batchRounds then
    { st with
      checks := st.checks ++
        [(Affine.unmask x st.n).addScaled st.leftForm (-1),
          (Affine.unmask y (st.n + 1)).addScaled st.rightForm (-1),
          ((Affine.const d).addScaled (Affine.word st.n) (-1)).addScaled
            (Affine.word (st.n + 3)) τ,
          ((Affine.const e).addScaled (Affine.word (st.n + 1)) (-1)).addScaled
            (Affine.word (st.n + 4)) 1,
          ((((Affine.const (d * e)).addScaled (Affine.word (st.n + 2)) (-1)).addScaled
            (Affine.word (st.n + 5)) τ).addScaled (Affine.word (st.n + 3)) (τ * e)).addScaled
              (Affine.word (st.n + 4)) d,
          (Affine.product x y st.n).addScaled st.bclaim (-1)]
      tOk := true
      out := none }
  else { st with tOk := false, out := none }

/-- Row 10: the final claim for the scalar `η`, when the claim of row 6 and the checks of row 9
are there and the form names only pad words drawn so far, at most `N` of them
(`finish`, `masked_pallas.rs:364-385`, READ at `aebabca8`). Below four products there is no row 9
and its checks are not asked for (`finish`, `masked_pallas.rs:372-374`, READ at `8fd5d966`). -/
def finalStep (N : ℕ) (st : GState p Fp) (η : Fp) : GState p Fp :=
  { st with
    out := st.proj.bind fun a =>
      if (st.tOk = true ∨ p.batched = false) ∧ st.n ≤ N ∧
          ∀ x ∈ (st.value a η).terms, x.1 < st.n then
        some (st.value a η)
      else none }

/-! ## The invariant of the replay -/

/-- What the forms of the state evaluate to, on every vector `π` of pad words that begins with
the words `l` drawn so far, for the slot values `v`.

* `lin`, `claim`: the linear message is the linear part, and the claim is the sum of the gate
  on the tables bound to the challenges so far.
* `fac`, `prod`: a factor is its table at the point, and the product of a group is the product
  of its first factors.
* `starts`: the third pad word of a product is the product of the first two, and all three are
  drawn.
* `checks`: every check is zero.
* `proj`, `out`: the claim after the projection and the final claim are the slot values under
  the weights `GState.words`. The final claim names pad words below `N` that are drawn.
* `batch`: the products fit the cube, and the claim of the product sumcheck is the sum of the
  bound tables. -/
structure PInv (gate : (Fin p.eqLog → Fp) → Gate Fp) (slots N : ℕ) (v : ℕ → Fp)
    (st : GState p Fp) (l : List Fp) : Prop where
  /-- The linear message is the linear part. -/
  lin : st.linOk = true → ∀ π, Agree π l → st.lin.eval π = (gate st.eq).linear slots v
  /-- The claim is the sum of the gate on the bound tables. -/
  claim : st.linOk = true → st.point.length ≤ p.gateRounds → ∀ π, Agree π l →
    st.claim.eval π = gateSum p.groups (p.gateRounds - st.point.length) fun g j =>
      bindAll st.point ((gate st.eq).table slots v g j)
  /-- A factor is its table at the point. -/
  fac : ∀ g j, st.facOk g j = true → ∀ π, Agree π l →
    (st.fac g j).eval π = tableAt st.point ((gate st.eq).table slots v g j)
  /-- The product of a group is the product of its first factors. -/
  prod : ∀ g, 0 < st.count g → ∀ π, Agree π l →
    (st.prod g).eval π =
      ∏ j ∈ range (st.count g), tableAt st.point ((gate st.eq).table slots v g j)
  /-- The pad words of a product are drawn, and the third is the product of the first two. -/
  starts : ∀ s ∈ st.starts, s + 2 < l.length ∧ ∀ π, Agree π l → π (s + 2) = π s * π (s + 1)
  /-- Every check is zero. -/
  checks : ∀ c ∈ st.checks, ∀ π, Agree π l → c.eval π = 0
  /-- The claim after the projection is the slot values under the final weights. -/
  proj : ∀ a, st.proj = some a → ∀ π, Agree π l →
    a.eval π = ∑ s ∈ range slots, st.words (gate st.eq) s * v s
  /-- The claim of the product sumcheck is the sum of the bound tables. -/
  batch : st.bOk = true → st.starts.length ≤ 2 ^ p.batchRounds ∧
    (st.bpoint.length ≤ p.batchRounds → ∀ π, Agree π l →
      st.bclaim.eval π = cubeSum (p.batchRounds - st.bpoint.length)
        (bindAll st.bpoint (st.tableA π)) (bindAll st.bpoint (st.tableB π)))
  /-- The final claim is the slot values under the final weights. -/
  out : ∀ a, st.out = some a → (∀ x ∈ a.terms, x.1 < N) ∧ (∀ x ∈ a.terms, x.1 < l.length) ∧
    ∀ π, Agree π l → a.eval π = ∑ s ∈ range slots, st.words (gate st.eq) s * v s

namespace PInv

variable {gate : (Fin p.eqLog → Fp) → Gate Fp} {slots N : ℕ} {v : ℕ → Fp} {st : GState p Fp}
  {l : List Fp}

/-- The invariant survives later draws. -/
theorem mono (I : PInv gate slots N v st l) (l' : List Fp) :
    PInv gate slots N v st (l ++ l') where
  lin := fun h π hπ => I.lin h π hπ.left
  claim := fun h h' π hπ => I.claim h h' π hπ.left
  fac := fun g j h π hπ => I.fac g j h π hπ.left
  prod := fun g h π hπ => I.prod g h π hπ.left
  starts := fun s hs => ⟨by
    have := (I.starts s hs).1
    rw [List.length_append]
    omega, fun π hπ => (I.starts s hs).2 π hπ.left⟩
  checks := fun c hc π hπ => I.checks c hc π hπ.left
  proj := fun a h π hπ => I.proj a h π hπ.left
  batch := fun h => ⟨(I.batch h).1, fun h' π hπ => (I.batch h).2 h' π hπ.left⟩
  out := fun a h => ⟨(I.out a h).1, fun x hx => by
    have := (I.out a h).2.1 x hx
    rw [List.length_append]
    omega, fun π hπ => (I.out a h).2.2 π hπ.left⟩

/-- The invariant does not read the count of the pad words. -/
theorem setN (I : PInv gate slots N v st l) (n : ℕ) :
    PInv gate slots N v { st with n := n } l :=
  ⟨I.lin, I.claim, I.fac, I.prod, I.starts, I.checks, I.proj, I.batch, I.out⟩

/-- The invariant does not read `frozen`. -/
theorem setFrozen (I : PInv gate slots N v st l) (b : Bool) :
    PInv gate slots N v { st with frozen := b } l :=
  ⟨I.lin, I.claim, I.fac, I.prod, I.starts, I.checks, I.proj, I.batch, I.out⟩

/-- The invariant survives `GState.toFactors`, which drops the forms of rows 6 to 10: a dropped form
asks nothing. The base of the steps `factor`, `operands` and `projection`. -/
theorem toFactors (I : PInv gate slots N v st l) : PInv gate slots N v st.toFactors l where
  lin := I.lin
  claim := I.claim
  fac := I.fac
  prod := I.prod
  starts := I.starts
  checks := I.checks
  proj := fun a h => by simp [GState.toFactors] at h
  batch := fun h => by simp [GState.toFactors] at h
  out := fun a h => by simp [GState.toFactors] at h

/-- Row 1: a new equation point leaves no form with a meaning. -/
theorem header (e : Fin p.eqLog → Fp) :
    PInv gate slots N v { (GState.init : GState p Fp) with eq := e } l where
  lin := fun h => by simp [GState.init] at h
  claim := fun h => by simp [GState.init] at h
  fac := fun g j h => by simp [GState.init] at h
  prod := fun g h => by simp [GState.init] at h
  starts := fun s hs => by simp [GState.init] at hs
  checks := fun c hc => by simp [GState.init] at hc
  proj := fun a h => by simp [GState.init] at h
  batch := fun h => by simp [GState.init] at h
  out := fun a h => by simp [GState.init] at h

/-- **Row 2.** The first claim is the sum of the gate over the cube. Conditional on `hrel`: the
relation holds for the slot values, as the sum of the gate being minus the constant minus the
linear part. On `hm`: the message is the linear part under pad word `n`. -/
theorem linear
    (hrel : gateSum p.groups p.gateRounds ((gate st.eq).table slots v) =
      -(gate st.eq).constant - (gate st.eq).linear slots v)
    {m : Fp} (hm : ∀ π, Agree π l → m - π st.n = (gate st.eq).linear slots v) :
    PInv gate slots N v (linStep gate st m) l where
  lin := fun _ π hπ => by
    change (Affine.unmask m st.n).eval π = _
    rw [Affine.eval_unmask, hm π hπ]
    rfl
  claim := fun _ _ π hπ => by
    change ((Affine.const (-(gate st.eq).constant)).addScaled (Affine.unmask m st.n) (-1)).eval π
      = gateSum p.groups (p.gateRounds - 0) ((gate st.eq).table slots v)
    rw [Affine.eval_addScaled, Affine.eval_const, Affine.eval_unmask, hm π hπ, Nat.sub_zero, hrel]
    ring
  fac := fun g j h => by simp [linStep, GState.toRounds] at h
  prod := fun g h => by simp [linStep, GState.toRounds] at h
  starts := fun s hs => by simp [linStep, GState.toRounds] at hs
  checks := fun c hc => by simp [linStep, GState.toRounds] at hc
  proj := fun a h => by simp [linStep, GState.toRounds] at h
  batch := fun h => by simp [linStep, GState.toRounds] at h
  out := fun a h => by simp [linStep, GState.toRounds] at h

/-- **A round of row 3.** The claim after the round is the sum of the gate on the tables bound
to one more challenge. Conditional on `hd` and `hdeg`: a round has a message, and no group has
more factors than a round has messages. On `hm`: the messages are the sent coefficients of the
round polynomial under their pad words. -/
theorem round (hd : 0 < p.degree) (hdeg : ∀ k ∈ p.groups, k ≤ p.degree)
    (I : PInv gate slots N v st l) {m : Fin p.degree → Fp} (r : Fp)
    (hm : ∀ π, Agree π l → (fun k : Fin p.degree => m k - π (st.n + k)) =
      sentCoeffs p.degree (roundPoly p.groups (p.gateRounds - st.point.length - 1) fun g j =>
        bindAll st.point ((gate st.eq).table slots v g j))) :
    PInv gate slots N v (gateStep st m r) l where
  lin := I.lin
  claim := fun h hlen π hπ => by
    have hlen' : st.point.length < p.gateRounds := by
      have : (st.point ++ [r]).length ≤ p.gateRounds := hlen
      rw [List.length_append, List.length_singleton] at this
      omega
    obtain ⟨k, hk⟩ : ∃ k, p.gateRounds - st.point.length = k + 1 :=
      ⟨p.gateRounds - st.point.length - 1, by omega⟩
    have h1 : p.gateRounds - st.point.length - 1 = k := by omega
    have h2 : p.gateRounds - (st.point.length + 1) = k := by omega
    have hc := I.claim h hlen'.le π hπ
    have hm' := hm π hπ
    rw [hk] at hc
    rw [h1] at hm'
    change (Affine.gateForm r st.claim m st.n).eval π =
      gateSum p.groups (p.gateRounds - (st.point ++ [r]).length) fun g j =>
        bindAll (st.point ++ [r]) ((gate st.eq).table slots v g j)
    rw [Affine.eval_gateForm, hm', hc, List.length_append, List.length_singleton, h2,
      gateUpdate_gateSum hd p.groups hdeg]
    simp only [bindAll_concat]
  fac := fun g j h => by simp [gateStep, GState.toRounds] at h
  prod := fun g h => by simp [gateStep, GState.toRounds] at h
  starts := fun s hs => by simp [gateStep, GState.toRounds] at hs
  checks := fun c hc => by simp [gateStep, GState.toRounds] at hc
  proj := fun a h => by simp [gateStep, GState.toRounds] at h
  batch := fun h => by simp [gateStep, GState.toRounds] at h
  out := fun a h => by simp [gateStep, GState.toRounds] at h

/-- **Row 4.** Conditional on `hm`: the message is the table of the factor at the point, under
pad word `n`. -/
theorem factor (I : PInv gate slots N v st l) {g j : ℕ} {m : Fp}
    (hm : ∀ π, Agree π l → m - π st.n = tableAt st.point ((gate st.eq).table slots v g j)) :
    PInv gate slots N v (facStep st g j m) l :=
  { I.toFactors with
    fac := fun g' j' h π hπ => by
      change (if g' = g ∧ j' = j then true else st.facOk g' j') = true at h
      change (if g' = g ∧ j' = j then Affine.unmask m st.n else st.fac g' j').eval π =
        tableAt st.point ((gate st.eq).table slots v g' j')
      by_cases hg : g' = g ∧ j' = j
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hg), Affine.eval_unmask, hm π hπ, hg.1, hg.2]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hg)] at h ⊢
        exact I.fac g' j' h π hπ
    prod := fun g' h π hπ => by
      change 0 < (if g' = g ∧ j = 0 then 1 else st.count g') at h
      change (if g' = g ∧ j = 0 then Affine.unmask m st.n else st.prod g').eval π =
        ∏ i ∈ range (if g' = g ∧ j = 0 then 1 else st.count g'),
          tableAt st.point ((gate st.eq).table slots v g' i)
      by_cases hg : g' = g ∧ j = 0
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hg), ite_eq_left_of_eq_true _ _ (eq_true hg),
          Affine.eval_unmask, hm π hπ, range_one, prod_singleton, hg.1, hg.2]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hg)] at h
        rw [ite_eq_right_of_eq_false _ _ (eq_false hg), ite_eq_right_of_eq_false _ _ (eq_false hg)]
        exact I.prod g' h π hπ }

/-- **Row 5.** The product of the group gains a factor, and the two checks of the operands are
zero. Conditional on `h`: when the replay gives the product a meaning, the three pad words are
drawn, the operands were sent as the values of the two forms under the first two, and the third
is their product. -/
theorem operands (I : PInv gate slots N v st l) {g j : ℕ} (o : Option (Fp × Fp))
    (h : ∀ x y, o = some (x, y) → st.count g = j → 0 < j → st.facOk g j = true →
      st.n + 2 < l.length ∧ ∀ π, Agree π l → x = (st.prod g).eval π + π st.n ∧
        y = (st.fac g j).eval π + π (st.n + 1) ∧ π (st.n + 2) = π st.n * π (st.n + 1)) :
    PInv gate slots N v (opStep st g j o) l := by
  have bad : PInv gate slots N v
      { st.toFactors with count := fun g' => if g' = g then 0 else st.count g' } l :=
    { I.toFactors with
      prod := fun g' hc π hπ => by
        change 0 < (if g' = g then 0 else st.count g') at hc
        change (st.prod g').eval π = ∏ i ∈ range (if g' = g then 0 else st.count g'),
          tableAt st.point ((gate st.eq).table slots v g' i)
        by_cases hg : g' = g
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hg)] at hc
          exact absurd hc (lt_irrefl 0)
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hg)] at hc ⊢
          exact I.prod g' hc π hπ }
  match o with
  | none => exact bad
  | some (x, y) =>
    by_cases hgd : st.count g = j ∧ 0 < j ∧ st.facOk g j = true
    · unfold opStep
      dsimp only
      rw [ite_eq_left_of_eq_true _ _ (eq_true hgd)]
      obtain ⟨hc0, hj, hf⟩ := hgd
      obtain ⟨hlen, hall⟩ := h x y rfl hc0 hj hf
      exact { I.toFactors with
        prod := fun g' hc π hπ => by
          change 0 < (if g' = g then j + 1 else st.count g') at hc
          change (if g' = g then Affine.product x y st.n else st.prod g').eval π =
            ∏ i ∈ range (if g' = g then j + 1 else st.count g'),
              tableAt st.point ((gate st.eq).table slots v g' i)
          by_cases hg : g' = g
          · obtain ⟨hx, hy, hprod⟩ := hall π hπ
            rw [ite_eq_left_of_eq_true _ _ (eq_true hg), ite_eq_left_of_eq_true _ _ (eq_true hg),
              hg, hx, hy, Affine.eval_product π hprod, I.prod g (by rw [hc0]; exact hj) π hπ,
              I.fac g j hf π hπ, hc0, prod_range_succ]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hg)] at hc
            rw [ite_eq_right_of_eq_false _ _ (eq_false hg),
              ite_eq_right_of_eq_false _ _ (eq_false hg)]
            exact I.prod g' hc π hπ
        starts := fun s hs => by
          change s ∈ st.starts ++ [st.n] at hs
          rcases List.mem_append.1 hs with hs | hs
          · exact I.starts s hs
          · obtain rfl := List.mem_singleton.1 hs
            exact ⟨hlen, fun π hπ => (hall π hπ).2.2⟩
        checks := fun c hc π hπ => by
          obtain ⟨hx, hy, -⟩ := hall π hπ
          change c ∈ st.checks ++ [_, _] at hc
          rcases List.mem_append.1 hc with hc | hc
          · exact I.checks c hc π hπ
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl
            · rw [Affine.eval_addScaled, Affine.eval_unmask, hx]
              ring
            · rw [Affine.eval_addScaled, Affine.eval_unmask, hy]
              ring
        batch := fun h => by simp [GState.toFactors] at h }
    · unfold opStep
      dsimp only
      rw [ite_eq_right_of_eq_false _ _ (eq_false hgd)]
      exact bad

/-- **Row 5 below four products.** The three checks of the sacrifice are zero. Conditional on
`h`: when the record has a sacrifice, the third and the sixth pad words from `n` are products,
and the differences are those of the sacrifice. -/
theorem sacrifice (I : PInv gate slots N v st l) (n : ℕ) (s : Option (Fp × Fp × Fp))
    (h : ∀ τ d e, s = some (τ, d, e) → ∀ π, Agree π l →
      π (n + 2) = π n * π (n + 1) ∧ π (n + 5) = π (n + 3) * π (n + 4) ∧
        d = π n - τ * π (n + 3) ∧ e = π (n + 1) - π (n + 4)) :
    PInv gate slots N v (sacStep st n s) l := by
  match s with
  | none => exact I
  | some (τ, d, e) =>
    exact { I with
      checks := fun c hc π hπ => by
        obtain ⟨hab, hab', hd, he⟩ := h τ d e rfl π hπ
        change c ∈ st.checks ++ [_, _, _] at hc
        rcases List.mem_append.1 hc with hc | hc
        · exact I.checks c hc π hπ
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl
          · simp only [Affine.eval_addScaled, Affine.eval_const, Affine.eval_word]
            rw [hd]
            ring
          · simp only [Affine.eval_addScaled, Affine.eval_const, Affine.eval_word]
            rw [he]
            ring
          · simp only [Affine.eval_addScaled, Affine.eval_const, Affine.eval_word]
            rw [hab, hab', hd, he]
            ring }

/-- **Row 6.** The check of the terminal products is zero, and the claim after the projection is
the slot values under the final weights. No hypothesis beyond the invariant: the step reads the
log only. -/
theorem projection (I : PInv gate slots N v st l) (η : Fp) :
    PInv gate slots N v (projStep st η) l := by
  have base : PInv gate slots N v { st.toFactors with eta := η } l :=
    { I.toFactors with
      proj := fun a h => by simp [GState.toFactors] at h
      out := fun a h => by simp [GState.toFactors] at h }
  unfold projStep
  by_cases hgd : st.linOk = true ∧ st.point.length = p.gateRounds ∧ ready p st = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hgd)]
    obtain ⟨hl, hlen, hr⟩ := hgd
    have hready : ∀ g ∈ range p.groups.length, 0 < p.groups.getD g 0 ∧
        st.count g = p.groups.getD g 0 ∧
          ∀ j ∈ range (p.groups.getD g 0), st.facOk g j = true := by
      intro g hg
      simp only [ready, List.all_eq_true, List.mem_range, Bool.and_eq_true,
        decide_eq_true_eq] at hr
      obtain ⟨⟨h1, h2⟩, h3⟩ := hr g (mem_range.1 hg)
      exact ⟨h1, h2, fun j hj => h3 j (mem_range.1 hj)⟩
    exact { base with
      checks := fun c hc π hπ => by
        change c ∈ st.checks ++ [_] at hc
        rcases List.mem_append.1 hc with hc | hc
        · exact I.checks c hc π hπ
        · obtain rfl := List.mem_singleton.1 hc
          have hcl := I.claim hl hlen.le π hπ
          rw [hlen, Nat.sub_self] at hcl
          have key : ∑ g ∈ range p.groups.length, (st.prod g).eval π =
              ∑ g ∈ range p.groups.length, ∏ j ∈ range (p.groups.getD g 0),
                tableAt st.point ((gate st.eq).table slots v g j) :=
            sum_congr rfl fun g hg => by
              rw [I.prod g (by rw [(hready g hg).2.1]; exact (hready g hg).1) π hπ,
                (hready g hg).2.1]
          rw [Affine.eval_addScaled, Affine.eval_sumScaled, hcl, List.map_map, sum_map_range']
          simp only [gateSum, pow_zero, range_one, sum_singleton, bindAll_zero, Function.comp,
            one_mul, key]
          ring
      proj := fun a ha π hπ => by
        obtain rfl := Option.some.inj ha
        rw [Affine.eval_addScaled, Affine.eval_sumScaled, List.map_map, sum_map_range',
          I.lin hl π hπ]
        simp only [Function.comp, Affine.eval_sumScaled, List.map_map, sum_map_range', one_mul,
          GState.words, add_mul, sum_add_distrib, Gate.linear, sum_mul]
        congr 1
        conv_rhs => rw [sum_comm]
        refine sum_congr rfl fun g hg => ?_
        conv_rhs => rw [sum_comm]
        refine sum_congr rfl fun j hj => ?_
        rw [I.fac g j ((hready g hg).2.2 j hj) π hπ, Gate.tableAt_table, mul_sum]
        exact sum_congr rfl fun s _ => by
          simp only [GState.toFactors]
          ring }
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hgd)]
    exact base

/-- **Row 7.** The claim of the product sumcheck is the sum of the products of the two tables:
the third pad word of each product is the product of the first two. -/
theorem mixing (I : PInv gate slots N v st l) (mix : List Fp) :
    PInv gate slots N v (mixStep st mix) l :=
  { I with
    batch := fun hb => by
      have hsz : st.starts.length ≤ 2 ^ p.batchRounds := of_decide_eq_true hb
      refine ⟨hsz, fun _ π hπ => ?_⟩
      change (st.mixForm mix).eval π = cubeSum (p.batchRounds - 0)
        (GState.tableA (mixStep st mix) π) (GState.tableB (mixStep st mix) π)
      rw [Nat.sub_zero, GState.mixForm, Affine.eval_sumScaled, List.map_map, sum_map_range',
        cubeSum, ← sum_range_lt hsz]
      refine sum_congr rfl fun k _ => ?_
      by_cases hk : k < st.starts.length
      · have hmem : st.starts.getD k 0 ∈ st.starts := by
          rw [List.getD_eq_getElem _ _ hk]
          exact List.getElem_mem hk
        simp only [GState.tableA, GState.tableB, mixStep, Function.comp, Affine.eval_word, hk,
          ↓reduceIte]
        rw [(I.starts _ hmem).2 π hπ]
        ring
      · simp only [GState.tableA, GState.tableB, mixStep, hk, ↓reduceIte, mul_zero]
    out := fun a h => by simp [mixStep] at h }

/-- **A round of row 8.** Conditional on `hm`: the two messages are `dotRound` of the bound
tables under their pad words. -/
theorem bround (I : PInv gate slots N v st l) {m₀ m₁ : Fp} (x : Fp)
    (hm : ∀ π, Agree π l → ![m₀ - π st.n, m₁ - π (st.n + 1)] =
      dotRound (p.batchRounds - st.bpoint.length - 1) (bindAll st.bpoint (st.tableA π))
        (bindAll st.bpoint (st.tableB π))) :
    PInv gate slots N v (broundStep st m₀ m₁ x) l :=
  { I with
    batch := fun hb => by
      refine ⟨(I.batch hb).1, fun hlen π hπ => ?_⟩
      have hlen' : st.bpoint.length < p.batchRounds := by
        have : (st.bpoint ++ [x]).length ≤ p.batchRounds := hlen
        rw [List.length_append, List.length_singleton] at this
        omega
      obtain ⟨k, hk⟩ : ∃ k, p.batchRounds - st.bpoint.length = k + 1 :=
        ⟨p.batchRounds - st.bpoint.length - 1, by omega⟩
      have h1 : p.batchRounds - st.bpoint.length - 1 = k := by omega
      have h2 : p.batchRounds - (st.bpoint.length + 1) = k := by omega
      have hc := (I.batch hb).2 hlen'.le π hπ
      have hm' := hm π hπ
      rw [hk] at hc
      rw [h1] at hm'
      change (Affine.roundForm x st.bclaim (Affine.unmask m₀ st.n)
        (Affine.unmask m₁ (st.n + 1))).eval π =
          cubeSum (p.batchRounds - (st.bpoint ++ [x]).length)
            (bindAll (st.bpoint ++ [x]) (st.tableA π)) (bindAll (st.bpoint ++ [x]) (st.tableB π))
      rw [Affine.eval_roundForm, Affine.eval_unmask, Affine.eval_unmask, hm', hc,
        evalRound_cubeSum, List.length_append, List.length_singleton, h2, bindAll_concat,
        bindAll_concat]
    out := fun a h => by simp [broundStep] at h }

/-- **Row 9.** The six checks are zero. Conditional on `h`: the operands were sent as the values
of the two forms under the first two pad words, the third and the sixth pad words are products,
and the differences are those of the sacrifice. -/
theorem terminal (I : PInv gate slots N v st l) {x y τ d e : Fp}
    (h : ∀ π, Agree π l → x = st.leftForm.eval π + π st.n ∧
      y = st.rightForm.eval π + π (st.n + 1) ∧ π (st.n + 2) = π st.n * π (st.n + 1) ∧
      π (st.n + 5) = π (st.n + 3) * π (st.n + 4) ∧ d = π st.n - τ * π (st.n + 3) ∧
      e = π (st.n + 1) - π (st.n + 4)) :
    PInv gate slots N v (termStep st x y τ d e) l := by
  have base : PInv gate slots N v { st with tOk := false, out := none } l :=
    { I with out := fun a h => by simp at h }
  unfold termStep
  by_cases hgd : st.bOk = true ∧ st.bpoint.length = p.batchRounds
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hgd)]
    obtain ⟨hb, hlen⟩ := hgd
    exact { I with
      checks := fun c hc π hπ => by
        obtain ⟨hX, hY, hab, hab', hd, he⟩ := h π hπ
        obtain ⟨hsz, hcl⟩ := I.batch hb
        have hcl := hcl hlen.le π hπ
        rw [hlen, Nat.sub_self, cubeSum, pow_zero, range_one, sum_singleton, bindAll_zero,
          bindAll_zero] at hcl
        have hL := st.eval_leftForm hsz hlen π
        have hR := st.eval_rightForm hsz hlen π
        change c ∈ st.checks ++ [_, _, _, _, _, _] at hc
        rcases List.mem_append.1 hc with hc | hc
        · exact I.checks c hc π hπ
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
          · rw [Affine.eval_addScaled, Affine.eval_unmask, hX]
            ring
          · rw [Affine.eval_addScaled, Affine.eval_unmask, hY]
            ring
          · simp only [Affine.eval_addScaled, Affine.eval_const, Affine.eval_word]
            rw [hd]
            ring
          · simp only [Affine.eval_addScaled, Affine.eval_const, Affine.eval_word]
            rw [he]
            ring
          · simp only [Affine.eval_addScaled, Affine.eval_const, Affine.eval_word]
            rw [hab, hab', hd, he]
            ring
          · rw [Affine.eval_addScaled, hX, hY, Affine.eval_product π hab, hcl, hL, hR]
            ring
      out := fun a h => by simp at h }
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hgd)]
    exact base

/-- **Row 10.** The final claim is the claim after the projection, as every check is zero.
Conditional on `hn`: the count of the state is the number of pad words drawn. -/
theorem final (I : PInv gate slots N v st l) (hn : st.n = l.length) (η : Fp) :
    PInv gate slots N v (finalStep N st η) l :=
  { I with
    out := fun a h => by
      obtain ⟨a₀, ha₀, h⟩ := Option.bind_eq_some_iff.1 h
      split at h
      · next hg =>
        obtain rfl := Option.some.inj h
        refine ⟨fun x hx => (hg.2.2 x hx).trans_le hg.2.1, fun x hx => hn ▸ hg.2.2 x hx,
          fun π hπ => ?_⟩
        rw [GState.value, Affine.eval_addScaled, I.proj a₀ ha₀ π hπ, Affine.eval_sumScaled,
          List.sum_eq_zero, mul_zero, add_zero]
        · rfl
        · intro z hz
          simp only [List.map_map, List.mem_map, List.mem_range, Function.comp] at hz
          obtain ⟨k, hk, rfl⟩ := hz
          rw [List.getD_eq_getElem _ _ hk, I.checks _ (List.getElem_mem hk) π hπ, mul_zero]
      · cases h }

end PInv

end Replay

section Model

variable {Fp Fq2 : Type} [Field Fp] [DecidableEq Fp] [Field Fq2] [DecidableEq Fq2] {p : Profile}

/-! ## The operands of a product, in either branch -/

/-- The kind of the step `productOperands`, as a function of the branch. -/
abbrev opKind (b : Bool) : Kind FieldCode CoinCode :=
  if b then Kind.mask FieldCode.pallas 2 CoinCode.none
  else Kind.triple FieldCode.pallas (CoinCode.pallas 1)

/-- The two masked operands of a record, in either branch (`masked_product`,
`masked_pallas.rs:253-272`, READ at `8fd5d966`). -/
def opMsg (b : Bool) : (opKind b).Record (sorts Fp Fq2) → Option (Fp × Fp) :=
  match b with
  | true => fun rec => some (rec.1 0, rec.1 1)
  | false => fun rec => some (rec.1.1, rec.1.2)

/-- The challenge and the two differences of the sacrifice of a record below four products
(`sacrifice`, `masked_pallas.rs:274-299`, READ at `8fd5d966`). A record of the batched branch
has none. -/
def opSac (b : Bool) : (opKind b).Record (sorts Fp Fq2) → Option (Fp × Fp × Fp) :=
  match b with
  | true => fun _ => none
  | false => fun rec => some (rec.2.1, rec.2.2.1.1, rec.2.2.1.2)

/-- The pad words of the operands. In the batched branch they are the two pads and their
product (`Layout::prepare`, `masked_pallas.rs:81-95`, READ at `aebabca8`). Below four products they
are the checked triple and then the sacrificed one, each with its product as third word
(`product_stride`, `masked_pallas.rs:50-56`, and `prepare`, `masked_pallas.rs:85-98`, both READ at
`8fd5d966`). -/
def opPads (b : Bool) : (opKind b).Pad (sorts Fp Fq2) → List Fp :=
  match b with
  | true => fun u => [u 0, u 1, u 0 * u 1]
  | false => fun u => [u.1.1, u.1.2, u.1.1 * u.1.2, u.2.1, u.2.2, u.2.1 * u.2.2]

/-- The number of pad words of the operands: `TRIPLE_WORDS` in the batched branch and
`SACRIFICE_WORDS` below four products (`product_stride`, `masked_pallas.rs:50-56`, READ at
`8fd5d966`). -/
def opCount (b : Bool) : ℕ :=
  match b with
  | true => 3
  | false => 6

/-- The clear operands `x` and `y` as the clear values of the step. -/
def opClear (b : Bool) (x y : Fp) : (opKind b).Clear (sorts Fp Fq2) :=
  match b with
  | true => ![x, y]
  | false => (x, y)

/-- The operands of a product have `opCount b` pad words in either branch: 3 when batched, 6 with a
sacrifice. Gives the products case of `length_padWordsOf`. -/
theorem length_opPads (b : Bool) (u : (opKind b).Pad (sorts Fp Fq2)) :
    (opPads b u).length = opCount b := by
  cases b <;> rfl

/-! ## The pad words in the order drawn -/

/-- The pad words of one draw. A product draws two words, and the third is their product.
A sacrifice draws two more, with their product. -/
def padWordsOf : PadEv (sorts Fp Fq2) (kind p) → List Fp
  | ⟨.pallasLinear, u⟩ => [u 0]
  | ⟨.pallasRound _, u⟩ => List.ofFn u
  | ⟨.terminalFactor _ _, u⟩ => [u 0]
  | ⟨.productOperands _ _, u⟩ => opPads p.batched u
  | ⟨.batchRound _, u⟩ => [u 0, u 1]
  | ⟨.batchTerminal, u⟩ => [u.1.1, u.1.2, u.1.1 * u.1.2, u.2.1, u.2.2, u.2.1 * u.2.2]
  | _ => []

/-- The pad words of the Pallas reduction, in the order of the draws. -/
def padList (pads : List (PadEv (sorts Fp Fq2) (kind p))) : List Fp :=
  pads.flatMap padWordsOf

/-- The pad words as a vector, zero beyond the words drawn. -/
def padVec (pads : List (PadEv (sorts Fp Fq2) (kind p))) : ℕ → Fp :=
  fun i => (padList pads).getD i 0

/-- The number of pad words of a step. -/
def padCount (p : Profile) : Label → ℕ
  | .pallasLinear => 1
  | .pallasRound _ => p.degree
  | .terminalFactor _ _ => 1
  | .productOperands _ _ => opCount p.batched
  | .batchRound _ => 2
  | .batchTerminal => 6
  | _ => 0

/-- A draw has `padCount p` pad words for its label. So the count `n` of the replay advances by
exactly the words of each draw, which `PallasBridge.lean` and `PallasLayout.lean` use to address the
words. -/
theorem length_padWordsOf (e : PadEv (sorts Fp Fq2) (kind p)) :
    (padWordsOf e).length = padCount p e.1 := by
  obtain ⟨l, u⟩ := e
  cases l <;> first
    | rfl
    | exact length_opPads _ _
    | exact List.length_ofFn

/-- Appending a draw appends its pad words: `padList` is a flat map. Used along the log in
`PallasBridge.lean` and `PallasLayout.lean`. -/
theorem padList_concat (pads : List (PadEv (sorts Fp Fq2) (kind p)))
    (e : PadEv (sorts Fp Fq2) (kind p)) : padList (pads ++ [e]) = padList pads ++ padWordsOf e := by
  simp [padList]

/-! ## The fold over the log -/

/-- One record of the log, for a state that row 11 has not stopped. -/
def gstep (N : ℕ) (gate : (Fin p.eqLog → Fp) → Gate Fp) (st : GState p Fp) :
    Event p Fp Fq2 → GState p Fp
  | ⟨.headerWork, rec⟩ => { (GState.init : GState p Fp) with eq := rec }
  | ⟨.pallasLinear, rec⟩ => linStep gate st (rec.1 0)
  | ⟨.pallasRound _, rec⟩ => gateStep st rec.1 (rec.2 0)
  | ⟨.terminalFactor g j, rec⟩ => facStep st g j (rec.1 0)
  | ⟨.productOperands g j, rec⟩ =>
    sacStep (opStep st g j (opMsg p.batched rec)) st.n (opSac p.batched rec)
  | ⟨.projection, rec⟩ => projStep st (rec 0)
  | ⟨.batchMix, rec⟩ => mixStep st (List.ofFn rec)
  | ⟨.batchRound _, rec⟩ => broundStep st (rec.1 0) (rec.1 1) (rec.2 0)
  | ⟨.batchTerminal, rec⟩ => termStep st rec.1.1 rec.1.2 rec.2.1 rec.2.2.1.1 rec.2.2.1.2
  | ⟨.pallasFinal, rec⟩ => finalStep N st (rec 0)
  | ⟨.columns, _⟩ => { st with frozen := true }
  | _ => st

/-- One record of the log: the step of its row, and the count of its pad words. -/
def gnext (N : ℕ) (gate : (Fin p.eqLog → Fp) → Gate Fp) (st : GState p Fp)
    (ev : Event p Fp Fq2) : GState p Fp :=
  { (if st.frozen = true then st else gstep N gate st ev) with n := st.n + padCount p ev.1 }

/-- What rows 1 to 10 left in the log `evs`. -/
def gfold (N : ℕ) (gate : (Fin p.eqLog → Fp) → Gate Fp) (evs : List (Event p Fp Fq2)) :
    GState p Fp :=
  evs.foldl (gnext N gate) GState.init

/-- The replay of a log with one more record is one `gnext` step after the replay of the log, as for
any left fold. `PallasBridge.lean` runs the invariant along the log with it. -/
theorem gfold_concat (N : ℕ) (gate : (Fin p.eqLog → Fp) → Gate Fp)
    (evs : List (Event p Fp Fq2)) (ev : Event p Fp Fq2) :
    gfold N gate (evs ++ [ev]) = gnext N gate (gfold N gate evs) ev := by
  simp [gfold]

end Model

end PQZcash.Hinoki.ZK.Recovery
