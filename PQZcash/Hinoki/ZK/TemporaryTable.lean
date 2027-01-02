module

public import PQZcash.Hinoki.ZK.GateTable

@[expose] public section

/-!
# A table model of the temporary products

A binary circuit can use bits that are never committed. A temporary bit is
`linear + left * right`, where the three parts are affine forms in the committed bits and in the
temporary bits of lower levels (`transient`, `circuit/binary_circuit/mod.rs:1969-2010`). The
gates read the vector of the committed bits followed by the temporary bits. After the sumcheck of
the ordinary gates the prover's claim is therefore linear in that extended vector, and one more
product sumcheck for each level, the deepest first, moves it onto the committed bits
(`project_layers` and `reduce_layer`, `proof/reductions/binary_sumcheck.rs:149-337`). The source
is `zakura-core/common` at `a71b2fe4`.

`GateTable.lean` has the algebra of the ordinary gates. This file has the algebra of the levels.

## One level

`TempLevel` holds the three forms of each temporary bit of one level. For a table `bits` with `B`
entries below the level:

* `value` is a temporary bit, and `extend` the table with the temporary bits after the first `B`
  entries;
* `weights B f` are the weights of the temporary bits in a form `f` on the extended table;
* `leftTable` and `rightTable w` are the prover's two tables: the left factor of each product,
  and the right factor times the weight of its temporary bit (`LayerSource`,
  `binary_sumcheck.rs:1093-1106`, and `ProductSource` with `low := derived`, `:238-244`);
* `project B r ρ f` is the form on the table below that replaces `f`: the temporary bits are
  replaced by their linear parts, and the factors enter with the equality weights of the point
  `r` of the rounds and the scalars `ρ` and `ρ²` (`binary_sumcheck.rs:253-273`, `:333-334`).

`TempLevel.layer` is the identity of one level. The value of `f` on the extended table, plus the
first message of the level (the inner product of the two tables), plus `ρ` times the left
terminal, plus `ρ²` times the right terminal, is the value of `project B r ρ f` on the table
below. It needs characteristic two and that the products fit the rounds. It has no hypothesis on
the bits: a temporary bit is a defined value, so a level adds no equation that a witness must
satisfy.

The rounds of a level are the rounds of a product of two tables. `runOpening_honestRounds` runs
them: the claim after the honest rounds is the product of the two terminals, which is what the
sacrificed product of the level checks.

## The verifier's forms through a level

The verifier does not read a mask word. It carries the claim as a `Checks.Affine` form in the
committed mask words. `layerChild` and `layerJoin` are its updates in a level (`reduce_layer`,
`binary_sumcheck.rs:298-337`), and `readRounds` the masked round messages. `level_masked` is the
invariant of `Checks.lean` for a level: for honest messages whose pads are the committed words,
the four checks of the sacrificed product of the level have the value zero on the committed
words, and the value of the claim grows by the three clear terms of `TempLevel.layer`.
`TempLevel.layer_masked` joins the two: if the verifier's form had the clear value on the
extended table before the level, it has the clear value of the projected form after it.

## All levels

`projectAll`, `extendAll` and `terminals` take the levels from the shallowest to the deepest, each
with the point and the scalar of its sumcheck. The prover sends the deepest first, so this order
is the reverse of the transcript, and of `rounds` in `TemporaryProducts.lean`. Entry `j` of the
list, from zero, is the level of dependency depth `j + 1` in the Rust. `projection_all` is the
identity of all levels, and `Circuit.projection_temporary` joins it to `Circuit.projection` of the
ordinary gates. With no level these are the statements without temporary products
(`projectAll_nil`, `extendAll_nil`, `terminals_nil`).

## What is not here

* A prover, a schedule or a replay. No theorem here is about a run, and `level_masked` is not
  composed along the levels or with the steps before and after them.
* That the Rust computes these tables and forms. With an aligned projection it has one level
  and computes the weights of a group of products by rows and lanes
  (`binary_sumcheck.rs:170-217`, `grouped_claim`, `:339-371`). The model takes full tables.
* The order of the cell bindings. The Rust samples their weights after the levels
  (`binary_sumcheck.rs:203-206`, `:278-280`). In `Circuit.projection_temporary` the weights of a
  level are read from a form that already holds the bindings, which is the same thing when no
  binding has a coefficient on a temporary bit. That is not assumed and not proved here.
* That the messages hide anything. `Schedule` proves that for a list of masked steps, and
  `TemporaryProducts.lean` has the list with the steps of the levels.
-/

namespace PQZcash.Hinoki.ZK.Checks

open Finset

/-! ## The rounds of a product of two tables -/

section Rounds

variable {K : Type} [CommRing K]

/-- The honest rounds of the sumcheck of a product of two tables at the challenges `r`: for each
challenge the two coefficients `roundCoeffs` of the tables folded so far. The tables have
`2 ^ r.length` entries that matter. -/
def honestRounds : List K → (ℕ → K) → (ℕ → K) → List ((K × K) × K)
  | [], _, _ => []
  | x :: xs, A, B =>
      ((roundCoeffs xs.length A B 0, roundCoeffs xs.length A B 1), x) ::
        honestRounds xs (foldLow x A) (foldLow x B)

/-- The sum of one product is the product of the two entries at index zero. -/
theorem cubeSum_zero (A B : ℕ → K) : cubeSum 0 A B = A 0 * B 0 := by
  simp [cubeSum]

/-- **The honest rounds end at the product of the terminals.** In characteristic two, the claim
`cubeSum r.length A B` after the honest rounds at the challenges `r` is the product of entry zero
of the two folded tables. The proof is `binaryUpdate_cubeSum` at each round. -/
theorem runOpening_honestRounds [CharP K 2] : ∀ (r : List K) (A B : ℕ → K),
    runOpening (cubeSum r.length A B) (honestRounds r A B) = foldAll r A 0 * foldAll r B 0
  | [], A, B => by simp [runOpening, honestRounds, foldAll, cubeSum_zero]
  | x :: xs, A, B => by
    have h := runOpening_honestRounds xs (foldLow x A) (foldLow x B)
    simp only [runOpening, honestRounds, List.foldl_cons, List.length_cons, foldAll] at h ⊢
    rw [binaryUpdate_cubeSum]
    exact h

end Rounds

/-! ## One level -/

section Level

variable {K : Type} [CommRing K]

/-- The temporary products of one level. Temporary bit `i` is `linear i + left i * right i`. The
three are forms on the table below the level: the committed bits and the temporary bits of lower
levels. Only the first `count` are read. -/
structure TempLevel (K : Type) where
  /-- The number of temporary bits of the level. -/
  count : ℕ
  /-- The linear part of each temporary bit. -/
  linear : ℕ → Form K
  /-- The left factor of each product. -/
  left : ℕ → Form K
  /-- The right factor of each product. -/
  right : ℕ → Form K

namespace TempLevel

variable (lv : TempLevel K)

/-- The value of temporary bit `i` on the table `bits` with `B` entries. -/
def value (B : ℕ) (bits : ℕ → K) (i : ℕ) : K :=
  (lv.linear i).eval B bits + (lv.left i).eval B bits * (lv.right i).eval B bits

/-- The extended table: the first `B` entries of `bits`, and then the temporary bits. -/
def extend (B : ℕ) (bits : ℕ → K) : ℕ → K :=
  fun a => if a < B then bits a else lv.value B bits (a - B)

/-- The weights of the temporary bits in a form on the extended table. -/
def weights (B : ℕ) (f : Form K) : ℕ → K :=
  fun i => f.coef (B + i)

/-- The prover's left table of the level: the left factor of each product, and zero beyond the
products. -/
def leftTable (B : ℕ) (bits : ℕ → K) : ℕ → K :=
  fun i => if i < lv.count then (lv.left i).eval B bits else 0

/-- The prover's right table of the level for the weights `w`: the right factor of each product
times the weight of its temporary bit, and zero beyond the products. -/
def rightTable (w : ℕ → K) (B : ℕ) (bits : ℕ → K) : ℕ → K :=
  fun i => if i < lv.count then w i * (lv.right i).eval B bits else 0

/-- The form on the table below the level that replaces `f` after the level, for the point `r` of
the rounds and the scalar `ρ`. The temporary bits are replaced by their linear parts with their
weights in `f`. The left factors enter with `ρ` and the equality weights of `r`, and the right
factors with `ρ²`, the equality weights and the weights of their temporary bits. Evaluated on
`B` entries it does not read the coefficients of `f` from `B` on. -/
def project (B : ℕ) (r : List K) (ρ : K) (f : Form K) : Form K :=
  ((f.add (combine lv.count (weights B f) lv.linear)).add
    ((combine lv.count (eqAt r) lv.left).smul ρ)).add
      ((combine lv.count (fun i => eqAt r i * weights B f i) lv.right).smul (ρ * ρ))

variable {lv}

/-- On the first `B` entries the extended table is the table below. -/
theorem extend_of_lt {B a : ℕ} (h : a < B) (bits : ℕ → K) : lv.extend B bits a = bits a := by
  simp only [extend, h, ↓reduceIte]

/-- Entry `B + i` of the extended table is temporary bit `i`. -/
theorem extend_add (B i : ℕ) (bits : ℕ → K) : lv.extend B bits (B + i) = lv.value B bits i := by
  simp only [extend, Nat.not_lt.mpr (Nat.le_add_right B i), ↓reduceIte, Nat.add_sub_cancel_left]

/-- **Substituting the temporary bits.** The value of a form on the extended table is its value
on the table below, plus the linear parts of the temporary bits with their weights, plus the
products with their weights. -/
theorem eval_extend (f : Form K) (B : ℕ) (bits : ℕ → K) :
    f.eval (B + lv.count) (lv.extend B bits) =
      (f.add (combine lv.count (weights B f) lv.linear)).eval B bits +
        ∑ i ∈ range lv.count,
          weights B f i * ((lv.left i).eval B bits * (lv.right i).eval B bits) := by
  rw [Form.eval_add, eval_combine, Form.eval, Form.eval, sum_range_add, add_assoc, add_assoc,
    ← sum_add_distrib]
  congr 1
  refine congrArg₂ (· + ·) (sum_congr rfl fun a ha => ?_) (sum_congr rfl fun i _ => ?_)
  · rw [extend_of_lt (mem_range.mp ha)]
  · rw [extend_add, value, weights]
    ring

/-- A sum over `2 ^ m` entries of a table that vanishes beyond the products. -/
theorem sum_count {m : ℕ} (hfit : lv.count ≤ 2 ^ m) (g : ℕ → K) :
    ∑ i ∈ range (2 ^ m), (if i < lv.count then g i else 0) = ∑ i ∈ range lv.count, g i := by
  rw [← sum_range_eq_of_vanish (N := lv.count) (N' := 2 ^ m)
    (f := fun i => if i < lv.count then g i else 0)
    (fun i hi => by simp only [Nat.not_lt.mpr hi, ↓reduceIte])
    (fun i hi => by simp only [Nat.not_lt.mpr (hfit.trans hi), ↓reduceIte])]
  exact sum_congr rfl fun i hi => by simp only [mem_range.mp hi, ↓reduceIte]

/-- The first message of the level is the weighted sum of the products: the inner product of the
two tables is the sum over the temporary bits of the weight times the two factors. -/
theorem cubeSum_tables {m : ℕ} (hfit : lv.count ≤ 2 ^ m) (w : ℕ → K) (B : ℕ) (bits : ℕ → K) :
    cubeSum m (lv.leftTable B bits) (lv.rightTable w B bits) =
      ∑ i ∈ range lv.count, w i * ((lv.left i).eval B bits * (lv.right i).eval B bits) := by
  rw [← sum_count hfit, cubeSum]
  refine sum_congr rfl fun i _ => ?_
  simp only [leftTable, rightTable]
  split_ifs
  · ring
  · rw [zero_mul]

/-- **One level moves the claim onto the table below.** In characteristic two, let the products
fit the rounds. The value of `f` on the extended table, plus the first message of the level, plus
`ρ` times the left terminal, plus `ρ²` times the right terminal, is the value of
`lv.project B r ρ f` on the table below. The terminals are entry zero of the two tables folded by
`r`. There is no hypothesis on `bits`. -/
theorem layer [CharP K 2] {r : List K} (hfit : lv.count ≤ 2 ^ r.length) (B : ℕ) (bits : ℕ → K)
    (ρ : K) (f : Form K) :
    f.eval (B + lv.count) (lv.extend B bits) +
        (cubeSum r.length (lv.leftTable B bits) (lv.rightTable (weights B f) B bits) +
          ρ * foldAll r (lv.leftTable B bits) 0 +
          ρ * ρ * foldAll r (lv.rightTable (weights B f) B bits) 0) =
      (lv.project B r ρ f).eval B bits := by
  have hL : foldAll r (lv.leftTable B bits) 0 =
      ∑ i ∈ range lv.count, eqAt r i * (lv.left i).eval B bits := by
    rw [foldAll_zero, ← sum_count hfit]
    refine sum_congr rfl fun i _ => ?_
    simp only [leftTable, mul_ite, mul_zero]
  have hR : foldAll r (lv.rightTable (weights B f) B bits) 0 =
      ∑ i ∈ range lv.count, eqAt r i * weights B f i * (lv.right i).eval B bits := by
    rw [foldAll_zero, ← sum_count hfit]
    refine sum_congr rfl fun i _ => ?_
    simp only [rightTable, mul_ite, mul_zero, mul_assoc]
  rw [eval_extend, cubeSum_tables hfit, hL, hR, project]
  simp only [Form.eval_add, Form.eval_smul, eval_combine]
  linear_combination
    (∑ i ∈ range lv.count,
      weights B f i * ((lv.left i).eval B bits * (lv.right i).eval B bits)) *
        CharTwo.two_eq_zero (R := K)

end TempLevel

end Level

/-! ## The verifier's forms through a level -/

section Masked

variable {K : Type} [Field K]

/-- The verifier's claim of a level after its rounds: `gateRoundAffine` for each round, from the
masked initial claim of the level. A round is its two masked coefficients and its challenge
(`reduce_layer`, `binary_sumcheck.rs:312-320`). -/
def layerChild (claim : Affine K) (rounds : List ((Affine K × Affine K) × K)) : Affine K :=
  rounds.foldl (fun c r => gateRoundAffine r.2 c r.1.1 r.1.2) claim

/-- The verifier's linear form after a level: the form before it, plus the initial claim of the
level, plus `ρ` times the left terminal and `ρ²` times the right terminal
(`binary_sumcheck.rs:308`, `:333-334`). -/
def layerJoin (ρ : K) (linear claim left right : Affine K) : Affine K :=
  ((linear.addScaled claim 1).addScaled left ρ).addScaled right (ρ * ρ)

/-- The masked rounds of a level as the verifier reads them: each clear coefficient plus its pad,
where the pads are the consecutive words of `mask` from word `i`, two for each round
(`round_field`, `transcript_masks.rs:153-161`). -/
def readRounds (mask : ℕ → K) : ℕ → List ((K × K) × K) → List ((Affine K × Affine K) × K)
  | _, [] => []
  | i, r :: rs =>
      ((.read (r.1.1 + mask i) i, .read (r.1.2 + mask (i + 1)) (i + 1)), r.2) ::
        readRounds mask (i + 2) rs

variable (mask : ℕ → K)

/-- The value of the claim after the rounds is `runOpening` of the values of the round forms. -/
theorem eval_layerChild (claim : Affine K) (rounds : List ((Affine K × Affine K) × K)) :
    (layerChild claim rounds).eval mask =
      runOpening (claim.eval mask)
        (rounds.map fun r => ((r.1.1.eval mask, r.1.2.eval mask), r.2)) := by
  induction rounds generalizing claim with
  | nil => rfl
  | cons r rs ih =>
    have h := ih (gateRoundAffine r.2 claim r.1.1 r.1.2)
    simp only [layerChild, runOpening, List.foldl_cons, List.map_cons] at h ⊢
    rw [h, eval_gateRoundAffine]

/-- The value of the form after a level. -/
theorem eval_layerJoin (ρ : K) (linear claim left right : Affine K) :
    (layerJoin ρ linear claim left right).eval mask =
      linear.eval mask + claim.eval mask + ρ * left.eval mask + ρ * ρ * right.eval mask := by
  simp only [layerJoin, Affine.eval_addScaled, one_mul]

variable [CharP K 2]

/-- In characteristic two the masked rounds have the clear values: a coefficient plus its pad,
read at the word of the pad, has the coefficient as its value. -/
theorem eval_readRounds : ∀ (i : ℕ) (rs : List ((K × K) × K)),
    ((readRounds mask i rs).map fun r => ((r.1.1.eval mask, r.1.2.eval mask), r.2)) = rs
  | _, [] => rfl
  | i, ((a, b), x) :: rs => by
    simp only [readRounds, List.map_cons, Affine.eval_read, eval_readRounds (i + 2) rs, add_assoc,
      CharTwo.add_self_eq_zero, add_zero]

/-- **The verifier's invariant through one level.** Let the masked messages of a level be honest
for the tables `A` and `B`: the initial claim plus word `i`, the honest rounds at the challenges
`r` plus the words from `i + 1`, and the two terminals plus the factors of the triples `w`,
whose six words start at `start` with both products derived. Then on the committed words `mask`
each of the four checks of the sacrificed product has the value zero, for every challenge `τ`,
and the form after the level has the value of the form before it plus the clear claim, `ρ` times
the clear left terminal and `ρ²` times the clear right terminal.

The words of the level need not be distinct here. That matters for hiding, not for this
identity. -/
theorem level_masked (i start : ℕ) (r : List K) (A B : ℕ → K) (linear : Affine K) (ρ τ : K)
    (w : Triple.Factors K) (ha : mask start = w.1.1) (hb : mask (start + 1) = w.1.2)
    (hc : mask (start + 2) = w.1.1 * w.1.2) (ha' : mask (start + 3) = w.2.1)
    (hb' : mask (start + 4) = w.2.2) (hc' : mask (start + 5) = w.2.1 * w.2.2) :
    (∀ c ∈ productChecks start (.read (foldAll r A 0 + w.1.1) start)
        (.read (foldAll r B 0 + w.1.2) (start + 1))
        (layerChild (.read (cubeSum r.length A B + mask i) i)
          (readRounds mask (i + 1) (honestRounds r A B))) τ
        (Triple.respond τ w).1 (Triple.respond τ w).2, c.eval mask = 0) ∧
      (layerJoin ρ linear (.read (cubeSum r.length A B + mask i) i)
          (.read (foldAll r A 0 + w.1.1) start)
          (.read (foldAll r B 0 + w.1.2) (start + 1))).eval mask =
        linear.eval mask +
          (cubeSum r.length A B + ρ * foldAll r A 0 + ρ * ρ * foldAll r B 0) := by
  have hreq : (layerChild (.read (cubeSum r.length A B + mask i) i)
      (readRounds mask (i + 1) (honestRounds r A B))).eval mask =
        foldAll r A 0 * foldAll r B 0 := by
    rw [eval_layerChild, eval_readRounds, Affine.eval_read, add_assoc,
      CharTwo.add_self_eq_zero, add_zero, runOpening_honestRounds]
  refine ⟨eval_productChecks mask start _ _ _ τ w ha hb hc ha' hb' hc' hreq, ?_⟩
  simp only [eval_layerJoin, Affine.eval_read, ha, hb]
  linear_combination
    (mask i + ρ * w.1.1 + ρ * ρ * w.1.2) * CharTwo.two_eq_zero (R := K)

/-- **One level keeps the verifier's form at the clear claim.** Under the hypotheses of
`level_masked` for the two tables of the level `lv`, and when the products fit the rounds: if
the verifier's form `linear` has, on the committed words, the value of `f` on the extended
table, then the form after the level has the value of `lv.project B r ρ f` on the table below.
It is `level_masked` with `TempLevel.layer`. -/
theorem TempLevel.layer_masked {lv : TempLevel K} {r : List K}
    (hfit : lv.count ≤ 2 ^ r.length) (B : ℕ) (bits : ℕ → K) (ρ τ : K) (f : Form K)
    (i start : ℕ) (linear : Affine K) (w : Triple.Factors K) (ha : mask start = w.1.1)
    (hb : mask (start + 1) = w.1.2) (hc : mask (start + 2) = w.1.1 * w.1.2)
    (ha' : mask (start + 3) = w.2.1) (hb' : mask (start + 4) = w.2.2)
    (hc' : mask (start + 5) = w.2.1 * w.2.2)
    (hlin : linear.eval mask = f.eval (B + lv.count) (lv.extend B bits)) :
    (layerJoin ρ linear
        (.read (cubeSum r.length (lv.leftTable B bits)
          (lv.rightTable (TempLevel.weights B f) B bits) + mask i) i)
        (.read (foldAll r (lv.leftTable B bits) 0 + w.1.1) start)
        (.read (foldAll r (lv.rightTable (TempLevel.weights B f) B bits) 0 + w.1.2)
          (start + 1))).eval mask =
      (lv.project B r ρ f).eval B bits := by
  rw [(level_masked mask i start r _ _ linear ρ τ w ha hb hc ha' hb' hc').2, hlin,
    TempLevel.layer hfit]

end Masked

/-! ## All levels -/

section Levels

variable {K : Type} [CommRing K]

/-- A level with the point of its rounds and the scalar that joins its terminals. -/
abbrev LevelRun (K : Type) := TempLevel K × List K × K

/-- The size and the table of the vector with the temporary bits of all levels, the shallowest
first, above a table `bits` with `B` entries. -/
def extendAll : ℕ → (ℕ → K) → List (LevelRun K) → ℕ × (ℕ → K)
  | B, bits, [] => (B, bits)
  | B, bits, e :: rest => extendAll (B + e.1.count) (e.1.extend B bits) rest

/-- The form on the table with `B` entries that replaces `f` after all levels. The levels are
listed from the shallowest. The deepest is projected first, as the prover sends it first. -/
def projectAll : ℕ → List (LevelRun K) → Form K → Form K
  | _, [], f => f
  | B, e :: rest, f => e.1.project B e.2.1 e.2.2 (projectAll (B + e.1.count) rest f)

/-- What the levels add to the clear claim: for each level its first message, `ρ` times its left
terminal and `ρ²` times its right terminal. The weights of a level are those of its temporary
bits in the form that the deeper levels leave. -/
def terminals : ℕ → (ℕ → K) → List (LevelRun K) → Form K → K
  | _, _, [], _ => 0
  | B, bits, e :: rest, f =>
      terminals (B + e.1.count) (e.1.extend B bits) rest f +
        (cubeSum e.2.1.length (e.1.leftTable B bits)
            (e.1.rightTable (TempLevel.weights B (projectAll (B + e.1.count) rest f)) B bits) +
          e.2.2 * foldAll e.2.1 (e.1.leftTable B bits) 0 +
          e.2.2 * e.2.2 * foldAll e.2.1
            (e.1.rightTable (TempLevel.weights B (projectAll (B + e.1.count) rest f)) B bits) 0)

/-- With no level the vector is the table of the committed bits. -/
theorem extendAll_nil (B : ℕ) (bits : ℕ → K) : extendAll B bits [] = (B, bits) :=
  rfl

/-- With no level the form is unchanged. -/
theorem projectAll_nil (B : ℕ) (f : Form K) : projectAll B [] f = f :=
  rfl

/-- With no level nothing is added to the claim. -/
theorem terminals_nil (B : ℕ) (bits : ℕ → K) (f : Form K) : terminals B bits [] f = 0 :=
  rfl

/-- **All levels move the claim onto the committed bits.** In characteristic two, let the
products of each level fit its rounds. The value of `f` on the vector with all temporary bits,
plus what the levels add, is the value of `projectAll B levels f` on the `B` committed bits. It
is `TempLevel.layer` for each level, from the deepest. There is no hypothesis on `bits`. -/
theorem projection_all [CharP K 2] : ∀ (levels : List (LevelRun K)),
    (∀ e ∈ levels, e.1.count ≤ 2 ^ e.2.1.length) → ∀ (B : ℕ) (bits : ℕ → K) (f : Form K),
      f.eval (extendAll B bits levels).1 (extendAll B bits levels).2 +
          terminals B bits levels f =
        (projectAll B levels f).eval B bits
  | [], _, B, bits, f => by simp only [extendAll, terminals, projectAll, add_zero]
  | e :: rest, hfit, B, bits, f => by
    have ih := projection_all rest (fun e' he' => hfit e' (List.mem_cons_of_mem _ he'))
      (B + e.1.count) (e.1.extend B bits) f
    have hl := TempLevel.layer (hfit e List.mem_cons_self) B bits e.2.2
      (projectAll (B + e.1.count) rest f)
    simp only [extendAll, terminals, projectAll]
    rw [← hl, ← ih]
    ring

/-- With no level, `projection_all` is the identity `f.eval B bits + 0 = f.eval B bits`. -/
example [CharP K 2] (B : ℕ) (bits : ℕ → K) (f : Form K) :
    f.eval B bits + 0 = f.eval B bits :=
  projection_all [] (fun _ h => absurd h List.not_mem_nil) B bits f

/-- **The projection of the binary gates with temporary products.** Let the gates and the
bindings of the circuit `c` hold on the vector of the committed bits and all temporary bits, let
the point `r` have one coordinate for each round of the ordinary gates, and let the products of
each level fit its rounds. Then the initial claim of the ordinary gates, plus `η` times their
left terminal, plus `η²` times their right terminal, plus what the levels add, is the value of
one form on the committed bits alone: `c.form w r η bw` projected through the levels.

It is `Circuit.projection` on the extended vector followed by `projection_all`. With no level it
is `Circuit.projection` plus zero. It is an identity of clear values. It is not a statement about
a run, and it takes the binding weights `bw` before the levels (see the module docstring). -/
theorem Circuit.projection_temporary [CharP K 2] {c : Circuit K} {r : List K}
    (hw : c.WellFormed r.length) (levels : List (LevelRun K))
    (hfit : ∀ e ∈ levels, e.1.count ≤ 2 ^ e.2.1.length) {B : ℕ} {bits : ℕ → K}
    (h : c.Holds (extendAll B bits levels).1 (extendAll B bits levels).2) (w : ℕ → K) (η : K)
    (bw : ℕ → K) :
    cubeSum r.length (c.leftTable (extendAll B bits levels).1 (extendAll B bits levels).2)
          (c.rightTable w (extendAll B bits levels).1 (extendAll B bits levels).2) +
        η * foldAll r
          (c.leftTable (extendAll B bits levels).1 (extendAll B bits levels).2) 0 +
        η * η * foldAll r
          (c.rightTable w (extendAll B bits levels).1 (extendAll B bits levels).2) 0 +
        terminals B bits levels (c.form w r η bw) =
      (projectAll B levels (c.form w r η bw)).eval B bits := by
  rw [Circuit.projection hw h w η bw]
  exact projection_all levels hfit B bits (c.form w r η bw)

end Levels

end PQZcash.Hinoki.ZK.Checks
