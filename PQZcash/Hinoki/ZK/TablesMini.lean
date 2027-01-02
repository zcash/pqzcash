module

public import PQZcash.Hinoki.ZK.ClaimTables
public import PQZcash.Hinoki.ZK.TraceBasis

@[expose] public section

/-!
# A miniature instance of the table model

`ClaimTables.lean` proves `StepFacts` for the table model of the clear prover, conditional on
`TableFacts`. This file gives an instance of the table model with `TableFacts`, at a profile with
two layers of the product trees, a gate point, one round of the binary gates and one opening round.

## The instance

* The profile has `columnsLog = 0`, `rowsLog = 1`, `gateLog = 1`, `productLog = 1`, `logBits = 1`
  and 128 lanes. Its schedule has 32 steps: layer 0 with two rounds, layer 1 with three, and the
  leaf table has 16 entries.
* One witness word `w` with `packingLog = 1`: the committed bits are `b₀` and `b₁`, the first two
  coordinates of `w`.
* The leaves 0 and 1 are `1 + k * b₀` for a constant `k`, and the other 14 leaves are the constant
  one. So the four lane products are `1 + k * b₀` twice and then one twice. The statement `x` is
  the value `1 + k * b₀`, and the public root is the multilinear table `[x, x, 1, 1]`.
* The circuit has two gates, `b₀ = b₀ * b₁` and `b₁ = b₁ * b₁`, and one cell binding `b₁ = 1`
  with weight one. The relation `Sat` says `1 + k * b₀ = x` and `b₁ = 1`.
* The replay data are `Source.compiled`: `leafConst`, `gateConst` and `weightAt` are those of the
  tables.

## What is proved

* `tableFacts`: the instance has `TableFacts`, for a trace-dual basis. The two fields about the
  relation are `rootTable` and `gatesHold`, and each is proved from `Sat` in one step.
* `sat_exists`: the relation is satisfiable.

## What is not proved

* That a reachable state exists at a step after the first. `sat_exists` gives the states before
  the first step. A later state needs coins on which no sacrifice has challenge zero.
* Anything about Hinoki's own tables: the leaves and the circuit of this instance are made up.
* The basis is the one of `Checks.exists_dualBasis`, so it exists by choice and is not the basis
  of the Rust.
-/

namespace PQZcash.Hinoki.ZK.Recovery.TablesMini

open PQZcash.Oracle PQZcash.Fields Schedule Checks

/-- The profile: two layers of the product trees, a gate point, one round of the binary gates and
one opening round. Rows 1 to 16 have one round of the 64-bit sumcheck and no gate group. -/
abbrev profile : Profile where
  eqLog := 0
  degree := 0
  gateRounds := 0
  groups := []
  batchRounds := 0
  columns := 0
  columnBits := 0
  logBits := 1
  folds := 0
  foldBits := 0
  quotientBits := 0
  columnsLog := 0
  rowsLog := 1
  gateLog := 1
  productLog := 1
  lanes := 128
  slackBits := 0

/-! ## The tables -/

/-- The form that is the bit at address `a`. -/
def bitForm (a : ℕ) : Form F128 :=
  ⟨0, fun a' => if a' = a then 1 else 0⟩

/-- The form `1 + b₁`, which vanishes when `b₁ = 1`. -/
def bindForm : Form F128 :=
  ⟨1, (bitForm 1).coef⟩

/-- The value of `bitForm a` is the bit at `a`. -/
theorem eval_bitForm {a B : ℕ} (h : a < B) (bits : ℕ → F128) :
    (bitForm a).eval B bits = bits a := by
  simp [bitForm, Form.eval, h]

/-- The leaves: `1 + k * b₀` twice, and then the constant one. -/
def leaves (k : F128) (i : ℕ) : Factor F128 :=
  if i < 2 then .bit 0 k else .const 1

/-- The values of the leaves. -/
theorem leafTable_leaves (k : F128) (bits : ℕ → F128) (i : ℕ) :
    leafTable (leaves k) bits i = if i < 2 then 1 + k * bits 0 else 1 := by
  unfold leafTable leaves
  split <;> rfl

/-- A lane product: the four leaves whose two lowest index bits are `i`. -/
theorem lane (lv : ℕ → F128) (i : ℕ) :
    level profile.treeLog lv 2 i = lv i * lv (i + 8) * (lv (i + 4) * lv (i + 4 + 8)) := by
  have h3 : ∀ j, level 4 lv 3 j = lv j * lv (j + 8) := fun j => by
    rw [level_succ (n := 3) (by norm_num), level_self]
    rfl
  change level 4 lv 2 i = _
  rw [level_succ (n := 2) (by norm_num)]
  change level 4 lv 3 i * level 4 lv 3 (i + 4) = _
  rw [h3, h3]

/-- The lane products of the instance: `1 + k * b₀` for the first two lanes, and one for the
others. -/
theorem lane_leaves (k : F128) (bits : ℕ → F128) (i : ℕ) :
    level profile.treeLog (leafTable (leaves k) bits) 2 i =
      if i < 2 then 1 + k * bits 0 else 1 := by
  rw [lane]
  simp only [leafTable_leaves, show ¬ i + 8 < 2 by omega, show ¬ i + 4 < 2 by omega,
    show ¬ i + 4 + 8 < 2 by omega, ↓reduceIte, mul_one]

/-- The circuit: gate `0` is `b₀ = b₀ * b₁`, gate `1` is `b₁ = b₁ * b₁`, and the one cell binding
is `1 + b₁ = 0`. -/
def circuit : Circuit F128 where
  gates := 2
  products := 2
  gateOf := id
  linear := bitForm
  left := bitForm
  right := fun _ => bitForm 1
  bindings := 1
  binding := fun _ => bindForm

/-- The circuit holds for bits with `b₁ = 1`. -/
theorem circuit_holds {bits : ℕ → F128} (h1 : bits 1 = 1) : circuit.Holds 2 bits where
  gate g hg := by
    have e0 := eval_bitForm (show 0 < 2 by norm_num) bits
    have e1 := eval_bitForm (show 1 < 2 by norm_num) bits
    have hg' : g < 2 := hg
    interval_cases g <;>
      simp [circuit, Circuit.productAt, e0, e1, h1]
  binding j _ := by
    change bindForm.eval 2 bits = 0
    simp [bindForm, bitForm, Form.eval, h1, CharTwo.add_self_eq_zero]

/-- The weight of a gate at the gate point: the equality weight
(`GateWeights::factored`, `binary_sumcheck.rs:147-162`). -/
def gateWeight (gate : List F128) (g : ℕ) : F128 :=
  eqAt gate g

section Mini

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {HC Hd Pins Why : Type}

variable (k : F128) (basis dual : Fin 128 → F128) (rho : F128)

omit [Fintype Fp] [Fintype Fq2] in
/-- The public data of the tables. The weight of the cell binding is one. -/
def source : Source profile Fp Fq2 F128 Hd Pins where
  leaves := fun _ _ => leaves k
  circuit := fun _ => circuit
  gateWeight := fun _ => gateWeight
  bindWeight := fun _ _ _ => 1

omit [Fintype Fp] [Fintype Fq2] in
/-- The public root: the multilinear table `[x, x, 1, 1]` for the statement `x`. -/
def rootOf (ctx : Ctx F128 Hd Pins) (_ : List (Event profile Fp Fq2)) (pt : List F128) : F128 :=
  mle pt fun i => if i < 2 then ctx.stmt else 1

omit [Fintype Fp] [Fintype Fq2] in
/-- The replay data: one witness word of two committed bits, coordinates by the dual basis, and
the constants and the opened weight of the tables. -/
@[reducible] def compiled : Compiled profile Fp Fq2 F128 Hd Pins :=
  (source k).compiled 1 1 (fun x i => Trace.tr 128 (dual i * x)) basis dual rho rootOf

local notation "𝒮" => (source k : Source profile Fp Fq2 F128 Hd Pins)

local notation "𝒫" => (compiled k basis dual rho : Compiled profile Fp Fq2 F128 Hd Pins)

omit [Fintype Fp] [Fintype Fq2] in
/-- The committed words: the witness is the one packed word, and the mask words are the drawn
pads by position. -/
def committed : Committed profile 1 Fp Fq2 F128 F128 where
  words _ w _ _ := w
  masks _ _ pads j := (maskWordsOf pads).getD j 0

omit [Fintype Fp] [Fintype Fq2] in
/-- The committed vector from the witness, the draws before the last and the last draw. -/
def data (w : F128) (pre : List (PadEv (sorts Fp Fq2) (kind profile))) :
    Option (PadEv (sorts Fp Fq2) (kind profile)) → Data profile 1
  | some ⟨.trace, u⟩ =>
      Trace.committed (fun _ => w) (fun j => (maskWordsOf pre).getD j 0) ⟨u.1, u.2, u.2 ^ 2⟩
  | _ => 0

omit [Fintype Fp] [Fintype Fq2] in
/-- The base model: every clear value of rows 1 to 17 is zero, and the committed vector has the
layout of `data`. -/
def base : ProverModel (sorts Fp Fq2) (kind profile) F128 F128 Hd Pins (Data profile 1) where
  clear l _ _ := some ((kind profile l).zero (sorts Fp Fq2))
  data _ w pads := data w pads.dropLast pads.getLast?

local notation "𝒞" => (committed : Committed profile 1 Fp Fq2 F128 F128)

local notation "ℬ" =>
  (base : ProverModel (sorts Fp Fq2) (kind profile) F128 F128 Hd Pins (Data profile 1))

/-- The relation: the statement is `1 + k * b₀`, and `b₁ = 1`. -/
def Sat (x w : F128) : Prop :=
  1 + k * Trace.tr 128 (dual 0 * w) = x ∧ Trace.tr 128 (dual 1 * w) = 1

omit [Fintype Fp] [Fintype Fq2] in
/-- The committed bit `b₀`. -/
theorem bit_zero (w : F128) : bitTable 𝒫 (fun _ => w) 0 = Trace.tr 128 (dual 0 * w) := by
  simp [bitTable, bitCell]

omit [Fintype Fp] [Fintype Fq2] in
/-- The committed bit `b₁`. -/
theorem bit_one (w : F128) : bitTable 𝒫 (fun _ => w) 1 = Trace.tr 128 (dual 1 * w) := by
  simp [bitTable, bitCell]

omit [Fintype Fp] [Fintype Fq2] in
/-- The base model has the layout of `DataLayout`. -/
theorem dataLayout : DataLayout 𝒫 𝒞 ℬ := by
  intro x w pads u
  simp only [base, List.getLast?_concat, List.dropLast_concat]
  rfl

/-! ## The relation gives the two hypotheses on the tables -/

/-- **The public root of the instance is the table of the lane products** (`RootTable`), by
`lane_leaves` and the first part of `Sat`. -/
theorem rootTable (header : F128 → HC → Hd) (ν : Laws (sorts Fp Fq2) HC) :
    RootTable 𝒫 𝒞 𝒮 (tableModel 𝒫 𝒞 𝒮 ℬ) (replay (Why := Why) 𝒫 header) ν (Sat k dual) := by
  intro r q t h v hv u pt
  obtain ⟨hx, -⟩ := reach_satisfies h
  refine mle_congr _ fun i _ => ?_
  change _ = level profile.treeLog (leafTable (leaves k) (bitTable 𝒫 fun _ => t.wit)) 2 i
  rw [lane_leaves, bit_zero, hx]

/-- **The committed bits of the instance satisfy its circuit** (`GatesHold`), by the second part
of `Sat`. -/
theorem gatesHold (header : F128 → HC → Hd) (ν : Laws (sorts Fp Fq2) HC) :
    GatesHold 𝒫 𝒞 𝒮 (tableModel 𝒫 𝒞 𝒮 ℬ) (replay (Why := Why) 𝒫 header) ν (Sat k dual) := by
  intro r q t h
  obtain ⟨-, h1⟩ := reach_satisfies h
  exact circuit_holds ((bit_one k basis dual rho t.wit).trans h1)

/-- **The instance has `TableFacts`**, for a trace-dual basis `D`, every constant `k`, every
header map and every law of the coins. The two fields about the relation are `rootTable` and
`gatesHold`. `agrees` and `weight_at` hold by the definition of `Source.compiled`, and the other
fields are immediate. -/
theorem tableFacts (D : DualBasis 128 (Compiled.coord 𝒫) basis dual rho)
    (header : F128 → HC → Hd) (ν : Laws (sorts Fp Fq2) HC) :
    TableFacts 𝒫 𝒞 𝒮 ℬ (replay (Why := Why) 𝒫 header) ν (Sat k dual) where
  basis := D
  data := dataLayout k basis dual rho
  masks := fun _ _ _ _ => rfl
  words := fun _ _ _ _ _ _ => rfl
  tree_words := fun _ _ _ _ _ _ => rfl
  packing := Nat.le_refl _
  agrees := Source.agrees_compiled _ _ _ _ _ _ _ _
  weight_at := weightAtFolds_compiled _ _ _ _ _ _ _ _ _ _
  leaves_below := fun _ _ i => by
    change (leaves k i).Below 2
    unfold leaves
    split
    · exact Nat.zero_lt_two
    · trivial
  circuit_shape := fun _ => ⟨fun _ hi => hi, Nat.le_refl 2⟩
  root := rootHolds_of_rootTable (rootTable k basis dual rho header ν)
  gates := gatesHold k basis dual rho header ν
  defined := fun _ _ => rfl
  columns_fit _ hv := by
    obtain rfl := Option.some.inj hv
    exact fun _ => Nat.two_pow_pos _
  folds_fit _ hv := by
    obtain rfl := Option.some.inj hv
    exact fun _ => Nat.two_pow_pos _
  pallas_quotient_fits _ hv := by
    obtain rfl := Option.some.inj hv
    exact fun _ => Nat.two_pow_pos _
  fingerprint_quotients_fit _ hv := by
    obtain rfl := Option.some.inj hv
    exact fun _ => Nat.two_pow_pos _
  coordinate_quotients_fit _ hv := by
    obtain rfl := Option.some.inj hv
    exact fun _ => Nat.two_pow_pos _

/-! ## What the instance exercises -/

omit [Fintype Fp] [Fintype Fq2] in
/-- The relation is satisfiable when `dual 1` is not zero and `rho` has trace one: the word
`(dual 1)⁻¹ * rho` has `b₁ = 1`. So the run has states before its first step. -/
theorem sat_exists (h1 : dual 1 ≠ 0) (hrho : Trace.tr 128 rho = 1) : ∃ x w, Sat k dual x w :=
  ⟨_, (dual 1)⁻¹ * rho, rfl, by rw [mul_inv_cancel_left₀ h1, hrho]⟩

end Mini

end PQZcash.Hinoki.ZK.Recovery.TablesMini
