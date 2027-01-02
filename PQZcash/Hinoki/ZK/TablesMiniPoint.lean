module

public import PQZcash.Hinoki.ZK.TablesMini

@[expose] public section

/-!
# The miniature instance of the table model, with the layers checked at one point

`TablesMini.lean` gives an instance of the table model with `TableFacts`, at a profile with two
layers of the product trees. This file gives the same instance at that profile with the flag
`Profile.pointwise`: two layers are enough for the layers to be checked at one point
(`pointTrees`), so its step list has the masked children with no sacrifice, the point, the two
evaluations and the batch weights. The leaves, the circuit, the weights and the relation are
those of `TablesMini.lean`.

## What is proved

* `pointTrees`: the layers of the profile are checked at the point.
* `tableFacts`: the instance has `TableFacts`, for a trace-dual basis. So the hypothesis
  `TableFacts` of the theorems for a profile with the flag holds for one prover model.
* `TablesMini.sat_exists` is about the same relation: it is satisfiable.

## What is not proved

* That a reachable state exists at a step after the first: a later state needs coins on which
  the sacrifice of the binary gates has a challenge that is not zero and the point is no node.
* Anything about Hinoki's own tables, as in `TablesMini.lean`.
-/

namespace PQZcash.Hinoki.ZK.Recovery.TablesMiniPoint

open PQZcash.Oracle PQZcash.Fields Schedule Checks
open TablesMini (leaves circuit gateWeight Sat lane_leaves circuit_holds)

/-- The profile of `TablesMini.lean` with the flag. -/
abbrev profile : Profile := { TablesMini.profile with pointwise := true }

/-- The two layers of the profile are checked at the point. -/
theorem pointTrees : profile.pointTrees = true := by decide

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
/-- The replay data, as in `TablesMini.compiled`. -/
@[reducible] def compiled : Compiled profile Fp Fq2 F128 Hd Pins :=
  (source k).compiled 1 1 (fun x i => Trace.tr 128 (dual i * x)) basis dual rho rootOf

local notation "𝒮" => (source k : Source profile Fp Fq2 F128 Hd Pins)

local notation "𝒫" => (compiled k basis dual rho : Compiled profile Fp Fq2 F128 Hd Pins)

omit [Fintype Fp] [Fintype Fq2] in
/-- The committed words: the witness is the one packed word, and the mask words are the drawn
pads by position, with the values of the products of the layers at the nodes. -/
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

/-- **The public root of the instance is the table of the lane products** (`RootTable`), by
`TablesMini.lane_leaves` and the first part of `Sat`. -/
theorem rootTable (header : F128 → HC → Hd) (ν : Laws (sorts Fp Fq2) HC) :
    RootTable 𝒫 𝒞 𝒮 (tableModel 𝒫 𝒞 𝒮 ℬ) (replay (Why := Why) 𝒫 header) ν (Sat k dual) := by
  intro r q t h v hv u pt
  obtain ⟨hx, -⟩ := reach_satisfies h
  refine mle_congr _ fun i _ => ?_
  change _ = level TablesMini.profile.treeLog
    (leafTable (leaves k) (bitTable 𝒫 fun _ => t.wit)) 2 i
  rw [lane_leaves, bit_zero, hx]

/-- **The committed bits of the instance satisfy its circuit** (`GatesHold`), by the second part
of `Sat`. -/
theorem gatesHold (header : F128 → HC → Hd) (ν : Laws (sorts Fp Fq2) HC) :
    GatesHold 𝒫 𝒞 𝒮 (tableModel 𝒫 𝒞 𝒮 ℬ) (replay (Why := Why) 𝒫 header) ν (Sat k dual) := by
  intro r q t h
  obtain ⟨-, h1⟩ := reach_satisfies h
  exact circuit_holds ((bit_one k basis dual rho t.wit).trans h1)

/-- **The instance with the flag has `TableFacts`**, for a trace-dual basis `D`, every constant
`k`, every header map and every law of the coins. The proof is that of
`TablesMini.tableFacts`: no field of `TableFacts` mentions the steps of the point. -/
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

end Mini

end PQZcash.Hinoki.ZK.Recovery.TablesMiniPoint
