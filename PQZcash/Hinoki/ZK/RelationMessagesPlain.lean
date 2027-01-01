module

public import PQZcash.Hinoki.ZK.RelationTablesPlain
public import PQZcash.Hinoki.ZK.PallasSpecWeights
public import PQZcash.Hinoki.ZK.PallasBridge

@[expose] public section

/-!
# The messages of the gate sumcheck in the specification and in the model, for a plain record

The model prover of the security theorems sends, in the Pallas gate sumcheck, the clear
values `Recovery.clearOf` of a gate (`RelationModel.gate R pub`): the linear part, the
coefficients of each round from the bound tables, and the factors at the end. The
specification recomputes the same messages from the sections of a key in `PallasRun.rounds`,
from the batch that `PallasRun.readGates` and `PallasRun.readExtra` read.

`clearOf_readGates_of_plain` shows that they are the same field elements, for the record of
a key with no bit product and no selection: on the same grid, weights and challenges, the
value of `clearOf` at the linear message, at a round and at a factor is the cast of
`Batch.lin`, of `PallasRun.coeffs` of the folded groups, and of the entry of row 0 of the
folded groups. `weights_of_point` shows that the hypothesis on the weights holds for the
weights that `pallasProjection` derives from the challenges of the equation point.
`constant_readGates_of_plain` relates the constant of the batch, which is in no message, to
the constant of the gate.

## Hypotheses of the headline theorem

* `R` is the record of `Spec.checkRelation` and `R.plain = true`. The checker finds the
  record of the pinned key switch authorization key plain; that is a run, not a theorem.
* The two readers of the specification return (`hG`, `hE`).
* The profile of the model has the groups and the rounds of the circuit (`hgroups`,
  `hrounds`). Its degree is a parameter of both sides.
* The state of the model has the equation point of the weights (`hw`) and the point of the
  challenges so far (`hpoint`).

## What is not claimed

* That `PallasRun.rounds` passes these values to `masked`. The groups after the challenges
  are `PallasSpec.foldAll`, a function written in `PallasSpecRounds.lean` as a copy of the
  loop variable of `rounds`; that `rounds` compares the frames with these values is by
  reading, and has no theorem.
* Nothing about the masks, the product operands, the batch rounds, the challenges as bytes,
  or the frames. Nothing about the Rust prover.
* Nothing for a record with bit products or selections (the join-split key).
* The slot values are the integers of the slots on the grid (`slotInts`); that they are the
  slot values of the model prover of a bound is not shown here.

## How

`batch_of_plain` states the batch in the terms of the record, from `readGates_batch` and
`readExtra_batch_plain`. `groups_of_plain` gives what the generic statements of
`PallasSpecRounds.lean` and `PallasSpecCoeffs.lean` need of the groups. The tables are
`table_readGates_of_plain`; the gate reads the weights below the number of equations only
(`table_gateOf_congr`, `linear_gateOf_congr`, `constant_gateOf_congr`), so the weights of the
specification, which are zero past the equations, can replace `eqWeight`.
-/

namespace PQZcash.Hinoki.ZK.RelationModel

open PQZcash.Fields CompElliptic.Fields.Pasta Checks Recovery Finset
open PQZcash.Hinoki.Spec (Relation)
open PQZcash.Hinoki.Spec.FieldRelation (Read Cursor modulus)
open PQZcash.Hinoki.ZK.ReadPair PQZcash.Hinoki.ZK.PallasSpec

/-! ## The gate depends on the weights of the equations only -/

section Gate

variable {K : Type} [CommRing K] {R : Relation}

/-- A row of the gate is a product of the relation. -/
theorem row_mem {g r : ℕ} {P : Relation.Product} (h : row R g r = some P) :
    P ∈ R.products.toList := by
  obtain ⟨run, hrun, -, hP⟩ := row_eq_some h
  exact (mem_runs hrun).1 P (List.mem_of_getElem? hP)

/-- The tables of the gate read the weights below the number of equations only. -/
theorem table_gateOf_congr (F : FieldFacts R) (pub v : ℕ → K) {w w' : ℕ → K}
    (h : ∀ i, i < R.equations.size → w i = w' i) (g j r : ℕ) :
    (gateOf R pub w).table R.slots.size v g j r =
      (gateOf R pub w').table R.slots.size v g j r := by
  rw [table_gateOf F pub v w g j r, table_gateOf F pub v w' g j r]
  cases hrow : row R g r with
  | none => rfl
  | some P =>
    simp only [Option.map_some, Option.getD_some]
    unfold factorScale
    rw [h P.eq (F.product_eq P (row_mem hrow))]

/-- The linear part of the gate reads the weights below the number of equations only. -/
theorem linear_gateOf_congr (F : FieldFacts R) (pub v : ℕ → K) {w w' : ℕ → K}
    (h : ∀ i, i < R.equations.size → w i = w' i) :
    (gateOf R pub w).linear R.slots.size v = (gateOf R pub w').linear R.slots.size v := by
  rw [linear_gateOf F, linear_gateOf F]
  exact sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

/-- The constant of the gate reads the weights below the number of equations only. -/
theorem constant_gateOf_congr (F : FieldFacts R) (pub : ℕ → K) {w w' : ℕ → K}
    (h : ∀ i, i < R.equations.size → w i = w' i) :
    (gateOf R pub w).constant = (gateOf R pub w').constant := by
  show (∑ i ∈ range R.equations.size, w i * coeff K R (R.equations.getD i default).constant) -
      (R.publics.toList.map fun c => w c.eq * pub c.cell).sum =
    (∑ i ∈ range R.equations.size, w' i * coeff K R (R.equations.getD i default).constant) -
      (R.publics.toList.map fun c => w' c.eq * pub c.cell).sum
  rw [sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)],
    List.map_congr_left fun c hc => by rw [h c.eq (F.public_eq c hc)]]

end Gate

/-! ## The groups of the batch -/

/-- The row of a product has an entry for each factor. -/
theorem rowOf_size (coeffs vals ws : Array ℕ) (P : Relation.Product) :
    (rowOf coeffs vals ws P).size = P.factors.size := by
  unfold rowOf
  rw [Array.size_modify, Array.size_map]

/-- The entries of the row of a product are below the modulus. -/
theorem rowOf_lt (coeffs vals ws : Array ℕ) (P : Relation.Product) (j : ℕ) :
    (rowOf coeffs vals ws P).getD j 0 < modulus := by
  unfold rowOf
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_modify, Array.getElem?_map]
  cases P.factors[j]? with
  | none =>
    simp only [Option.map_none, ite_self, Option.getD_none]
    exact modulus_pos
  | some t =>
    simp only [Option.map_some]
    by_cases h : P.factors.size - 1 = j
    · simp only [h, ↓reduceIte, Option.getD_some]
      exact mul_lt _ _
    · simp only [h, ↓reduceIte, Option.getD_some]
      exact Nat.mod_lt _ modulus_pos

/-- A row of the group of a run: the row of its product, and the empty row past the run. -/
theorem groupOf_row (coeffs vals ws : Array ℕ) (run : List Relation.Product) (i : ℕ) :
    (groupOf coeffs vals ws run).rows.getD i #[] =
      ((run[i]?).map (rowOf coeffs vals ws)).getD #[] := by
  unfold groupOf
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map]

/-- **The group of a run of products of one number of factors has rows of one length with
entries below the modulus.** -/
theorem groupOk_groupOf (coeffs vals ws : Array ℕ) {run : List Relation.Product}
    (h : ∀ P ∈ run, P.factors.size = runDegree run) : GroupOk (groupOf coeffs vals ws run) := by
  refine ⟨fun i hi => ?_, fun i j => ?_⟩
  · have hi' : i < run.length := by
      have hsz : (groupOf coeffs vals ws run).rows.size = run.length := by
        unfold groupOf
        rw [List.size_toArray, List.length_map]
      rwa [hsz] at hi
    rw [groupOf_row, List.getElem?_eq_getElem hi']
    simp only [Option.map_some, Option.getD_some]
    rw [rowOf_size, h _ (List.getElem_mem hi')]
    rfl
  · rw [groupOf_row]
    cases run[i]? with
    | none =>
      simp only [Option.map_none, Option.getD_none]
      rw [empty_entry]
      exact modulus_pos
    | some P =>
      simp only [Option.map_some, Option.getD_some]
      exact rowOf_lt coeffs vals ws P j

/-- **The groups of the batch of a plain record.** For a record with no bit product and no
selection that passes the test at dimensions `d`, groups that are the groups of the runs of
its products have rows of one length with entries below the modulus (`GroupOk`), the degrees
of `d`, degrees at least one, and at most `2 ^ d.rounds` rows. -/
theorem groups_of_plain {R : Relation} {p : Spec.Profile} {d : Spec.Dimensions}
    (hplain : R.plain = true) (hwf : R.WF p d) {groups : Array Spec.PallasRun.Group}
    {vals ws : Array ℕ} (h : groups.toList = R.runs.map (groupOf R.coeffs vals ws)) :
    (∀ G ∈ groups.toList, GroupOk G) ∧ groups.toList.map (·.degree) = d.groups ∧
      (∀ G ∈ groups.toList, 1 ≤ G.degree) ∧ ∀ G ∈ groups.toList, G.rows.size ≤ 2 ^ d.rounds := by
  obtain ⟨hf, -, hd⟩ := wf_iff.mp hwf
  have F := fieldFacts hf
  have hrows := groupRows_plain hplain
  have hgroups : d.groups = R.runs.map fun run => (run.head?.map (·.factors.size)).getD 0 := by
    rw [← hd]
    simp [Relation.dimensions, hrows]
  have hrounds : ∀ run ∈ R.runs, run.length ≤ 2 ^ d.rounds := by
    intro run hrun
    have hr : d.rounds = R.groupRows.foldl (fun r g => max r (Spec.ceilLg g.2)) 0 := by
      rw [← hd]
      rfl
    rw [hr, hrows]
    refine le_trans (le_two_pow_ceilLg _) (Nat.pow_le_pow_right (by norm_num) ?_)
    exact (le_foldl_max (fun g : ℕ × ℕ => Spec.ceilLg g.2) _ 0).2 (_, run.length)
      (List.mem_map.mpr ⟨run, hrun, rfl⟩)
  have key : ∀ G ∈ groups.toList, ∃ run ∈ R.runs, G = groupOf R.coeffs vals ws run := by
    intro G hG
    rw [h] at hG
    obtain ⟨run, hrun, rfl⟩ := List.mem_map.mp hG
    exact ⟨run, hrun, rfl⟩
  have hdeg : ∀ run ∈ R.runs, (∀ P ∈ run, P.factors.size = runDegree run) ∧
      2 ≤ runDegree run := by
    intro run hrun
    obtain ⟨hmem, P₀, hP₀, hhead, hall⟩ := mem_runs hrun
    have e : runDegree run = P₀.factors.size := by
      unfold runDegree
      rw [hhead]
      rfl
    exact ⟨fun P hP => (hall P hP).trans e.symm, e ▸ F.product_degree P₀ (hmem P₀ hP₀)⟩
  refine ⟨fun G hG => ?_, ?_, fun G hG => ?_, fun G hG => ?_⟩
  · obtain ⟨run, hrun, rfl⟩ := key G hG
    exact groupOk_groupOf _ _ _ (hdeg run hrun).1
  · rw [h, List.map_map, hgroups]
    exact List.map_congr_left fun run _ => rfl
  · obtain ⟨run, hrun, rfl⟩ := key G hG
    exact le_trans (by norm_num) (hdeg run hrun).2
  · obtain ⟨run, hrun, rfl⟩ := key G hG
    have hsz : (groupOf R.coeffs vals ws run).rows.size = run.length := by
      unfold groupOf
      rw [List.size_toArray, List.length_map]
    rw [hsz]
    exact hrounds run hrun

/-! ## The batch of a plain record -/

section Batch

variable {c : Spec.Circuit} {s : Spec.Sections} {e : Spec.Expansion} {R : Relation}
  {shape x grid values : ByteArray} {ws : Array ℕ} {mix : ℕ} {bat bat' : Spec.PallasRun.Batch}

/-- **The batch that the prover of the specification reads, for a plain record, in the terms
of the record.** The optional section leaves the batch of the field section as it is; its
slot values are the packed words of the slots; its groups are the groups of the runs; its
linear part is the reduced weighted sum of the linear forms (`weighted`); and its constant is
the reduced weighted sum of the constants less the weighted public cells (`constOf`), read in
the columns of the instance. -/
theorem batch_of_plain (hR : Spec.checkRelation c s e = .ok R) (hplain : R.plain = true)
    (hG : Spec.FieldRelation.exact "Pallas gate tables" s.fields
      (Spec.PallasRun.readGates shape x grid values ws) = .ok bat)
    (hE : Spec.FieldRelation.exact "Pallas lookup tables" s.optional
      (Spec.PallasRun.readExtra bat ws mix) = .ok bat') :
    bat' = bat ∧ bat.slots = R.slots.map (fun s => slotWord grid s.bit s.width % modulus) ∧
      bat.groups.toList = R.runs.map (groupOf R.coeffs bat.slots ws) ∧
      bat.lin = weighted ws
        (fun q => Relation.termsNat R.coeffs bat.slots q.linear % modulus) R.equations %
          modulus ∧
      ∃ cols, Spec.FieldRelation.readShape shape x R.columns R.rows = .ok cols ∧
        bat.constant = constOf ws (cellNat cols R.advice R.rows) R.publics
          (weighted ws (fun q => R.coeffs.getD q.constant 0) R.equations % modulus) := by
  obtain ⟨hparse, -⟩ := Spec.checkRelation_eq_ok.mp hR
  obtain ⟨f, hf, hopt, hrows, hadvice, hcolumns, hslots, hcoeffs, hequations, hproducts,
    hpublics⟩ := parse_fields hparse
  have hempty : R.bitProducts = #[] ∧ R.selections = #[] := by
    simpa only [Relation.plain, Bool.and_eq_true, Array.isEmpty_iff] using hplain
  rw [hempty.1, hempty.2] at hopt
  obtain ⟨cS, hS, -⟩ := exact_ok.mp hG
  obtain ⟨cM, hM, -⟩ := exact_ok.mp (exact_named named_readFields hf "Pallas gate tables")
  obtain ⟨⟨-, hsl, hgr⟩, hlin, cols, hcols, hconst⟩ := readGates_batch hS hM
  obtain ⟨cS', hS', -⟩ := exact_ok.mp hE
  obtain ⟨cM', hM', -⟩ :=
    exact_ok.mp (exact_named named_readOptional hopt "Pallas lookup tables")
  unfold Relation.runs
  rw [hrows, hadvice, hcolumns, hslots, hcoeffs, hequations, hproducts, hpublics]
  exact ⟨readExtra_batch_plain hS' hM', hsl, hgr, hlin, cols, hcols, hconst⟩

end Batch

/-! ## The constant, cast -/

section Cast

variable {K : Type} [CommRing K] (hp : ((modulus : ℕ) : K) = 0)
include hp

/-- The constant of the batch, cast to a ring in which the modulus is zero: the start less
the sum of the weighted cells. -/
theorem constOf_cast (ws : Array ℕ) (cell : ℕ → ℕ) (P : Array Relation.PublicCell) (c0 : ℕ) :
    ((constOf ws cell P c0 : ℕ) : K) = (c0 : K) -
      (P.toList.map fun c => ((ws.getD c.eq 0 : ℕ) : K) * ((cell c.cell : ℕ) : K)).sum := by
  unfold constOf
  rw [← Array.foldl_toList]
  generalize P.toList = l
  induction l generalizing c0 with
  | nil => rw [List.foldl_nil, List.map_nil, List.sum_nil, sub_zero]
  | cons a l ih =>
    rw [List.foldl_cons, ih, minus_cast hp _ (Nat.le_of_lt (mul_lt _ _)), mul_cast' hp,
      List.map_cons, List.sum_cons]
    ring

end Cast

/-! ## The messages -/

/-- The integers of the slots of the record on a grid, in the Pallas base field: the slot
values on which the gate is read. -/
def slotInts (R : Relation) (grid : ByteArray) (t : ℕ) : PallasBaseField :=
  ((((R.slots[t]?).map fun y => bitsVal (gridBits grid) y.bit y.width).getD 0 : ℕ) :
    PallasBaseField)

section Messages

variable {c : Spec.Circuit} {s : Spec.Sections} {e : Spec.Expansion} {R : Relation}
  {shape x grid values : ByteArray} {ws : Array ℕ} {mix : ℕ} {bat bat' : Spec.PallasRun.Batch}

/-- **The linear part that the prover of the specification reads is the linear part of the
gate, for a plain record.** In the Pallas base field, `Batch.lin` after `readGates` and
`readExtra` is `Gate.linear` of `gateOf R` at the casts of the weights, on the slot integers
of the grid. -/
theorem lin_readGates_of_plain (hR : Spec.checkRelation c s e = .ok R)
    (hplain : R.plain = true)
    (hG : Spec.FieldRelation.exact "Pallas gate tables" s.fields
      (Spec.PallasRun.readGates shape x grid values ws) = .ok bat)
    (hE : Spec.FieldRelation.exact "Pallas lookup tables" s.optional
      (Spec.PallasRun.readExtra bat ws mix) = .ok bat') (pub : ℕ → PallasBaseField) :
    ((bat'.lin : ℕ) : PallasBaseField) =
      (gateOf R pub (fun k => ((ws.getD k 0 : ℕ) : PallasBaseField))).linear R.slots.size
        (slotInts R grid) := by
  obtain ⟨hbat, hsl, -, hlin, -⟩ := batch_of_plain hR hplain hG hE
  obtain ⟨-, hwf⟩ := Spec.checkRelation_eq_ok.mp hR
  obtain ⟨hf, -, -⟩ := wf_iff.mp hwf
  rw [hbat, hlin, cast_mod cast_modulus, linear_gateOf (fieldFacts hf)]
  unfold weighted
  rw [Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.cast_mul, cast_mod cast_modulus, hsl]
  refine congrArg (_ * ·) ?_
  exact termsNat_cast R _ _ (fun t => by
    rw [slotWords_cast, slotValues_getD]
    rfl) _

/-- **The constant that the prover of the specification reads is the constant of the gate,
for a plain record.** The public cells of the gate are the entries of the columns that
`FieldRelation.readShape` returns for the instance (`cellNat`). -/
theorem constant_readGates_of_plain (hR : Spec.checkRelation c s e = .ok R)
    (hplain : R.plain = true)
    (hG : Spec.FieldRelation.exact "Pallas gate tables" s.fields
      (Spec.PallasRun.readGates shape x grid values ws) = .ok bat)
    (hE : Spec.FieldRelation.exact "Pallas lookup tables" s.optional
      (Spec.PallasRun.readExtra bat ws mix) = .ok bat') :
    ∃ cols, Spec.FieldRelation.readShape shape x R.columns R.rows = .ok cols ∧
      ((bat'.constant : ℕ) : PallasBaseField) =
        (gateOf R (fun a => ((cellNat cols R.advice R.rows a : ℕ) : PallasBaseField))
          (fun k => ((ws.getD k 0 : ℕ) : PallasBaseField))).constant := by
  obtain ⟨hbat, -, -, -, cols, hcols, hconst⟩ := batch_of_plain hR hplain hG hE
  refine ⟨cols, hcols, ?_⟩
  have h1 : ((weighted ws (fun q => R.coeffs.getD q.constant 0) R.equations : ℕ) :
      PallasBaseField) = ∑ i ∈ range R.equations.size,
        ((ws.getD i 0 : ℕ) : PallasBaseField) *
          coeff PallasBaseField R (R.equations.getD i default).constant := by
    unfold weighted coeff
    rw [Nat.cast_sum]
    exact sum_congr rfl fun i _ => Nat.cast_mul _ _
  rw [hbat, hconst, constOf_cast cast_modulus, cast_mod cast_modulus, h1]
  rfl

/-- **The weights that the specification derives from the equation point are the weights
of the model.** For a record that passes the test at dimensions `d`, a point of `d.eqLog`
challenges, the equation point `e` of their casts, and the table `PallasRun.equality` of the
point cut to `nEq` entries with `nEq` at least the number of equations (`pallasProjection`
cuts at the number in the header of the field section): the cast of weight `i` is
`eqWeight e i`, for every equation `i` of the record. This is the hypothesis `hw` of
`clearOf_readGates_of_plain`. -/
theorem weights_of_point {p : Spec.Profile} {d : Spec.Dimensions} (hwf : R.WF p d)
    (point : Array ℕ) {m : ℕ} (hm : point.size = m) (hd : m = d.eqLog)
    (eq : Fin m → PallasBaseField)
    (he : ∀ k : Fin m, eq k = ((point.getD k 0 : ℕ) : PallasBaseField)) (nEq : ℕ)
    (hn : R.equations.size ≤ nEq) (i : ℕ) (hi : i < R.equations.size) :
    ((((Spec.PallasRun.equality point).extract 0 nEq).getD i 0 : ℕ) : PallasBaseField) =
      eqWeight eq i := by
  obtain ⟨-, -, hdim⟩ := wf_iff.mp hwf
  have hlog : d.eqLog = Spec.ceilLg R.equations.size := by
    rw [← hdim]
    rfl
  refine weights_eqWeight cast_modulus point hm eq he nEq i (Nat.lt_of_lt_of_le hi hn) ?_
  rw [hd, hlog]
  exact Nat.lt_of_lt_of_le hi (le_two_pow_ceilLg _)

variable {Fq2 : Type} [Field Fq2] [DecidableEq Fq2] {p : Profile}

/-- **The three clear messages of the gate sumcheck that depend on the gate are, in the model,
the casts of what the arithmetic of the specification computes, for a plain record.**

Let `R` be the record that `Spec.checkRelation` returns for the sections at a circuit, with
no bit product and no selection, and `bat'` the batch that `PallasRun.readGates` and then
`PallasRun.readExtra` return on the sections at weights `ws`. Let `st` be a state of the
replay of the model whose equation point gives the weights (`hw`: the cast of weight `i` is
`eqWeight st.eq i`, for the equations of the record) and whose point is the cast of the
challenges `point` read so far (`hpoint`), at a profile with the groups and the rounds of the
circuit. Then the clear messages of the model prover (`Recovery.clearOf`) for the gate
`RelationModel.gate R pub`, on the slot integers of the grid, are the casts of values
computed with `PallasRun.coeffs` and with `PallasSpec.foldAll`, our copy of the loop of
`PallasRun.rounds`:

* the linear message is `bat'.lin`;
* at every round (`point.length < p.gateRounds`: fewer challenges so far than rounds), the
  coefficients of the round are the entries of `PallasRun.coeffs` of the groups folded at the
  challenges so far (`PallasSpec.foldAll`), at the degree of the profile;
* factor `j` of group `g` at the end is entry `j` of the first row of group `g` of the
  folded groups.

The weights `hw` hold for the weights of `pallasProjection` by `PallasSpec.weights_eqWeight`.
The public cells `pub` are free: no message depends on the constant of the gate.

Not claimed: that `PallasRun.rounds` passes these values to `masked` (`PallasSpec.foldAll` is
a copy, by reading, of the loop variable of `rounds`); anything about the masks, the product
operands, the sacrifice and the batch rounds, which are functions of the pad words; anything
about bytes or about the Rust prover; and nothing for a record with bit products or
selections. -/
theorem clearOf_readGates_of_plain (hR : Spec.checkRelation c s e = .ok R)
    (hplain : R.plain = true)
    (hG : Spec.FieldRelation.exact "Pallas gate tables" s.fields
      (Spec.PallasRun.readGates shape x grid values ws) = .ok bat)
    (hE : Spec.FieldRelation.exact "Pallas lookup tables" s.optional
      (Spec.PallasRun.readExtra bat ws mix) = .ok bat')
    (hgroups : p.groups = (Spec.expectedDimensions c).groups)
    (hrounds : p.gateRounds = (Spec.expectedDimensions c).rounds)
    (pub : ℕ → PallasBaseField) (st : GState p PallasBaseField) (π : ℕ → PallasBaseField)
    (hw : ∀ i, i < R.equations.size →
      ((ws.getD i 0 : ℕ) : PallasBaseField) = eqWeight st.eq i)
    (point : List ℕ) (hpoint : st.point = point.map fun r => ((r : ℕ) : PallasBaseField)) :
    clearOf (Fq2 := Fq2) (gate R pub) R.slots.size (slotInts R grid) st π .pallasLinear =
        some (fun _ => ((bat'.lin : ℕ) : PallasBaseField)) ∧
      (point.length < p.gateRounds → ∀ t,
        clearOf (Fq2 := Fq2) (gate R pub) R.slots.size (slotInts R grid) st π
            (.pallasRound t) =
          some (fun k : Fin p.degree =>
            (((Spec.PallasRun.coeffs (foldAll bat'.groups point) p.degree).getD k 0 : ℕ) :
              PallasBaseField))) ∧
      ∀ g j, clearOf (Fq2 := Fq2) (gate R pub) R.slots.size (slotInts R grid) st π
          (.terminalFactor g j) =
        some (fun _ => ((entry (foldAll bat'.groups point) g j 0 : ℕ) : PallasBaseField)) := by
  obtain ⟨hbat, -, hgr, -⟩ := batch_of_plain hR hplain hG hE
  obtain ⟨-, hwf⟩ := Spec.checkRelation_eq_ok.mp hR
  obtain ⟨hf, -, -⟩ := wf_iff.mp hwf
  have F := fieldFacts hf
  rw [← hbat] at hgr
  obtain ⟨hok, hdegs, hpos, hsize⟩ := groups_of_plain hplain hwf hgr
  -- the tables of the gate of the model are the casts of the entries of the batch
  have htab : ∀ g j, (fun i => ((entry bat'.groups g j i : ℕ) : PallasBaseField)) =
      (gate R pub st.eq).table R.slots.size (slotInts R grid) g j := fun g j =>
    funext fun i => (table_readGates_of_plain hR hplain hG hE pub g j i).trans
      (table_gateOf_congr F pub _ hw g j i)
  refine ⟨?_, fun hlen t => ?_, fun g j => ?_⟩
  · show (some fun _ => (gate R pub st.eq).linear R.slots.size (slotInts R grid)) = _
    refine congrArg some (funext fun _ => ?_)
    rw [lin_readGates_of_plain hR hplain hG hE pub]
    exact linear_gateOf_congr F pub _ fun i hi => (hw i hi).symm
  · show (some (sentRound p.degree p.groups (p.gateRounds - st.point.length - 1) fun g j =>
      bindAll st.point ((gate R pub st.eq).table R.slots.size (slotInts R grid) g j))) = _
    refine congrArg some (funext fun k => ?_)
    have hm : ∀ G ∈ (foldAll bat'.groups point).toList,
        G.rows.size ≤ 2 ^ (p.gateRounds - st.point.length - 1 + 1) := by
      intro G hG
      have := foldAll_rows hsize point (by rw [← hrounds]; omega) G hG
      rw [hpoint, List.length_map]
      have e : p.gateRounds - point.length - 1 + 1 = p.gateRounds - point.length := by omega
      rw [e, hrounds]
      exact this
    rw [coeffs_sentRound cast_modulus (foldAll_ok hok point)
      (fun G hG => by
        obtain ⟨G', hG', e⟩ := foldAll_degree_mem point hG
        exact e ▸ hpos G' hG') _ hm p.degree k,
      foldAll_degrees, hdegs, ← hgroups]
    refine congrArg (fun T => sentRound p.degree p.groups _ T k) ?_
    funext g j
    rw [← htab g j, hpoint]
    exact funext fun i => (entry_foldAll cast_modulus hok point g j i).symm
  · show (some fun _ => tableAt st.point
      ((gate R pub st.eq).table R.slots.size (slotInts R grid) g j)) = _
    refine congrArg some (funext fun _ => ?_)
    rw [← htab g j, hpoint]
    exact (entry_foldAll_zero cast_modulus hok point g j).symm

end Messages

end PQZcash.Hinoki.ZK.RelationModel
