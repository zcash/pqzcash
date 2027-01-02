module

public import PQZcash.Hinoki.ZK.RelationModel

@[expose] public section

/-!
# The binary circuit of a relation record on Boolean bits

The profile bounds take the binary circuit as a parameter with the hypothesis `hcirc`: the
circuit holds on the bits of a satisfying witness. `RelationModel.lean` defines the circuit of
a relation record, with affine forms over a field of characteristic two. This file states what
the gates and the bindings of the record say of Boolean bits, and proves `hcirc` from it.

## The objects

* `formVal R b aux f`: the Boolean value of a binary form of the record on the grid bits `b`,
  with the values `aux` of the derived wires: the exclusive or of its constant and its wires.
* `derivedVals R b`: the values of the derived wires, each from the earlier ones.
* `GateHolds R b g`: the output wire of the gate is its affine part, exclusive or the
  conjunction of the two operands of its product if it has one. This is the comparison that
  `Binary.gates` makes.
* `BindingHolds R b B`: each wire of the binding is the bit of the cell or of the constant that
  it is bound to, and zero beyond the width of the cell.
* `BinaryHolds R b`: all gates and all bindings hold. The word additions are not in it; the
  binary reduction does not read them.

## The result

`circuit_holds`: for a relation that passes `Relation.WF p d` and a table of more than
`p.fieldBits` entries, `BinaryHolds R b` gives `(circuit K R).Holds N (bitsOf b)` over any
commutative ring `K` of characteristic two. This is `hcirc` of the circuit records.

## What is not shown

That the gates and the bindings hold on the grid of a witness that satisfies the executable
specification (`Spec.Satisfies`) is not proved here; `BinaryHolds` is the hypothesis. It is
`binaryHolds_of_satisfies` in `RelationSatisfies.lean`, for the record that `Spec.parse`
returns. The converse of `circuit_holds` is not proved.
-/

namespace PQZcash.Hinoki.ZK.RelationModel

open PQZcash.Hinoki.Spec (Relation Dimensions ceilLg)
open PQZcash.Hinoki.ZK.Checks Finset

/-! ## The Boolean reading -/

section Reading

variable (R : Relation) (b : ℕ → Bool)

/-- The value of a wire: the grid bit of a logical wire, or the value `aux[j]` of derived wire
`j`. -/
def wireVal (aux : List Bool) : Relation.Wire → Bool
  | .grid i => b (addr R i)
  | .derived j => aux.getD j false

/-- The value of a binary form: the exclusive or of its constant and its wires. -/
def formVal (aux : List Bool) (f : Relation.Form) : Bool :=
  f.wires.toList.foldl (fun acc w => acc ^^ wireVal R b aux w) f.const

/-- The values of the derived wires, each from the earlier ones. -/
def derivedVals : List Bool :=
  R.derived.toList.foldl (fun aux f => aux ++ [formVal R b aux f]) []

/-- The value of the product of two operands. -/
def factorsVal (f : Relation.Factors) : Bool :=
  formVal R b (derivedVals R b) f.left && formVal R b (derivedVals R b) f.right

/-- The gate holds on the bits `b`: its output wire is its affine part, exclusive or its
product if it has one. -/
def GateHolds (g : Relation.Gate) : Prop :=
  b (addr R g.output) =
    (formVal R b (derivedVals R b) g.linear ^^ (g.product.map (factorsVal R b)).getD false)

/-- The binding holds on the bits `b`: wire `j` of the binding is bit `j` of the cell, or zero
beyond the width of the cell, or bit `j` of the constant. -/
def BindingHolds (B : Relation.Binding) : Prop :=
  ∀ j < B.width, b (addr R (B.start + j)) =
    match B.source with
    | .cell bit width => decide (j < width) && b (bit + j)
    | .constant v => v.testBit j

/-- Every gate and every binding of the relation holds on the bits `b`. The word additions are
not part of it. -/
def BinaryHolds : Prop :=
  (∀ g ∈ R.gates.toList, GateHolds R b g) ∧ ∀ B ∈ R.bindings.toList, BindingHolds R b B

end Reading

/-! ## The numbering of the gates and the products -/

section Numbering

variable {R : Relation}

/-- A list that passes `distinctBelow` has no repetition. -/
theorem distinctBelow_nodup {n : ℕ} {xs : Array ℕ} (h : Relation.distinctBelow n xs = true) :
    xs.toList.Nodup := by
  unfold Relation.distinctBelow at h
  rw [← Array.foldl_toList] at h
  have key : ∀ (l pre : List ℕ) (seen : Array Bool) (ok : Bool),
      (∀ y ∈ pre, seen.getD y true = true) → (ok = true → pre.Nodup) →
      (l.foldl (fun (acc : Array Bool × Bool) x =>
        (acc.1.setIfInBounds x true, acc.2 && (acc.1.getD x true == false))) (seen, ok)).2 = true →
      (l.reverse ++ pre).Nodup := by
    intro l
    induction l with
    | nil =>
      intro pre seen ok _ h2 h
      simpa using h2 h
    | cons x l ih =>
      intro pre seen ok h1 h2 h
      have := ih (x :: pre) (seen.setIfInBounds x true) (ok && (seen.getD x true == false))
        (fun y hy => ?_) (fun hok => ?_) h
      · simpa using this
      · by_cases hyx : y = x
        · subst hyx
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
          simp only [↓reduceIte]
          split <;> rfl
        · have hy' : y ∈ pre := by
            rcases List.mem_cons.mp hy with hy | hy
            · exact absurd hy hyx
            · exact hy
          have := h1 y hy'
          simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds] at this ⊢
          split
          · exact absurd ‹x = y›.symm hyx
          · exact this
      · simp only [Bool.and_eq_true, beq_iff_eq] at hok
        refine List.nodup_cons.mpr ⟨fun hx => ?_, h2 hok.1⟩
        have := h1 x hx
        rw [hok.2] at this
        cases this
  simpa using key xs.toList [] _ true (by simp) (by simp) h

/-- The numbering of the gates and of the products of a relation that passes the binary test:
no two gates have one index, no two products have one slot, and the slots are below the number
of products. -/
structure Numbering (R : Relation) : Prop where
  /-- Two gates with one index are one gate. -/
  index_inj : ∀ g ∈ R.gates.toList, ∀ g' ∈ R.gates.toList, g.index = g'.index → g = g'
  /-- Two gates whose products have one slot are one gate. -/
  slot_inj : ∀ g ∈ R.gates.toList, ∀ g' ∈ R.gates.toList, ∀ f f', g.product = some f →
    g'.product = some f' → f.slot = f'.slot → g = g'
  /-- The slot of a product is below the number of products. -/
  slot_lt : ∀ g ∈ R.gates.toList, ∀ f, g.product = some f → f.slot < R.productCount

/-- Two entries of a list with one image under a partial map whose images have no repetition
are one entry. -/
theorem eq_of_nodup_filterMap {α β : Type} (φ : α → Option β) : ∀ (l : List α),
    (l.filterMap φ).Nodup → ∀ x ∈ l, ∀ y ∈ l, ∀ s, φ x = some s → φ y = some s → x = y
  | [], _, _, hx, _, _, _, _, _ => by simp at hx
  | a :: l, h, x, hx, y, hy, s, hxs, hys => by
    have hl : (l.filterMap φ).Nodup := by
      cases ha : φ a with
      | none => simpa [List.filterMap_cons, ha] using h
      | some t =>
        rw [List.filterMap_cons, ha] at h
        exact (List.nodup_cons.mp h).2
    have hhead : ∀ z ∈ l, φ a = some s → φ z = some s → False := by
      intro z hz ha hzs
      rw [List.filterMap_cons, ha] at h
      exact (List.nodup_cons.mp h).1 (List.mem_filterMap.mpr ⟨z, hz, hzs⟩)
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact (hhead y hy' hxs hys).elim
    · exact (hhead x hx' hys hxs).elim
    · exact eq_of_nodup_filterMap φ l hl x hx' y hy' s hxs hys

/-- A relation that passes the binary test has the numbering above. -/
theorem numbering (h : R.binaryOk = true) : Numbering R := by
  simp only [Relation.binaryOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    Array.all_eq_true_iff_forall_mem, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, h8⟩, h9⟩, h10⟩, -⟩, -⟩ := h
  have n9 := distinctBelow_nodup h9
  have n10 := distinctBelow_nodup h10
  refine ⟨fun g hg g' hg' hi => ?_, fun g hg g' hg' f f' hf hf' hs => ?_, fun g hg f hf => ?_⟩
  · rw [Array.toList_map] at n9
    exact List.inj_on_of_nodup_map n9 hg hg' hi
  · rw [Array.toList_filterMap] at n10
    exact eq_of_nodup_filterMap _ _ n10 g hg g' hg' f.slot (by simp [hf]) (by simp [hf', hs])
  · have := (h8 g (Array.mem_toList_iff.mp hg)).2
    rw [hf] at this
    simp only [Option.all_some, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1.1

/-- What `factorsAt` finds is a gate of the relation, its product, and the slot asked for. -/
theorem factorsAt_spec {i : ℕ} {x : Relation.Gate × Relation.Factors}
    (h : factorsAt R i = some x) :
    x.1 ∈ R.gates.toList ∧ x.1.product = some x.2 ∧ x.2.slot = i := by
  obtain ⟨g, hg, hx⟩ := List.exists_of_findSome?_eq_some h
  cases hp : g.product with
  | none => simp [hp] at hx
  | some f =>
    simp only [hp, Option.bind_some] at hx
    split at hx
    · cases hx
      exact ⟨hg, hp, by simpa using ‹(f.slot == i) = true›⟩
    · cases hx

/-- `factorsAt` finds the product of a gate at its slot. -/
theorem factorsAt_slot (Nm : Numbering R) {g : Relation.Gate} (hg : g ∈ R.gates.toList)
    {f : Relation.Factors} (hf : g.product = some f) : factorsAt R f.slot = some (g, f) := by
  have hsome : (factorsAt R f.slot).isSome := by
    unfold factorsAt
    rw [List.findSome?_isSome_iff]
    exact ⟨g, hg, by simp [hf]⟩
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨hxm, hxp, hxs⟩ := factorsAt_spec hx
  have hxg : x.1 = g := Nm.slot_inj _ hxm _ hg _ _ hxp hf hxs
  have hxf : x.2 = f := by
    rw [hxg, hf] at hxp
    exact (Option.some.inj hxp).symm
  rw [hx, ← hxg, ← hxf]

end Numbering

/-! ## The forms on Boolean bits -/

section Eval

variable {K : Type} [CommRing K] {R : Relation} {b : ℕ → Bool} {N : ℕ}

/-- The field element of a Boolean: one when it is set. -/
def ofBool (K : Type) [CommRing K] (x : Bool) : K := if x then 1 else 0

/-- The bit table of Boolean bits is `ofBool` of each bit. -/
theorem bitsOf_apply (a : ℕ) : (bitsOf b a : K) = ofBool K (b a) := rfl

/-- In characteristic two, the exclusive or of Booleans is the sum. -/
theorem ofBool_xor [CharP K 2] (x y : Bool) : ofBool K (x ^^ y) = ofBool K x + ofBool K y := by
  cases x <;> cases y <;> simp [ofBool, CharTwo.add_self_eq_zero]

/-- The conjunction of Booleans is the product. -/
theorem ofBool_and (x y : Bool) : ofBool K (x && y) = ofBool K x * ofBool K y := by
  cases x <;> cases y <;> simp [ofBool]

/-- The form of a bit below the table size has the value of the bit. -/
theorem eval_bitForm {a : ℕ} (ha : a < N) (bits : ℕ → K) :
    (bitForm a : Form K).eval N bits = bits a := by
  simp [Form.eval, bitForm, ha]

/-- A constant form has the value of its constant. -/
theorem eval_constForm (c : Bool) (bits : ℕ → K) :
    (constForm c : Form K).eval N bits = ofBool K c := by
  simp [Form.eval, constForm, ofBool]

/-- The zero form has value zero. -/
theorem eval_zeroForm (bits : ℕ → K) : (zeroForm : Form K).eval N bits = 0 := by
  simp [Form.eval, zeroForm]

/-- The forms `auxF` have the Boolean values `auxV` on the bits `b`, entry by entry, and zero
beyond both lists. -/
def Reads (N : ℕ) (b : ℕ → Bool) (auxF : List (Form K)) (auxV : List Bool) : Prop :=
  ∀ j, (auxF.getD j zeroForm).eval N (bitsOf b) = ofBool K (auxV.getD j false)

variable {auxF : List (Form K)} {auxV : List Bool}

/-- The form of a wire has the value of the wire. -/
theorem eval_wireForm (haddr : ∀ i, addr R i < N) (h : Reads N b auxF auxV)
    (w : Relation.Wire) :
    (wireForm K R auxF w).eval N (bitsOf b) = ofBool K (wireVal R b auxV w) := by
  cases w with
  | grid i => exact eval_bitForm (haddr i) _
  | derived j => exact h j

variable [CharP K 2]

/-- The form of a binary form has its Boolean value. -/
theorem eval_formOf (haddr : ∀ i, addr R i < N) (h : Reads N b auxF auxV)
    (f : Relation.Form) :
    (formOf K R auxF f).eval N (bitsOf b) = ofBool K (formVal R b auxV f) := by
  have key : ∀ (ws : List Relation.Wire) (A : Form K) (a : Bool),
      A.eval N (bitsOf b) = ofBool K a →
      (ws.foldl (fun acc w => acc.add (wireForm K R auxF w)) A).eval N (bitsOf b) =
        ofBool K (ws.foldl (fun acc w => acc ^^ wireVal R b auxV w) a) := by
    intro ws
    induction ws with
    | nil =>
      intro A a hA
      exact hA
    | cons w ws ih =>
      intro A a hA
      exact ih _ _ (by rw [Form.eval_add, hA, eval_wireForm haddr h, ofBool_xor])
  exact key _ _ _ (eval_constForm _ _)

/-- The forms of the derived wires have the values of the derived wires. -/
theorem reads_derived (haddr : ∀ i, addr R i < N) :
    Reads N b (derivedForms K R) (derivedVals R b) := by
  have key : ∀ (ds : List Relation.Form) (auxF : List (Form K)) (auxV : List Bool),
      auxF.length = auxV.length → Reads N b auxF auxV →
      Reads N b (ds.foldl (fun aux f => aux ++ [formOf K R aux f]) auxF)
        (ds.foldl (fun aux f => aux ++ [formVal R b aux f]) auxV) := by
    intro ds
    induction ds with
    | nil =>
      intro _ _ _ h
      exact h
    | cons f ds ih =>
      intro auxF auxV hlen h
      refine ih _ _ (by simp [hlen]) fun j => ?_
      rcases lt_trichotomy j auxF.length with hj | hj | hj
      · have hj' : j < auxV.length := hlen ▸ hj
        have := h j
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD] at this ⊢
        rwa [List.getElem?_append_left hj, List.getElem?_append_left hj']
      · subst hj
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_right le_rfl, List.getElem?_append_right (le_of_eq hlen.symm),
          hlen]
        simpa using eval_formOf haddr h f
      · have hj' : auxV.length < j := hlen ▸ hj
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
        simp [eval_zeroForm, ofBool]
  exact key _ [] [] rfl fun j => by simp [eval_zeroForm, ofBool]

end Eval

/-! ## The circuit holds -/

section Holds

variable {K : Type} [CommRing K] [CharP K 2] {p : Spec.Profile} {d : Dimensions}
  {R : Relation}

/-- A Boolean that is the exclusive or of two others, exclusive or the first of them, is the
second. -/
theorem xor_cancel : ∀ a l q : Bool, a = (l ^^ q) → (a ^^ l) = q := by decide

/-- **The circuit of a relation holds on bits on which its gates and bindings hold.** Let `R`
pass the test at the profile `p`, and let the table have more than `p.fieldBits` entries. If
every gate and every binding of `R` holds on the Boolean bits `b`, then the circuit of `R`
holds on the table of `b`, over any commutative ring of characteristic two. This is `hcirc` of
the circuit records for the circuit `circuit K R`.

The hypothesis `BinaryHolds` is about the record `R`; that it holds for a witness of the
executable specification is `binaryHolds_of_satisfies`, for the record of the sections. -/
theorem circuit_holds (hwf : R.WF p d) {N : ℕ} (hN : p.fieldBits < N) {b : ℕ → Bool}
    (hb : BinaryHolds R b) : (circuit K R).Holds N (bitsOf b) := by
  have hbits := bits_eq (wf_iff.mp hwf).1
  have B := binaryFacts (wf_iff.mp hwf).2.1
  have Nm := numbering (wf_iff.mp hwf).2.1
  have haddr : ∀ i, addr R i < N := by
    intro i
    by_cases hi : i < R.address.size
    · have := addr_lt B hi
      omega
    · have : addr R i = 0 := by simp [addr, hi]
      omega
  have hreads : Reads (K := K) N b (derivedForms K R) (derivedVals R b) := reads_derived haddr
  have hterm : ∀ g i, (circuit K R).productAt N (bitsOf b) g i =
      ((factorsAt R i).map fun x =>
        if x.1.index = g then ofBool K (factorsVal R b x.2) else 0).getD 0 := by
    intro g i
    have key : ∀ o : Option (Relation.Gate × Relation.Factors),
        (if (o.map fun x => x.1.index).getD 0 = g then
          ((o.map fun x => formOf K R (derivedForms K R) x.2.left).getD zeroForm).eval N
              (bitsOf b) *
            ((o.map fun x => formOf K R (derivedForms K R) x.2.right).getD zeroForm).eval N
              (bitsOf b)
        else 0) =
          (o.map fun x => if x.1.index = g then ofBool K (factorsVal R b x.2) else 0).getD 0 := by
      intro o
      cases o with
      | none => simp [eval_zeroForm]
      | some x =>
        simp only [Option.map_some, Option.getD_some, eval_formOf haddr hreads, factorsVal,
          ofBool_and]
    exact key (factorsAt R i)
  refine ⟨fun g _ => ?_, fun k hk => ?_⟩
  · show (((gateAt R g).map (gateForm K R)).getD zeroForm).eval N (bitsOf b) =
      ∑ i ∈ range R.productCount, (circuit K R).productAt N (bitsOf b) g i
    simp only [hterm]
    cases hG : gateAt R g with
    | none =>
      rw [Option.map_none, Option.getD_none, eval_zeroForm]
      refine (sum_eq_zero fun i _ => ?_).symm
      cases hx : factorsAt R i with
      | none => rfl
      | some x =>
        have hne : x.1.index ≠ g := fun h => by
          have := List.find?_eq_none.mp hG x.1 (factorsAt_spec hx).1
          simp [h] at this
        simp [hne]
    | some G =>
      have hGm : G ∈ R.gates.toList := List.mem_of_find?_eq_some hG
      have hGi : G.index = g := by simpa using List.find?_some hG
      have hgate : GateHolds R b G := hb.1 G hGm
      have hlin : (gateForm K R G).eval N (bitsOf b) =
          ofBool K (b (addr R G.output) ^^ formVal R b (derivedVals R b) G.linear) := by
        unfold gateForm
        rw [Form.eval_add, eval_bitForm (haddr _), eval_formOf haddr hreads, ofBool_xor,
          bitsOf_apply]
      rw [Option.map_some, Option.getD_some, hlin, xor_cancel _ _ _ hgate]
      cases hp : G.product with
      | none =>
        have hfalse : ofBool K false = 0 := by simp [ofBool]
        rw [Option.map_none, Option.getD_none, hfalse]
        refine (sum_eq_zero fun i _ => ?_).symm
        cases hx : factorsAt R i with
        | none => rfl
        | some x =>
          obtain ⟨hxm, hxp, -⟩ := factorsAt_spec hx
          have hne : x.1.index ≠ g := fun h => by
            have hxG := Nm.index_inj _ hxm _ hGm (h.trans hGi.symm)
            rw [hxG, hp] at hxp
            cases hxp
          simp [hne]
      | some f =>
        rw [Option.map_some, Option.getD_some, sum_eq_single f.slot]
        · simp [factorsAt_slot Nm hGm hp, hGi]
        · intro i _ hi
          cases hx : factorsAt R i with
          | none => rfl
          | some x =>
            obtain ⟨hxm, hxp, hxs⟩ := factorsAt_spec hx
            have hne : x.1.index ≠ g := fun h => by
              have hxG := Nm.index_inj _ hxm _ hGm (h.trans hGi.symm)
              rw [hxG, hp] at hxp
              have hxf : x.2 = f := (Option.some.inj hxp).symm
              exact hi (by rw [← hxs, hxf])
            simp [hne]
        · intro hn
          exact absurd (mem_range.mpr (Nm.slot_lt G hGm f hp)) hn
  · show ((bindingForms K R).getD k zeroForm).eval N (bitsOf b) = 0
    have hk' : k < (bindingForms K R).length := hk
    have hmem : (bindingForms K R).getD k zeroForm ∈ bindingForms K R := by
      rw [List.getD_eq_getElem _ _ hk']
      exact List.getElem_mem hk'
    generalize (bindingForms K R).getD k zeroForm = F at hmem ⊢
    simp only [bindingForms, List.mem_flatMap, List.mem_map, List.mem_range] at hmem
    obtain ⟨B', hB, j, hj, rfl⟩ := hmem
    have hbind := hb.2 B' hB j hj
    unfold bindingBit
    rw [Form.eval_add, eval_bitForm (haddr _), bitsOf_apply, hbind]
    cases hs : B'.source with
    | cell bit width =>
      dsimp only
      by_cases hjw : j < width
      · have hlt : bit + j < N := by
          have := B.binding_cell B' hB bit width hs j hjw
          have := B.wordBase_le
          omega
        simp only [hjw, ↓reduceIte, decide_true, Bool.true_and]
        rw [eval_bitForm hlt, bitsOf_apply]
        exact CharTwo.add_self_eq_zero _
      · simp only [hjw, ↓reduceIte, decide_false, Bool.false_and]
        rw [eval_zeroForm]
        simp [ofBool]
    | constant v =>
      dsimp only
      rw [eval_constForm]
      exact CharTwo.add_self_eq_zero _

end Holds

end PQZcash.Hinoki.ZK.RelationModel
