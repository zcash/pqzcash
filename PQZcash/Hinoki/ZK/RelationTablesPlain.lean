module

public import PQZcash.Hinoki.ZK.ReadName
public import PQZcash.Hinoki.ZK.RelationGateTables
public import PQZcash.Hinoki.ZK.RelationSatisfiesField

@[expose] public section

/-!
# The tables of the prover of the specification, for a record without optional rows

`ExtraTablesFromSpec` (`RelationGateTables.lean`) states that the tables which the prover of
the specification builds from the sections of a key (`PallasRun.readGates`, then
`PallasRun.readExtra`) are `Gate.table` of the gate of the record of those sections. This
file proves it for the records with no bit product and no selection (`Relation.plain`).

## What is proved

* `table_readGates_of_plain`: for the record `R` that `Spec.checkRelation` returns, if it is
  plain and the two readers return a batch, every entry of the groups of the batch is, in the
  Pallas base field, the entry of `Gate.table` of `gateOf R` at the same indices, on the slot
  integers of the grid.
* `extraTablesFromSpec_of_plain`: `ExtraTablesFromSpec c s e R` for every plain `R`.

The checker finds the record of the pinned key switch authorization key plain (a run, not a
theorem); for that record the statement covers every factor of the field sumcheck. The
record of the join-split key has bit products and selections, and for it
`ExtraTablesFromSpec` is still open.

## What is not claimed

* Nothing about the Rust prover: the statement is about the readers of the specification.
* Nothing here about the gate of the model for the linear part and the constant of the batch
  (`Batch.lin`, `Batch.constant`): `readGates_batch` states them in the terms of the field
  part, and `RelationMessagesPlain.lean` relates them to the gate. Nothing here about the
  weights (`PallasRun.equality`) or about the round polynomials that the prover of the
  specification forms from the tables (`PallasRun.coeffs`, `PallasRun.fold`); these are in
  `PallasSpecWeights.lean`, `PallasSpecCoeffs.lean` and `PallasSpecRounds.lean`.
* No key is shown to have a plain record: `R.plain` is a hypothesis, which the checker
  evaluates on a capture.

## How

`readGates_pair` runs `PallasRun.readGates` and the storing reader `Relation.readFields` from
one cursor, as `readFields_pair` does for the field check. The prover of the specification
closes a group when the number of factors changes; the invariant `GroupsOf` says that the
closed groups with the open one are the runs of the products read so far
(`List.splitBy`), and `splitBy_concat_false` and `splitBy_concat_true` give the runs with one
more product. The two readers run under different section names, which a cursor carries;
`ReadName.lean` shows that the result of a reader does not depend on the name.
`readGates_batch` is the same run with the linear part and the constant of the batch, and
`readGates_pair` is its first part. `readExtra_batch_plain` shows that the optional section
of a plain record leaves the batch as it is.
`rowOf_cast` casts an entry of a row to the field, where it is the factor that the evaluator
`Relation.rowValue` computes, which `table_gateOfExtra_rowValue` relates to the gate.
-/

namespace PQZcash.Hinoki.ZK.RelationModel

open PQZcash.Fields CompElliptic.Fields.Pasta Checks Recovery
open PQZcash.Hinoki.Spec (Relation)
open PQZcash.Hinoki.Spec.Relation (GateRow)
open PQZcash.Hinoki.Spec.FieldRelation (Read Cursor modulus)
open PQZcash.Hinoki.ZK.ReadPair

/-! ## Runs of a list with one more entry -/

section Lists

variable {α : Type}

/-- One more entry that is not related to the last starts a new run. -/
theorem splitBy_concat_false (r : α → α → Bool) (l : List α) (a : α)
    (h : ∀ x ∈ l.getLast?, r x a = false) : (l ++ [a]).splitBy r = l.splitBy r ++ [[a]] := by
  rw [List.splitBy_append_cons [] h]
  rfl

/-- One more entry that is related to the last joins the last run. -/
theorem splitBy_concat_true (r : α → α → Bool) {l : List α} {a last : α}
    (hlast : l.getLast? = some last) (h : r last a = true) :
    ∃ init g, l.splitBy r = init ++ [g] ∧ g ≠ [] ∧
      (l ++ [a]).splitBy r = init ++ [g ++ [a]] := by
  have hne : l ≠ [] := by
    rintro rfl
    cases hlast
  have hs : l.splitBy r ≠ [] := List.splitBy_ne_nil.mpr hne
  have hig := (List.dropLast_append_getLast hs).symm
  generalize (l.splitBy r).dropLast = init at hig
  generalize (l.splitBy r).getLast hs = g at hig
  have hmem : ∀ m ∈ init ++ [g], m ∈ l.splitBy r := fun m hm => by rw [hig]; exact hm
  have hg : g ≠ [] := List.ne_nil_of_mem_splitBy (hmem g (by simp))
  have hflat : l = init.flatten ++ g := by
    have := List.flatten_splitBy r l
    rw [hig, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil] at this
    exact this.symm
  have hglast : g.getLast? = some last := by
    rw [← hlast, hflat, List.getLast?_append_of_ne_nil _ hg]
  have hchain := List.isChain_getLast_head_splitBy r l
  rw [hig, List.isChain_append] at hchain
  refine ⟨init, g, hig, hg, ?_⟩
  rw [List.splitBy_eq_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, hflat,
      List.append_assoc]
  · intro hnil
    rcases List.mem_append.mp hnil with hm | hm
    · exact List.nil_notMem_splitBy r l (hmem [] (List.mem_append_left _ hm))
    · rw [List.mem_singleton] at hm
      exact absurd hm.symm (by simp)
  · intro m hm
    rcases List.mem_append.mp hm with hm | hm
    · exact List.isChain_of_mem_splitBy (hmem m (List.mem_append_left _ hm))
    · rw [List.mem_singleton] at hm
      subst hm
      refine List.IsChain.append (List.isChain_of_mem_splitBy (hmem g (by simp)))
        (List.isChain_singleton a) fun x hx y hy => ?_
      rw [hglast] at hx
      obtain rfl := Option.some.inj hx
      obtain rfl : a = y := by simpa using hy
      exact h
  · rw [List.isChain_append]
    refine ⟨hchain.1, List.isChain_singleton _, fun x hx y hy => ?_⟩
    obtain rfl : g ++ [a] = y := by simpa using hy
    obtain ⟨hx', hg', hr⟩ := hchain.2.2 x hx g (by simp)
    refine ⟨hx', by simp, ?_⟩
    rw [List.head_append_of_ne_nil hg]
    exact hr

end Lists

/-! ## The rows of the prover of the specification -/

/-- The row of a product in the tables that `PallasRun.readGates` builds, as a function of the
coefficient table, the slot values and the weights of the equations: the values of the
factors modulo the field, with the last multiplied by the coefficient of the product and the
weight of its equation. -/
def rowOf (coeffs vals ws : Array ℕ) (P : Relation.Product) : Array ℕ :=
  (P.factors.map fun t => Relation.termsNat coeffs vals t % modulus).modify (P.factors.size - 1)
    (Spec.PallasRun.mul (Spec.PallasRun.mul (coeffs.getD P.coeff 0) (ws.getD P.eq 0)))

/-- The group of a run of products in those tables: the degree of the run and a row for each
product. -/
def groupOf (coeffs vals ws : Array ℕ) (run : List Relation.Product) : Spec.PallasRun.Group :=
  ⟨runDegree run, (run.map (rowOf coeffs vals ws)).toArray⟩

/-- An entry read with `!` is the entry read with the default zero. -/
theorem getBang_eq_getD (ws : Array ℕ) (i : ℕ) : ws[i]! = ws.getD i 0 := by
  rw [Array.getElem!_eq_getD]
  rfl

/-- **The factors and the coefficient of one product, for both readers.** From one cursor,
the prover of the specification reads `d` linear forms, evaluating them, and the index of a
coefficient that it looks up; the storing reader reads `d` linear forms and the index. Then
both end at the same cursor, there are `d` factors, the values are those of the factors
modulo the field, and the coefficient is in the table. -/
theorem row_pair {coeffs sV : Array ℕ} {d : ℕ} {c c₁ c₂ cS c₁' cM : Cursor} {row : Array ℕ}
    {k cf : ℕ} {kind : String} {factors : Array (Array Relation.Term)} {k' : ℕ}
    (hloop : forIn (m := Read) (List.range' 0 [:d].size) (#[] : Array ℕ) (fun _ s => do
      let v ← Spec.FieldRelation.linear coeffs sV
      pure (ForInStep.yield (s.push v))) c = .ok row c₁)
    (hk : Spec.FieldRelation.readN 4 c₁ = .ok k c₂)
    (hck : Spec.FieldRelation.checked coeffs k kind c₂ = .ok cf cS)
    (gloop : forIn (m := Read) (List.range' 0 [:d].size) (Array.emptyWithCapacity d)
      (fun _ (s : Array (Array Relation.Term)) => do
        let ts ← Relation.readTerms
        pure (ForInStep.yield (s.push ts))) c = .ok factors c₁')
    (gk : Spec.FieldRelation.readN 4 c₁' = .ok k' cM) :
    cS = cM ∧ k = k' ∧ factors.size = d ∧
      row = factors.map (fun t => Relation.termsNat coeffs sV t % modulus) ∧
      cf = coeffs.getD k 0 := by
  rw [range_size] at hloop gloop
  obtain ⟨rfl, hrow, hsize⟩ := forIn_pair_range (fun n (a : Array ℕ)
      (b : Array (Array Relation.Term)) _ =>
      a = b.map (fun t => Relation.termsNat coeffs sV t % modulus) ∧ b.size = n) _ _ (by
    intro n s t c s' t' c₁ c₂ hI hf hg
    rd_simp at hf
    rd_simp at hg
    obtain ⟨v, e1, hv, rfl, rfl⟩ := hf
    obtain ⟨ts, e1', hts, rfl, rfl⟩ := hg
    obtain ⟨rfl, rfl⟩ := linear_readTerms hv hts
    exact ⟨_, _, rfl, rfl, rfl, by rw [Array.map_push, hI.1], by rw [Array.size_push, hI.2]⟩)
    d 0 _ _ _ _ _ _ _
    ⟨by rw [Array.emptyWithCapacity_eq]; exact Array.map_empty.symm,
      by rw [Array.emptyWithCapacity_eq]; rfl⟩ hloop gloop
  obtain ⟨rfl, rfl⟩ := det hk gk
  obtain ⟨-, rfl, rfl⟩ := checked_ok.mp hck
  exact ⟨rfl, rfl, by rw [hsize, Nat.zero_add], hrow, rfl⟩

/-- The state of the loop of `PallasRun.readGates` over the products, after the products `P`:
the closed groups and the open one are the groups of the runs of `P`. Before the first
product there is no group and the open one has degree zero. -/
def GroupsOf (coeffs sV ws : Array ℕ) (st : Array Spec.PallasRun.Group × Spec.PallasRun.Group)
    (P : Array Relation.Product) : Prop :=
  (P = #[] ∧ st = (#[], ⟨0, #[]⟩)) ∨
    (st.2.degree ≠ 0 ∧ (∃ last, P.toList.getLast? = some last ∧ last.factors.size = st.2.degree) ∧
      st.1.toList ++ [st.2] =
        (P.toList.splitBy fun a b => a.factors.size == b.factors.size).map
          (groupOf coeffs sV ws))

/-- The group of one product. -/
theorem groupOf_singleton (coeffs sV ws : Array ℕ) (Q : Relation.Product) :
    groupOf coeffs sV ws [Q] = ⟨Q.factors.size, #[].push (rowOf coeffs sV ws Q)⟩ := rfl

/-- The group of a run with one more product. -/
theorem groupOf_concat (coeffs sV ws : Array ℕ) {g : List Relation.Product} (hg : g ≠ [])
    (Q : Relation.Product) :
    groupOf coeffs sV ws (g ++ [Q]) =
      ⟨(groupOf coeffs sV ws g).degree,
        (groupOf coeffs sV ws g).rows.push (rowOf coeffs sV ws Q)⟩ := by
  unfold groupOf runDegree
  rw [List.head?_append_of_ne_nil _ hg, List.map_append, List.map_singleton, List.push_toArray]

/-- **One more product keeps the groups.** The three branches of the loop of
`PallasRun.readGates`: a product of another degree closes the open group, if there is one,
and opens a group; a product of the degree of the open group adds a row to it. -/
theorem GroupsOf.push {coeffs sV ws : Array ℕ}
    {st : Array Spec.PallasRun.Group × Spec.PallasRun.Group} {P : Array Relation.Product}
    (h : GroupsOf coeffs sV ws st P) (Q : Relation.Product) (hQ : Q.factors.size ≠ 0) :
    GroupsOf coeffs sV ws
      (if st.2.degree = Q.factors.size then
          (st.1, ⟨st.2.degree, st.2.rows.push (rowOf coeffs sV ws Q)⟩)
        else if st.2.degree = 0 then (st.1, ⟨Q.factors.size, #[].push (rowOf coeffs sV ws Q)⟩)
        else (st.1.push st.2, ⟨Q.factors.size, #[].push (rowOf coeffs sV ws Q)⟩))
      (P.push Q) := by
  have hlast : (P.push Q).toList.getLast? = some Q := by
    rw [Array.toList_push, List.getLast?_concat]
  rcases h with ⟨rfl, rfl⟩ | ⟨hdeg, ⟨last, hl, hsz⟩, hgroups⟩
  · right
    have h0 : (0 : ℕ) ≠ Q.factors.size := fun e => hQ e.symm
    simp only [h0, ↓reduceIte]
    exact ⟨hQ, ⟨Q, hlast, rfl⟩, rfl⟩
  · right
    by_cases hd : st.2.degree = Q.factors.size
    · simp only [hd, ↓reduceIte]
      refine ⟨hQ, ⟨Q, hlast, rfl⟩, ?_⟩
      have hr : (fun a b : Relation.Product => a.factors.size == b.factors.size) last Q = true := by
        show (last.factors.size == Q.factors.size) = true
        rw [hsz, hd]
        exact beq_self_eq_true _
      obtain ⟨init, g, hig, hg, hcat⟩ := splitBy_concat_true
        (fun a b : Relation.Product => a.factors.size == b.factors.size) hl hr
      rw [hig, List.map_append, List.map_singleton] at hgroups
      obtain ⟨h1, h2⟩ := List.append_inj' hgroups rfl
      obtain h2 := List.singleton_inj.mp h2
      rw [Array.toList_push, hcat, List.map_append, List.map_singleton, groupOf_concat _ _ _ hg,
        ← h2, h1, hd]
    · simp only [hd, hdeg, ↓reduceIte]
      refine ⟨hQ, ⟨Q, hlast, rfl⟩, ?_⟩
      have hr : ∀ y ∈ P.toList.getLast?,
          (fun a b : Relation.Product => a.factors.size == b.factors.size) y Q = false := by
        intro y hy
        rw [hl] at hy
        obtain rfl := Option.some.inj hy
        show (last.factors.size == Q.factors.size) = false
        rw [hsz]
        exact beq_false_of_ne hd
      rw [Array.toList_push, Array.toList_push, splitBy_concat_false _ _ _ hr, List.map_append,
        List.map_singleton, groupOf_singleton, hgroups]

/-- The sum over the equations of the weight of the equation times a number of the equation:
what the loop of `PallasRun.readGates` over the equations accumulates, before a reduction. -/
def weighted (ws : Array ℕ) (F : Relation.Equation → ℕ) (E : Array Relation.Equation) : ℕ :=
  ∑ i ∈ Finset.range E.size, ws.getD i 0 * F (E.getD i default)

/-- No equation, no sum. -/
theorem weighted_empty (ws : Array ℕ) (F : Relation.Equation → ℕ) : weighted ws F #[] = 0 :=
  Finset.sum_range_zero _

/-- One more equation adds its term. -/
theorem weighted_push (ws : Array ℕ) (F : Relation.Equation → ℕ) (E : Array Relation.Equation)
    (q : Relation.Equation) :
    weighted ws F (E.push q) = weighted ws F E + ws.getD E.size 0 * F q := by
  unfold weighted
  rw [Array.size_push, Finset.sum_range_succ]
  have hlast : (E.push q).getD E.size default = q := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_push]
    simp only [↓reduceIte, Option.getD_some]
  rw [hlast]
  refine congrArg (· + _) (Finset.sum_congr rfl fun i hi => ?_)
  have hlt : i < E.size := Finset.mem_range.mp hi
  have hget : (E.push q).getD i default = E.getD i default := by
    have hne : ¬i = E.size := Nat.ne_of_lt hlt
    rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_push]
    simp only [hne, ↓reduceIte]
  rw [hget]

/-- The value of a public cell that `PallasRun.readGates` subtracts: the entry of the columns
of the instance at the address of the cell past the advice cells. -/
def cellNat (cols : Array (Array ℕ)) (advice rows a : ℕ) : ℕ :=
  (cols[(a - advice) / rows]!).getD ((a - advice) % rows) 0

/-- The constant of the batch that `PallasRun.readGates` builds, from the reduced sum `c0` of
the constants of the equations: the weighted public cells are subtracted one by one. -/
def constOf (ws : Array ℕ) (cell : ℕ → ℕ) (P : Array Relation.PublicCell) (c0 : ℕ) : ℕ :=
  P.foldl (fun acc c => Spec.PallasRun.minus acc
    (Spec.PallasRun.mul (ws.getD c.eq 0) (cell c.cell))) c0

/-- **The prover of the specification and the storing reader, on the field section from one
cursor: the whole batch.** The statement of `readGates_pair`, and with it the linear part and
the constant of the batch. The linear part is the sum over the equations of the weight times
the value of the linear form modulo the field, reduced (`weighted`). The constant is the
reduced weighted sum of the constants of the equations, from which the weighted public cells
are subtracted (`constOf`); the cells are read in the columns that `FieldRelation.readShape`
returns for the instance (`cellNat`). -/
theorem readGates_batch {shape x grid values : ByteArray} {ws : Array ℕ} {c : Cursor}
    {bat : Spec.PallasRun.Batch} {cS : Cursor} {f : Relation.FieldPart} {cM : Cursor}
    (hS : Spec.PallasRun.readGates shape x grid values ws c = .ok bat cS)
    (hM : Relation.readFields c = .ok f cM) :
    (cS = cM ∧ bat.slots = f.slots.map (fun s => slotWord grid s.bit s.width % modulus) ∧
      bat.groups.toList =
        (f.products.toList.splitBy fun a b => a.factors.size == b.factors.size).map
          (groupOf f.coeffs bat.slots ws)) ∧
      bat.lin = weighted ws
        (fun q => Relation.termsNat f.coeffs bat.slots q.linear % modulus) f.equations %
          modulus ∧
      ∃ cols, Spec.FieldRelation.readShape shape x f.columns f.rows = .ok cols ∧
        bat.constant = constOf ws (cellNat cols f.advice f.rows) f.publics
          (weighted ws (fun q => f.coeffs.getD q.constant 0) f.equations % modulus) := by
  unfold Spec.PallasRun.readGates at hS
  obtain ⟨bits, c1, h1, hS⟩ := bind_ok.mp hS
  obtain ⟨rows, c2, h2, hS⟩ := bind_ok.mp hS
  obtain ⟨adv, c3, h3, hS⟩ := bind_ok.mp hS
  obtain ⟨nSlots, c4, h4, hS⟩ := bind_ok.mp hS
  obtain ⟨nEqs, c5, h5, hS⟩ := bind_ok.mp hS
  obtain ⟨nProducts, c6, h6, hS⟩ := bind_ok.mp hS
  obtain ⟨nPublic, c7, h7, hS⟩ := bind_ok.mp hS
  obtain ⟨nCols, c8, h8, hS⟩ := bind_ok.mp hS
  split at hS
  swap
  · obtain ⟨_, _, hfail, _⟩ := bind_ok.mp hS
    exact (failRead_ok.mp hfail).elim
  rename_i hdim
  split at hS
  swap
  · obtain ⟨_, _, hfail, _⟩ := bind_ok.mp hS
    exact (throw_ok.mp hfail).elim
  rename_i cols hcols
  rd_simp at hS
  obtain ⟨_, _, ⟨rfl, rfl⟩, _, cA, hlab, sV', cB, hslots, _, cC, hlab2, nCoeff, cD, hnc, _, cE,
    hav1, coeffs, cF, hcoef, st2, cG, heq3, _, cH, htl, st3, cI, hprod, hfin⟩ := hS
  unfold Relation.readFields at hM
  rd_simp at hM
  obtain ⟨bits', d1, g1, rows', d2, g2, adv', d3, g3, ns', d4, g4, ne', d5, g5, np', d6, g6,
    npub', d7, g7, ncol', d8, g8, _, dA, glab, _, dAv, gav0, slots, dB, gslots, _, dC, glab2,
    nCoeff', dD, gnc, _, dE, gav1, coeffs', dF, gcoef, _, dG, gav2, E, dH, geq3, _, dI, gtl, _,
    dJ, gav3, P, dK, gprod, _, dL, gav4, Pb, dM, gpub, rfl, rfl⟩ := hM
  obtain ⟨rfl, rfl⟩ := det h1 g1
  obtain ⟨rfl, rfl⟩ := det h2 g2
  obtain ⟨rfl, rfl⟩ := det h3 g3
  obtain ⟨rfl, rfl⟩ := det h4 g4
  obtain ⟨rfl, rfl⟩ := det h5 g5
  obtain ⟨rfl, rfl⟩ := det h6 g6
  obtain ⟨rfl, rfl⟩ := det h7 g7
  obtain ⟨rfl, rfl⟩ := det h8 g8
  obtain ⟨-, rfl⟩ := det hlab glab
  obtain ⟨-, rfl⟩ := available_ok.mp gav0
  -- the slots
  unfold Spec.FieldRelation.readSlots at hslots
  rd_simp at hslots
  obtain ⟨-, -, hslots⟩ := hslots
  have hslots := hslots.elim (fun h => h.2.2) (fun h => h.2)
  obtain ⟨_, cA', hav0, sV, cB', hloopS, rfl, rfl⟩ := hslots
  obtain ⟨-, rfl⟩ := available_ok.mp hav0
  obtain ⟨rfl, hsl⟩ := forIn_pair (fun (a : Array ℕ) (b : Array Relation.Slot) _ =>
      a = b.map fun s => slotWord grid s.bit s.width % modulus) _ _ (by
    intro i s t c s' t' c₁ c₂ hI hf hg
    rd_simp at hf
    rd_simp at hg
    obtain ⟨bit, e1, hb, width, e2, hw, -, -, rfl, rfl⟩ := hf
    obtain ⟨bit', e1', hb', width', e2', hw', rfl, rfl⟩ := hg
    obtain ⟨rfl, rfl⟩ := det hb hb'
    obtain ⟨rfl, rfl⟩ := det hw hw'
    exact ⟨_, _, rfl, rfl, rfl, by rw [Array.map_push, hI]; rfl⟩) _ _ _ _ _ _ _ _
    (by rw [Array.emptyWithCapacity_eq]; exact Array.map_empty.symm) hloopS gslots
  obtain ⟨-, rfl⟩ := det hlab2 glab2
  obtain ⟨rfl, rfl⟩ := det hnc gnc
  obtain ⟨-, rfl⟩ := det hav1 gav1
  -- the coefficients
  obtain ⟨rfl, rfl⟩ := forIn_pair (fun (a b : Array ℕ) _ => a = b) _ _ (by
    intro i s t c s' t' c₁ c₂ hI hf hg
    rd_simp at hf
    rd_simp at hg
    obtain ⟨v, e1, hv, rfl, rfl⟩ := hf
    obtain ⟨v', e1', hv', rfl, rfl⟩ := hg
    obtain ⟨rfl, rfl⟩ := det hv hv'
    exact ⟨_, _, rfl, rfl, rfl, by rw [hI]⟩) _ _ _ _ _ _ _ _
    (by rw [Array.emptyWithCapacity_eq]) hcoef gcoef
  obtain ⟨-, rfl⟩ := available_ok.mp gav2
  -- the constants and the linear parts
  rw [range_size] at heq3 geq3
  obtain ⟨rfl, -, hconst, hlin⟩ := forIn_pair_range
    (fun k (s : ℕ × ℕ) (t : Array Relation.Equation) _ => t.size = k ∧
      s.1 = weighted ws (fun q => coeffs.getD q.constant 0) t ∧
      s.2 = weighted ws (fun q => Relation.termsNat coeffs sV q.linear % modulus) t) _ _ (by
    intro k s t c s' t' c₁ c₂ hI hf hg
    rd_simp at hf
    rd_simp at hg
    obtain ⟨a, e1, ha, constant, e2, hck, l, e3', hl, rfl, rfl⟩ := hf
    obtain ⟨a', e1', ha', ts, e2', hts, rfl, rfl⟩ := hg
    obtain ⟨rfl, rfl⟩ := det ha ha'
    obtain ⟨-, rfl, rfl⟩ := checked_ok.mp hck
    obtain ⟨rfl, rfl⟩ := linear_readTerms hl hts
    refine ⟨_, _, rfl, rfl, rfl, by rw [Array.size_push, hI.1], ?_, ?_⟩
    · rw [weighted_push, ← hI.2.1, hI.1, getBang_eq_getD]
    · rw [weighted_push, ← hI.2.2, hI.1, getBang_eq_getD]) nEqs 0 _ _ _ _ _ _ _
    ⟨by rw [Array.emptyWithCapacity_eq]; rfl,
      by rw [Array.emptyWithCapacity_eq, weighted_empty],
      by rw [Array.emptyWithCapacity_eq, weighted_empty]⟩ heq3 geq3
  obtain ⟨-, rfl⟩ := det htl gtl
  obtain ⟨-, rfl⟩ := available_ok.mp gav3
  -- the products
  obtain ⟨rfl, hgroups⟩ := forIn_pair (fun (st : Array Spec.PallasRun.Group × Spec.PallasRun.Group)
      (b : Array Relation.Product) _ => GroupsOf coeffs sV ws st b) _ _ (by
    intro i st t c s' t' c₁ c₂ hI hf hg
    rd_simp at hf
    rd_simp at hg
    obtain ⟨ix, e1, hix, d, e2, hd, hcond, hcases⟩ := hf
    obtain ⟨ix', e1', hix', d', e2', hd', _, e3, hav, factors, e4, gfac, k', e5, gk, rfl, rfl⟩ := hg
    obtain ⟨rfl, rfl⟩ := det hix hix'
    obtain ⟨rfl, rfl⟩ := det hd hd'
    obtain ⟨-, rfl⟩ := available_ok.mp hav
    have hd2 : 2 ≤ d := by
      rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hcond
      exact hcond.1.2
    rcases hcases with ⟨hne, ⟨hne0, row, f1, hloop, k, f2, hk, cf, f3, hck, rfl, rfl⟩ |
      ⟨he0, row, f1, hloop, k, f2, hk, cf, f3, hck, rfl, rfl⟩⟩ |
      ⟨heq, row, f1, hloop, k, f2, hk, cf, f3, hck, rfl, rfl⟩
    · obtain ⟨rfl, rfl, hsize, rfl, rfl⟩ := row_pair hloop hk hck gfac gk
      subst hsize
      refine ⟨_, _, rfl, rfl, rfl, ?_⟩
      have key := GroupsOf.push hI ⟨ix, factors, k⟩
        (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_two hd2))
      have h1 : st.2.degree ≠ factors.size := bne_iff_ne.mp hne
      have h2 : st.2.degree ≠ 0 := bne_iff_ne.mp hne0
      simp only [h1, h2, ↓reduceIte] at key
      rw [getBang_eq_getD]
      exact key
    · obtain ⟨rfl, rfl, hsize, rfl, rfl⟩ := row_pair hloop hk hck gfac gk
      subst hsize
      refine ⟨_, _, rfl, rfl, rfl, ?_⟩
      have key := GroupsOf.push hI ⟨ix, factors, k⟩
        (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_two hd2))
      have h1 : st.2.degree ≠ factors.size := bne_iff_ne.mp hne
      have h2 : st.2.degree = 0 := not_not.mp fun h => he0 (bne_iff_ne.mpr h)
      have h3 : (0 : ℕ) ≠ factors.size := h2 ▸ h1
      simp only [h2, h3, ↓reduceIte] at key
      rw [getBang_eq_getD]
      exact key
    · obtain ⟨rfl, rfl, hsize, rfl, rfl⟩ := row_pair hloop hk hck gfac gk
      subst hsize
      refine ⟨_, _, rfl, rfl, rfl, ?_⟩
      have key := GroupsOf.push hI ⟨ix, factors, k⟩
        (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_two hd2))
      have h1 : st.2.degree = factors.size := not_not.mp fun h => heq (bne_iff_ne.mpr h)
      simp only [h1, ↓reduceIte] at key
      rw [getBang_eq_getD, h1]
      exact key) _ _ _ _ _ _ _ _ (Or.inl ⟨by rw [Array.emptyWithCapacity_eq], rfl⟩) hprod gprod
  obtain ⟨-, rfl⟩ := available_ok.mp gav4
  -- the public cells
  have hpub : ∀ {st0 stf : ℕ} {cJ : Cursor},
      forIn (m := Read) (List.range' 0 [:nPublic].size) st0 (fun _ (s : ℕ) => do
        let i ← Spec.FieldRelation.readN 8
        let a ← Spec.FieldRelation.readN 4
        if (decide (i < nEqs) && decide (adv ≤ a) && decide (a < adv + nCols * rows)) = true then
          pure (ForInStep.yield (Spec.PallasRun.minus s (Spec.PallasRun.mul ws[i]!
            (cols[(a - adv) / rows]!.getD ((a - adv) % rows) 0))))
        else do
          Spec.FieldRelation.failRead "public contribution out of range"
          pure (ForInStep.yield (Spec.PallasRun.minus s (Spec.PallasRun.mul ws[i]!
            (cols[(a - adv) / rows]!.getD ((a - adv) % rows) 0))))) cI = .ok stf cJ →
      cJ = dM ∧ stf = constOf ws (cellNat cols adv rows) Pb st0 := by
    intro st0 stf cJ hloop
    exact forIn_pair (fun (s : ℕ) (t : Array Relation.PublicCell) _ =>
        s = constOf ws (cellNat cols adv rows) t st0) _ _ (by
      intro i s t c s' t' c₁ c₂ hI hf hg
      rd_simp at hf
      rd_simp at hg
      obtain ⟨a, e1, ha, b, e2, hb, -, rfl, rfl⟩ := hf
      obtain ⟨a', e1', ha', b', e2', hb', rfl, rfl⟩ := hg
      obtain ⟨rfl, rfl⟩ := det ha ha'
      obtain ⟨rfl, rfl⟩ := det hb hb'
      refine ⟨_, _, rfl, rfl, rfl, ?_⟩
      unfold constOf
      rw [Array.foldl_push, getBang_eq_getD, hI]
      rfl) _ _ _ _ _ _ _ _
      (by unfold constOf; rw [Array.emptyWithCapacity_eq, Array.foldl_empty]) hloop gpub
  rcases hfin with ⟨hne, c10, cJ, hloop, rfl, rfl⟩ | ⟨he, c10, cJ, hloop, rfl, rfl⟩
  · refine ⟨⟨(hpub hloop).1, hsl, ?_⟩, congrArg (· % modulus) hlin, cols, hcols, ?_⟩
    · rcases hgroups with ⟨-, hst⟩ | ⟨-, -, hg⟩
      · have h0 : st3.2.degree = 0 := by rw [hst]
        exact absurd h0 (bne_iff_ne.mp hne)
      · show (st3.1.push st3.2).toList = _
        rw [Array.toList_push]
        exact hg
    · exact (hpub hloop).2.trans (congrArg (constOf ws _ Pb <| · % modulus) hconst)
  · refine ⟨⟨(hpub hloop).1, hsl, ?_⟩, congrArg (· % modulus) hlin, cols, hcols, ?_⟩
    · rcases hgroups with ⟨hP, hst⟩ | ⟨hdeg, -, -⟩
      · show st3.1.toList = _
        rw [hst, hP]
        rfl
      · exact absurd (bne_iff_ne.mpr hdeg) he
    · exact (hpub hloop).2.trans (congrArg (constOf ws _ Pb <| · % modulus) hconst)

/-- **The prover of the specification and the storing reader, on the field section from one
cursor.** If `PallasRun.readGates` returns a batch and `Relation.readFields` returns a field
part from the same cursor, then they end at the same cursor, the slot values of the batch are
the packed words of the slots of the field part on the grid, reduced modulo the field, and
the groups of the batch are the groups of the runs of consecutive products of one number of
factors, in the order of the section (`groupOf`).

The constant and the linear part of the batch are not described here; `readGates_batch`
describes them. -/
theorem readGates_pair {shape x grid values : ByteArray} {ws : Array ℕ} {c : Cursor}
    {bat : Spec.PallasRun.Batch} {cS : Cursor} {f : Relation.FieldPart} {cM : Cursor}
    (hS : Spec.PallasRun.readGates shape x grid values ws c = .ok bat cS)
    (hM : Relation.readFields c = .ok f cM) :
    cS = cM ∧ bat.slots = f.slots.map (fun s => slotWord grid s.bit s.width % modulus) ∧
      bat.groups.toList =
        (f.products.toList.splitBy fun a b => a.factors.size == b.factors.size).map
          (groupOf f.coeffs bat.slots ws) :=
  (readGates_batch hS hM).1

/-! ## The optional section of a plain record -/

/-- **A record without bit products and selections has an optional section that leaves the
batch as it is.** If `PallasRun.readExtra` returns, and `Relation.readOptional` returns no bit
product and no selection from the same cursor, the batch is unchanged: its groups, its linear
part, its constant and its slot values. The prover of the specification rejects a block of
bit products with no entry, and a block of selections with no entry has no group. -/
theorem readExtra_batch_plain {bat bat' : Spec.PallasRun.Batch} {ws : Array ℕ} {mix : ℕ}
    {c cS cM : Cursor}
    (hS : Spec.PallasRun.readExtra bat ws mix c = .ok bat' cS)
    (hM : Relation.readOptional c = .ok (#[], #[]) cM) : bat' = bat := by
  unfold Spec.PallasRun.readExtra at hS
  unfold Relation.readOptional at hM
  obtain ⟨b, c1, hb, hS1⟩ := bind_ok.mp hS
  obtain ⟨b', c1', hb', hM1⟩ := bind_ok.mp hM
  clear hS hM
  obtain ⟨rfl, rfl⟩ := det hb hb'
  cases b with
  | true =>
    simp only [↓reduceIte] at hS1 hM1
    rd_simp at hS1
    rd_simp at hM1
    obtain ⟨n, c2, hn, _, c3, -, hcond, -⟩ := hS1
    obtain ⟨n', c2', hn', _, c3', hav, bp, c4, hloop, b2, c5, hb2, hrest⟩ := hM1
    obtain ⟨rfl, rfl⟩ := det hn hn'
    have hbp : bp = #[] := by
      rcases hrest with ⟨-, _, _, _, _, _, _, _, _, _, h, -⟩ | ⟨-, h, -⟩ <;>
        exact (Prod.mk.inj h).1
    have hsize := forIn_count (fun k (s : Array Relation.BitProduct) _ => s.size = k) _ (by
      intro k i s c s' c₁ hI hf
      rd_simp at hf
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl⟩ := hf
      exact ⟨_, rfl, by rw [Array.size_push, hI]⟩) _ 0 _ _ _ _ rfl hloop
    rw [hbp, List.length_range', range_size] at hsize
    rw [Bool.and_eq_true, decide_eq_true_eq] at hcond
    exact absurd hcond.1 (by rw [← Nat.zero_add n, ← hsize]; exact Nat.lt_irrefl _)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hS1 hM1
    obtain ⟨b2, c2, hb2, hS2⟩ := bind_ok.mp hS1
    obtain ⟨b2', c2', hb2', hM2⟩ := bind_ok.mp hM1
    clear hS1 hM1
    obtain ⟨rfl, rfl⟩ := det hb2 hb2'
    cases b2 with
    | true =>
      simp only [↓reduceIte] at hS2 hM2
      rd_simp at hS2
      rd_simp at hM2
      obtain ⟨count, c3, hcount, g', c4, hloopS, rfl, rfl⟩ := hS2
      obtain ⟨count', c3', hcount', _, c4', hav, sel, c5, hloop, hres, -⟩ := hM2
      obtain ⟨rfl, rfl⟩ := det hcount hcount'
      have hsel : sel = #[] := (Prod.mk.inj hres).2
      have hsize := forIn_count (fun k (s : Array Relation.Selection) _ => s.size = k) _ (by
        intro k i s c s' c₁ hI hf
        rd_simp at hf
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl⟩ := hf
        exact ⟨_, rfl, by rw [Array.size_push, hI]⟩) _ 0 _ _ _ _ rfl hloop
      rw [hsel, List.length_range', range_size] at hsize
      have hcount0 : count = 0 := by
        rw [← Nat.zero_add count, ← hsize]
        rfl
      subst hcount0
      rw [range_size, List.range'_zero, List.forIn_nil] at hloopS
      obtain ⟨rfl, -⟩ := pure_ok.mp hloopS
      rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hS2 hM2
      obtain ⟨rfl, rfl⟩ := pure_ok.mp hS2
      rfl

/-- **A record without bit products and selections has an optional section that adds no row
to the tables.** The groups of `readExtra_batch_plain`. -/
theorem readExtra_groups_plain {bat bat' : Spec.PallasRun.Batch} {ws : Array ℕ} {mix : ℕ}
    {c cS cM : Cursor}
    (hS : Spec.PallasRun.readExtra bat ws mix c = .ok bat' cS)
    (hM : Relation.readOptional c = .ok (#[], #[]) cM) : bat'.groups = bat.groups :=
  congrArg Spec.PallasRun.Batch.groups (readExtra_batch_plain hS hM)

/-! ## The entries -/

section Cast

variable {K : Type} [CommRing K] (hp : ((modulus : ℕ) : K) = 0)
include hp

/-- The product of the specification, cast to a ring in which its modulus is zero. -/
theorem mul_cast (a b : ℕ) : ((Spec.PallasRun.mul a b : ℕ) : K) = (a : K) * (b : K) := by
  unfold Spec.PallasRun.mul
  exact (cast_mod hp _).trans (Nat.cast_mul _ _)

/-- **An entry of the row of a product, cast to the ring, is the cast of the factor that the
evaluator computes** (`Relation.rowValue` at a product): the linear form of the factor, times
the coefficient and the weight for the last factor, and zero past the last factor. -/
theorem rowOf_cast (coeffs vals ws : Array ℕ) (P : Relation.Product) (j : ℕ) :
    (((rowOf coeffs vals ws P).getD j 0 : ℕ) : K) =
      (((if j + 1 = P.factors.size then coeffs.getD P.coeff 0 * ws.getD P.eq 0 else 1) *
        Relation.termsNat coeffs vals (P.factors.getD j #[]) : ℕ) : K) := by
  unfold rowOf
  have hfac : P.factors.getD j #[] = (P.factors[j]?).getD #[] :=
    Array.getD_eq_getD_getElem? ..
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_modify, Array.getElem?_map, hfac]
  cases hj : P.factors[j]? with
  | none =>
    have h0 : Relation.termsNat coeffs vals #[] = 0 := by
      unfold Relation.termsNat
      exact Array.foldl_empty
    simp only [Option.map_none, ite_self, Option.getD_none, h0, Nat.mul_zero]
  | some t =>
    have hlt : j < P.factors.size := (Array.getElem?_eq_some_iff.mp hj).1
    simp only [Option.map_some, Option.getD_some]
    by_cases h : j + 1 = P.factors.size
    · have h' : P.factors.size - 1 = j := by omega
      simp only [h, h', ↓reduceIte, Option.getD_some]
      rw [mul_cast hp, mul_cast hp, cast_mod hp, Nat.cast_mul, Nat.cast_mul]
    · have h' : ¬ P.factors.size - 1 = j := by omega
      simp only [h, h', ↓reduceIte, Option.getD_some, Nat.one_mul]
      exact cast_mod hp _

end Cast

/-- An entry of an empty row is zero. -/
theorem empty_entry (j : ℕ) : (#[] : Array ℕ).getD j 0 = 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_empty, Option.getD_none]

/-- An entry of the default group is zero. -/
theorem default_entry (i j : ℕ) :
    ((default : Spec.PallasRun.Group).rows.getD i #[]).getD j 0 = 0 := by
  have h : (default : Spec.PallasRun.Group).rows.getD i #[] = #[] := by
    show (#[] : Array (Array ℕ)).getD i #[] = #[]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_empty, Option.getD_none]
  rw [h, empty_entry]

/-- An entry of the groups of runs of products: the entry of the row of the product, and
zero where there is no run or no product. -/
theorem groups_entry (coeffs vals ws : Array ℕ) (runs : List (List Relation.Product))
    (groups : Array Spec.PallasRun.Group)
    (h : groups.toList = runs.map (groupOf coeffs vals ws)) (g i j : ℕ) :
    ((groups.getD g default).rows.getD i #[]).getD j 0 =
      ((((runs[g]?).bind (·[i]?)).map fun P => (rowOf coeffs vals ws P).getD j 0).getD 0) := by
  have hg : groups.getD g default = ((runs[g]?).map (groupOf coeffs vals ws)).getD default := by
    rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, h, List.getElem?_map]
  rw [hg]
  cases runs[g]? with
  | none =>
    simp only [Option.map_none, Option.getD_none, Option.bind_none]
    exact default_entry i j
  | some run =>
    simp only [Option.map_some, Option.getD_some, Option.bind_some]
    have hi : (groupOf coeffs vals ws run).rows.getD i #[] =
        ((run[i]?).map (rowOf coeffs vals ws)).getD #[] := by
      unfold groupOf
      rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map]
    rw [hi]
    cases run[i]? with
    | none =>
      simp only [Option.map_none, Option.getD_none]
      exact empty_entry j
    | some P => simp only [Option.map_some, Option.getD_some]

/-- A record with no bit product passes the test on the rows of the bit products. -/
theorem bitRowsOk_of_plain {R : Relation} (hplain : R.plain = true) : R.bitRowsOk = true := by
  unfold Relation.plain at hplain
  unfold Relation.bitRowsOk
  rw [(Bool.and_eq_true _ _).mp hplain |>.1]
  exact Bool.true_or _

/-! ## The theorem -/

/-- **The tables that the prover of the specification reads are the tables of the gate of
the products, for a record with no bit product and no selection.** Let `R` be the record that
`Spec.checkRelation` returns for the sections at a circuit, with no bit product and no
selection. If `PallasRun.readGates` and then `PallasRun.readExtra` return a batch on the
sections, at an instance, a grid, recorded slot values, weights `ws` and a mix, then entry `j`
of row `i` of group `g` of the batch is, in the Pallas base field, factor `j` of row `i` of
group `g` of `Gate.table` of `gateOf R` at the casts of the weights, on the slot integers of
the grid; it is zero where the batch has no such entry.

The indices are those of the batch: the groups are the runs of consecutive products of one
number of factors, in the order of the section, and the rows are the products of the run.
Nothing is assumed of the instance, of the grid or of the recorded slot values beyond what
the two readers check. It is a statement about the readers of the specification, not about
the Rust prover, and it says nothing of the linear part and of the constant of the batch. -/
theorem table_readGates_of_plain {c : Spec.Circuit} {s : Spec.Sections} {e : Spec.Expansion}
    {R : Relation} (hR : Spec.checkRelation c s e = .ok R) (hplain : R.plain = true)
    {shape x grid values : ByteArray} {ws : Array ℕ} {mix : ℕ} {bat bat' : Spec.PallasRun.Batch}
    (hG : Spec.FieldRelation.exact "Pallas gate tables" s.fields
      (Spec.PallasRun.readGates shape x grid values ws) = .ok bat)
    (hE : Spec.FieldRelation.exact "Pallas lookup tables" s.optional
      (Spec.PallasRun.readExtra bat ws mix) = .ok bat')
    (pub : ℕ → PallasBaseField) (g j i : ℕ) :
    (((((bat'.groups.getD g default).rows.getD i #[]).getD j 0 : ℕ) : PallasBaseField)) =
      (gateOf R pub (fun k => ((ws.getD k 0 : ℕ) : PallasBaseField))).table R.slots.size
        (fun t => ((((R.slots[t]?).map fun y => bitsVal (gridBits grid) y.bit y.width).getD 0 :
          ℕ) : PallasBaseField)) g j i := by
  obtain ⟨hparse, hwf⟩ := Spec.checkRelation_eq_ok.mp hR
  obtain ⟨f, hf, hopt, -, -, -, hslots, hcoeffs, -, hproducts, -⟩ := parse_fields hparse
  have hempty : R.bitProducts = #[] ∧ R.selections = #[] := by
    simpa only [Relation.plain, Bool.and_eq_true, Array.isEmpty_iff] using hplain
  rw [hempty.1, hempty.2] at hopt
  obtain ⟨cS, hS, -⟩ := exact_ok.mp hG
  obtain ⟨cM, hM, -⟩ := exact_ok.mp (exact_named named_readFields hf "Pallas gate tables")
  obtain ⟨-, hsl, hgr⟩ := readGates_pair hS hM
  obtain ⟨cS', hS', -⟩ := exact_ok.mp hE
  obtain ⟨cM', hM', -⟩ :=
    exact_ok.mp (exact_named named_readOptional hopt "Pallas lookup tables")
  rw [← gateOfExtra_of_plain hplain pub _ ((mix : ℕ) : PallasBaseField),
    table_gateOfExtra_rowValue cast_modulus hwf (bitRowsOk_of_plain hplain) pub ws mix grid g j i,
    gateRow_plain hplain, readExtra_groups_plain hS' hM', groups_entry _ _ _ _ _ hgr g i j]
  unfold row Relation.runs
  rw [hproducts]
  cases ((f.products.toList.splitBy fun a b => a.factors.size == b.factors.size)[g]?).bind
      (·[i]?) with
  | none => simp only [Option.map_none, Option.getD_none]
  | some P =>
    simp only [Option.map_some, Option.getD_some]
    rw [rowOf_cast cast_modulus, hsl, ← hslots, ← hcoeffs]
    unfold Relation.rowValue
    rw [Nat.cast_mul, Nat.cast_mul]
    refine congrArg (_ * ·) ?_
    rw [termsNat_cast R _ (fun t => (((R.slotValues grid).getD t 0 : ℕ) : PallasBaseField))
        (slotWords_cast R grid),
      termsNat_cast R _ (fun t => (((R.slotValues grid).getD t 0 : ℕ) : PallasBaseField))
        (fun t => by rw [getD_map_modulus, cast_mod cast_modulus])]

/-- **`ExtraTablesFromSpec` holds at every record with no bit product and no selection.** The
proposition is proved for these records and stays open for the others. The record of the
pinned key switch authorization key is of this kind (`hinoki-check relation` prints it); the
record of the join-split key is not.

The premises of `ExtraTablesFromSpec` on the four tests and on the field check are not used:
`Relation.bitRowsOk` holds for such a record, and the rows that the other three concern do
not exist. The statement is `table_readGates_of_plain` with the gate written as
`gateOfExtra`, which is `gateOf` for such a record (`gateOfExtra_of_plain`). -/
theorem extraTablesFromSpec_of_plain {c : Spec.Circuit} {s : Spec.Sections} {e : Spec.Expansion}
    {R : Relation} (hplain : R.plain = true) : ExtraTablesFromSpec c s e R := by
  intro hR _ _ _ _ shape x grid values ws mix bat bat' pub _ hG hE g j i
  rw [gateOfExtra_of_plain hplain]
  exact table_readGates_of_plain hR hplain hG hE pub g j i

end PQZcash.Hinoki.ZK.RelationModel
