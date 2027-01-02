module

public import PQZcash.Hinoki.ZK.ReadPair
public import PQZcash.Hinoki.ZK.RelationEval

@[expose] public section

/-!
# The field check of the specification gives the equations of the record

`Spec.checkField` reads the field section of a key with parsers that evaluate the equations
on the grid as they read. `Spec.parse` reads the same section with parsers that store the
equations in a record `R`, and `Relation.evalField` evaluates the record. This file proves
that the first accepts only if the second does, for a record with no bit product and no
selection:

`evalField_of_checkField`: `parse s e = .ok R`, `R.plain = true` and
`checkField s.fields s.optional shape x grid values = .ok ()` give that the instance shape was
accepted and `R.evalField (R.publicCells shape x) grid = true`.

With `evalField_iff` this is `RelationModel.PallasHolds` (`RelationSatisfies.lean`).

## How

Both readers are run from the same cursor (`ReadPair.lean`).

* `linear_readTerms`: a linear form.
* `readFields_pair`: the field section. Loop by loop, the value that the specification has
  accumulated is tied to the stored part: the slot values are the slot words of the stored
  slots; an equation value, plus the public cells of the equation, is congruent to the sum of
  the constant, the linear part and the products of the stored equation.
* `slotWord_eq`: the slot word (bytes, shifted and masked) is the integer of the grid bits.
* `readShape_le`: the public cells are at most the modulus, which the public loop needs.
* `readExtra_plain`: a record with no bit product and no selection has an optional section
  that changes no equation value.
* `checkField_ok`: what an accepting `checkField` has checked.

The arithmetic is on integers modulo `FieldRelation.modulus`; the field is used only at the
end, to replace the slot values reduced modulo the field by the slot values themselves.

## What is not here

* Nothing for a record with bit products or selections (join-split): `evalField` leaves those
  out, and the optional section of the specification does not.
* Nothing about the binary half (`Binary.evaluate`): that is `RelationSatisfiesBinary.lean`.
* No converse: an accepting evaluator does not give an accepting `checkField` (the
  specification also checks the recorded slot values, the padding of the grid and ranges).
* No test of the record (`Relation.wf`) is assumed or proved.
-/

namespace PQZcash.Hinoki.ZK.RelationModel

open PQZcash.Fields CompElliptic.Fields.Pasta Checks
open PQZcash.Hinoki.Spec (Relation)
open PQZcash.Hinoki.Spec.FieldRelation (Read Cursor modulus)
open PQZcash.Hinoki.ZK.ReadPair

/-! ## Arrays of sums -/

/-- Entry `j` of an array after `modify` at `i`. -/
theorem getD_modify (a : Array ℕ) (i j : ℕ) (f : ℕ → ℕ) :
    (a.modify i f).getD j 0 = if i = j ∧ j < a.size then f (a.getD j 0) else a.getD j 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  by_cases h : i = j
  · by_cases hj : j < a.size
    · rw [Array.getElem?_eq_getElem hj]
      simp only [h, hj, and_self, ↓reduceIte, Option.map_some, Option.getD_some]
    · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hj)]
      simp only [h, hj, and_false, ↓reduceIte, Option.map_none, Option.getD_none]
  · simp only [h, false_and, ↓reduceIte]

/-- The sums of `Relation.fieldSums`, as a function of the tables. -/
def fieldSumsOf (coeffs : Array ℕ) (E : Array Relation.Equation) (P : Array Relation.Product)
    (vals : Array ℕ) : Array ℕ :=
  P.foldl (fun acc P => Relation.addAt acc P.eq (Relation.productNat coeffs vals P))
    (E.map fun e => coeffs.getD e.constant 0 + Relation.termsNat coeffs vals e.linear)

/-- The sums of `Relation.publicSums`, as a function of the tables. -/
def publicSumsOf (n : ℕ) (Pb : Array Relation.PublicCell) (pub : ℕ → ℕ) : Array ℕ :=
  Pb.foldl (fun acc c => Relation.addAt acc c.eq (pub c.cell)) (Array.replicate n 0)

/-- A fold of `addAt` keeps the size. -/
theorem size_foldl_addAt {α : Type} (ix val : α → ℕ) : ∀ (l : List α) (acc : Array ℕ),
    (l.foldl (fun acc a => Relation.addAt acc (ix a) (val a)) acc).size = acc.size
  | [], _ => rfl
  | a :: l, acc => by rw [List.foldl_cons, size_foldl_addAt ix val l, size_addAt]

/-- The sums have one entry for each equation. -/
theorem size_fieldSumsOf (coeffs : Array ℕ) (E : Array Relation.Equation)
    (P : Array Relation.Product) (vals : Array ℕ) :
    (fieldSumsOf coeffs E P vals).size = E.size := by
  unfold fieldSumsOf
  rw [← Array.foldl_toList, size_foldl_addAt, Array.size_map]

/-- The sums of the public cells have `n` entries. -/
theorem size_publicSumsOf (n : ℕ) (Pb : Array Relation.PublicCell) (pub : ℕ → ℕ) :
    (publicSumsOf n Pb pub).size = n := by
  unfold publicSumsOf
  rw [← Array.foldl_toList, size_foldl_addAt, Array.size_replicate]

/-- One more product adds its value at its equation. -/
theorem fieldSumsOf_push (coeffs : Array ℕ) (E : Array Relation.Equation)
    (P : Array Relation.Product) (Q : Relation.Product) (vals : Array ℕ) :
    fieldSumsOf coeffs E (P.push Q) vals =
      Relation.addAt (fieldSumsOf coeffs E P vals) Q.eq (Relation.productNat coeffs vals Q) := by
  unfold fieldSumsOf
  rw [Array.foldl_push]

/-- One more public cell adds its value at its equation. -/
theorem publicSumsOf_push (n : ℕ) (Pb : Array Relation.PublicCell) (q : Relation.PublicCell)
    (pub : ℕ → ℕ) :
    publicSumsOf n (Pb.push q) pub = Relation.addAt (publicSumsOf n Pb pub) q.eq (pub q.cell) := by
  unfold publicSumsOf
  rw [Array.foldl_push]

/-- One more term adds its coefficient times its slot value. -/
theorem termsNat_push (coeffs vals : Array ℕ) (ts : Array Relation.Term) (t : Relation.Term) :
    Relation.termsNat coeffs vals (ts.push t) =
      Relation.termsNat coeffs vals ts + coeffs.getD t.coeff 0 * vals.getD t.slot 0 := by
  unfold Relation.termsNat
  rw [Array.foldl_push]

/-- The linear form with no term is zero. -/
theorem termsNat_empty (coeffs vals : Array ℕ) (n : ℕ) :
    Relation.termsNat coeffs vals (Array.emptyWithCapacity n) = 0 := by
  unfold Relation.termsNat
  rw [Array.emptyWithCapacity_eq, Array.foldl_empty]

/-! ## Arithmetic modulo the field -/

/-- The step of the product loop, modulo `p`: adding `q * a` to a value congruent to `s`, with
`q` congruent to `F`, gives a value congruent to `s + a * F`. -/
theorem mod_step {p u s q F a : ℕ} (h1 : u % p = s % p) (h2 : q % p = F % p) :
    (u + q * a) % p % p = (s + a * F) % p := by
  rw [Nat.mod_mod, Nat.add_mod, h1, Nat.mul_mod, h2, ← Nat.mul_mod, ← Nat.add_mod, Nat.mul_comm]

/-- The step of the public loop, modulo `p`: the specification adds `p - x` to the equation and
the record adds `x` to the other side; the sum of the two sides is unchanged modulo `p`. It
needs `x ≤ p`. -/
theorem pub_step {p u n x : ℕ} (hx : x ≤ p) :
    ((u + (p - x)) % p + (n + x)) % p = (u + n) % p := by
  rw [Nat.mod_add_mod]
  have e : u + (p - x) + (n + x) = u + n + p := by omega
  rw [e, Nat.add_mod_right]

/-! ## A linear form -/

/-- **The evaluating and the storing reader of a linear form.** From one cursor,
`FieldRelation.linear` returns the value modulo the field of the terms that
`Relation.readTerms` returns, and both end at the same cursor. -/
theorem linear_readTerms {coeff slots : Array ℕ} {c : Cursor} {v : ℕ} {c₁ : Cursor}
    {ts : Array Relation.Term} {c₂ : Cursor}
    (h₁ : Spec.FieldRelation.linear coeff slots c = .ok v c₁)
    (h₂ : Relation.readTerms c = .ok ts c₂) :
    c₁ = c₂ ∧ v = Relation.termsNat coeff slots ts % modulus := by
  unfold Spec.FieldRelation.linear at h₁
  unfold Relation.readTerms at h₂
  rd_simp at h₁
  rd_simp at h₂
  obtain ⟨n, ca, hn, _, cb, hav, sum, cc, hloop, rfl, rfl⟩ := h₁
  obtain ⟨n', ca', hn', _, cb', hav', out, cc', hloop', rfl, rfl⟩ := h₂
  obtain ⟨rfl, rfl⟩ := det hn hn'
  obtain ⟨-, rfl⟩ := det hav hav'
  have := forIn_pair (fun (sum : ℕ) (out : Array Relation.Term) _ =>
      sum = Relation.termsNat coeff slots out) _ _ ?_ _ _ _ _ _ _ _ _ ?_ hloop hloop'
  · exact ⟨this.1, by rw [this.2]⟩
  · intro i s t c s' t' c₁ c₂ hI hf hg
    rd_simp at hf
    rd_simp at hg
    simp only [checked_ok] at hf
    obtain ⟨a, d1, ha, x, d2, ⟨hx1, hx2, rfl⟩, b, d3, hb, y, d4, ⟨hy1, hy2, rfl⟩, rfl, rfl⟩ := hf
    obtain ⟨a', e1, ha', b', e2, hb', rfl, rfl⟩ := hg
    obtain ⟨rfl, rfl⟩ := det ha ha'
    obtain ⟨rfl, rfl⟩ := det hb hb'
    refine ⟨_, _, rfl, rfl, rfl, ?_⟩
    rw [termsNat_push, hI, ← hx2, ← hy2]
  · exact (termsNat_empty coeff slots _).symm

/-- `addEquation` returns when the index is in the array, with the entry replaced. -/
theorem addEquation_of_ok {eqs : Array ℕ} {i delta : ℕ} {c c' : Cursor} {r : Array ℕ}
    (h : Spec.FieldRelation.addEquation eqs i delta c = .ok r c') :
    i < eqs.size ∧ eqs.modify i (fun value => (value + delta) % modulus) = r ∧ c = c' := by
  unfold Spec.FieldRelation.addEquation at h
  rd_simp at h
  obtain ⟨hlt, rfl, rfl⟩ := h
  exact ⟨by omega, rfl, rfl⟩

/-! ## The field section -/

/-- The public cell with address `c` in the columns `cols` that `FieldRelation.readShape`
returns: the entry that `FieldRelation.readFields` subtracts. -/
def cellOf (cols : Array (Array ℕ)) (advice rows c : ℕ) : ℕ :=
  (cols[(c - advice) / rows]!).getD ((c - advice) % rows) 0

/-- The integer that `FieldRelation.readSlots` reads for a slot of `width` bits from `bit`,
before it reduces modulo the field. -/
def slotWord (grid : ByteArray) (bit width : ℕ) : ℕ :=
  (Spec.FieldRelation.le grid (bit / 8) ((bit % 8 + width + 7) / 8) >>> (bit % 8)) % 2 ^ width

/-- With no product, the sums are the constants plus the linear parts. -/
theorem fieldSumsOf_empty (coeffs : Array ℕ) (E : Array Relation.Equation) (k : ℕ)
    (vals : Array ℕ) :
    fieldSumsOf coeffs E (Array.emptyWithCapacity k) vals =
      E.map fun e => coeffs.getD e.constant 0 + Relation.termsNat coeffs vals e.linear := by
  unfold fieldSumsOf
  rw [Array.emptyWithCapacity_eq, Array.foldl_empty]

/-- With no public cell, every sum of public cells is zero. -/
theorem getD_publicSumsOf_empty (n k : ℕ) (pub : ℕ → ℕ) (j : ℕ) :
    (publicSumsOf n (Array.emptyWithCapacity k) pub).getD j 0 = 0 := by
  unfold publicSumsOf
  rw [Array.emptyWithCapacity_eq, Array.foldl_empty, Array.getD_eq_getD_getElem?,
    Array.getElem?_replicate]
  split <;> rfl

/-- Reducing every entry modulo `m` does not change an entry modulo `m`. -/
theorem getD_map_mod {α : Type} (E : Array α) (F : α → ℕ) (m j : ℕ) :
    (E.map fun q => F q % m).getD j 0 % m = (E.map F).getD j 0 % m := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_map,
    Array.getElem?_map]
  cases E[j]? with
  | none => rfl
  | some q => exact Nat.mod_mod _ _

/-- The step of the factor loop, modulo `p`. -/
theorem mul_step {p s X T : ℕ} (h : s % p = X % p) : s * (T % p) % p % p = X * T % p := by
  rw [Nat.mod_mod, Nat.mul_mod, Nat.mod_mod, h, ← Nat.mul_mod]

/-- **The evaluating and the storing reader of the field section.** `FieldRelation.readFields`
and `Relation.readFields` are run from one cursor and both return. Then they end at the same
cursor, the instance shape was accepted, the slot values of the first are the slot words of
the slots of the second, and each equation value of the first, plus the public cells of the
equation, is congruent modulo the field to the sum of the constant, the linear part and the
products of the equation in the second. `hcell` is the bound on the public cells that
`readShape_le` proves. -/
theorem readFields_pair {shape x grid values : ByteArray} {c : Cursor} {eqs sS : Array ℕ}
    {cS : Cursor} {f : Relation.FieldPart} {cM : Cursor}
    (hcell : ∀ (cols : Array (Array ℕ)) n rows,
      Spec.FieldRelation.readShape shape x n rows = .ok cols →
      ∀ a b : ℕ, Array.getD (cols[a]!) b 0 ≤ modulus)
    (hS : Spec.FieldRelation.readFields shape x grid values c = .ok (eqs, sS) cS)
    (hM : Relation.readFields c = .ok f cM) :
    cS = cM ∧ ∃ cols, Spec.FieldRelation.readShape shape x f.columns f.rows = .ok cols ∧
      sS = f.slots.map (fun s => slotWord grid s.bit s.width % modulus) ∧
      eqs.size = f.equations.size ∧
      ∀ i, (eqs.getD i 0 +
          (publicSumsOf f.equations.size f.publics (cellOf cols f.advice f.rows)).getD i 0) %
            modulus =
        (fieldSumsOf f.coeffs f.equations f.products sS).getD i 0 % modulus := by
  unfold Spec.FieldRelation.readFields at hS
  obtain ⟨bits, c1, h1, hS⟩ := bind_ok.mp hS
  obtain ⟨rows, c2, h2, hS⟩ := bind_ok.mp hS
  obtain ⟨adv, c3, h3, hS⟩ := bind_ok.mp hS
  obtain ⟨nSlots, c4, h4, hS⟩ := bind_ok.mp hS
  obtain ⟨nEqs, c5, h5, hS⟩ := bind_ok.mp hS
  obtain ⟨nProducts, c6, h6, hS⟩ := bind_ok.mp hS
  obtain ⟨nPublic, c7, h7, hS⟩ := bind_ok.mp hS
  obtain ⟨nCols, c8, h8, hS⟩ := bind_ok.mp hS
  split at hS
  · obtain ⟨_, _, hfail, _⟩ := bind_ok.mp hS
    exact (failRead_ok.mp hfail).elim
  split at hS
  swap
  · obtain ⟨_, _, hfail, _⟩ := bind_ok.mp hS
    exact (throw_ok.mp hfail).elim
  rename_i cols hcols
  rd_simp at hS
  obtain ⟨_, _, ⟨rfl, rfl⟩, _, cA, hlab, sS', cB, hslots, _, cC, hlab2, nCoeff, cD, hnc, _, cE,
    hav1, coeffs, cF, hcoef, _, cG, hav2, e3, cH, heq3, _, cI, htl, _, cJ, hav3, e4, cK, hprod,
    _, cL, hav4, e5, cM', hpub, hres, rfl⟩ := hS
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hres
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
  obtain ⟨-, rfl⟩ := det hav2 gav2
  -- the constants and the linear parts
  obtain ⟨rfl, he3⟩ := forIn_pair (fun (a : Array ℕ) (b : Array Relation.Equation) _ =>
      a = b.map fun q =>
        (coeffs.getD q.constant 0 + Relation.termsNat coeffs sV q.linear) % modulus) _ _ (by
    intro i s t c s' t' c₁ c₂ hI hf hg
    rd_simp at hf
    rd_simp at hg
    obtain ⟨a, e1, ha, constant, e2, hck, l, e3', hl, rfl, rfl⟩ := hf
    obtain ⟨a', e1', ha', ts, e2', hts, rfl, rfl⟩ := hg
    obtain ⟨rfl, rfl⟩ := det ha ha'
    obtain ⟨-, rfl, rfl⟩ := checked_ok.mp hck
    obtain ⟨rfl, rfl⟩ := linear_readTerms hl hts
    exact ⟨_, _, rfl, rfl, rfl, by rw [Array.map_push, hI, Nat.add_mod_mod]⟩) _ _ _ _ _ _ _ _
    (by rw [Array.emptyWithCapacity_eq]; exact Array.map_empty.symm) heq3 geq3
  obtain ⟨-, rfl⟩ := det htl gtl
  obtain ⟨-, rfl⟩ := det hav3 gav3
  -- the products
  obtain ⟨rfl, he4⟩ := forIn_pair (fun (a : Array ℕ) (b : Array Relation.Product) _ =>
      a.size = E.size ∧ ∀ j, a.getD j 0 % modulus =
        (fieldSumsOf coeffs E b sV).getD j 0 % modulus) _ _ (by
    intro i s t c s' t' c₁ c₂ hI hf hg
    rd_simp at hf
    rd_simp at hg
    obtain ⟨ix, e1, hix, degree, e2, hdeg, _, e3', hav, q, e4', hq, a, e5', ha, av, e6, hck,
      r, e7, hadd, rfl, rfl⟩ := hf
    obtain ⟨ix', e1', hix', degree', e2', hdeg', _, e3'', hav', factors, e4'', hfac, a',
      e5'', ha', rfl, rfl⟩ := hg
    obtain ⟨rfl, rfl⟩ := det hix hix'
    obtain ⟨rfl, rfl⟩ := det hdeg hdeg'
    obtain ⟨-, rfl⟩ := det hav hav'
    obtain ⟨rfl, hqF⟩ := forIn_pair (fun (q : ℕ) (F : Array (Array Relation.Term)) _ =>
        q % modulus =
          F.foldl (fun acc f => acc * Relation.termsNat coeffs sV f) 1 % modulus) _ _ (by
      intro i s t c s' t' c₁ c₂ hI hf hg
      rd_simp at hf
      rd_simp at hg
      obtain ⟨l, f1, hl, rfl, rfl⟩ := hf
      obtain ⟨ts, f1', hts, rfl, rfl⟩ := hg
      obtain ⟨rfl, rfl⟩ := linear_readTerms hl hts
      exact ⟨_, _, rfl, rfl, rfl, by rw [Array.foldl_push]; exact mul_step hI⟩) _ _ _ _ _ _ _ _
      (by rw [Array.emptyWithCapacity_eq, Array.foldl_empty]) hq hfac
    obtain ⟨rfl, rfl⟩ := det ha ha'
    obtain ⟨-, rfl, rfl⟩ := checked_ok.mp hck
    obtain ⟨hlt, rfl, rfl⟩ := addEquation_of_ok hadd
    refine ⟨_, _, rfl, rfl, rfl, ?_, fun j => ?_⟩
    · rw [Array.size_modify]
      exact hI.1
    · rw [fieldSumsOf_push]
      unfold Relation.addAt
      rw [getD_modify, getD_modify, size_fieldSumsOf, hI.1]
      split
      · exact mod_step (hI.2 j) hqF
      · exact hI.2 j) _ _ _ _ _ _ _ _
    ⟨by rw [he3, Array.size_map], fun j => by
      rw [he3, fieldSumsOf_empty]
      exact getD_map_mod E _ modulus j⟩ hprod gprod
  obtain ⟨-, rfl⟩ := det hav4 gav4
  -- the public cells
  obtain ⟨rfl, he5⟩ := forIn_pair (fun (a : Array ℕ) (b : Array Relation.PublicCell) _ =>
      a.size = E.size ∧ ∀ j, (a.getD j 0 +
          (publicSumsOf E.size b (cellOf cols adv rows)).getD j 0) % modulus =
        (fieldSumsOf coeffs E P sV).getD j 0 % modulus) _ _ (by
    intro i s t c s' t' c₁ c₂ hI hf hg
    rd_simp at hf
    rd_simp at hg
    obtain ⟨ix, e1, hix, cell, e2, hcl, -, r, e3', hadd, rfl, rfl⟩ := hf
    obtain ⟨ix', e1', hix', cell', e2', hcl', rfl, rfl⟩ := hg
    obtain ⟨rfl, rfl⟩ := det hix hix'
    obtain ⟨rfl, rfl⟩ := det hcl hcl'
    obtain ⟨hlt, rfl, rfl⟩ := addEquation_of_ok hadd
    refine ⟨_, _, rfl, rfl, rfl, ?_, fun j => ?_⟩
    · rw [Array.size_modify]
      exact hI.1
    · rw [publicSumsOf_push]
      unfold Relation.addAt
      rw [getD_modify, getD_modify, size_publicSumsOf, hI.1]
      split
      · exact (pub_step (hcell _ _ _ hcols _ _)).trans (hI.2 j)
      · exact hI.2 j) _ _ _ _ _ _ _ _
    ⟨he4.1, fun j => by
      rw [getD_publicSumsOf_empty, Nat.add_zero]
      exact he4.2 j⟩ hpub gpub
  exact ⟨rfl, cols, hcols, hsl, he5.1, he5.2⟩

/-! ## The optional section -/

/-- **A record without bit products and selections has an optional section that adds
nothing.** If `FieldRelation.readExtra` returns, and `Relation.readOptional` returns no bit
product and no selection from the same cursor, the equation values are unchanged. The
specification rejects an optional block with no entry, so an accepted block would have given
the record at least one. -/
theorem readExtra_plain {eqs slots : Array ℕ} {c : Cursor} {r : Array ℕ} {cS cM : Cursor}
    (hS : Spec.FieldRelation.readExtra eqs slots c = .ok r cS)
    (hM : Relation.readOptional c = .ok (#[], #[]) cM) : r = eqs ∧ cS = cM := by
  unfold Spec.FieldRelation.readExtra at hS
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
    obtain ⟨count, c2, hcount, hne, -⟩ := hS1
    obtain ⟨count', c2', hcount', _, c3, hav, bp, c4, hloop, b2, c5, hb2, hrest⟩ := hM1
    obtain ⟨rfl, rfl⟩ := det hcount hcount'
    have hbp : bp = #[] := by
      rcases hrest with ⟨-, _, _, _, _, _, _, _, _, _, h, -⟩ | ⟨-, h, -⟩ <;>
        exact (Prod.mk.inj h).1
    have hsize := forIn_count (fun k (s : Array Relation.BitProduct) _ => s.size = k) _ (by
      intro k i s c s' c₁ hI hf
      rd_simp at hf
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl⟩ := hf
      exact ⟨_, rfl, by rw [Array.size_push, hI]⟩) _ 0 _ _ _ _ rfl hloop
    rw [hbp, List.length_range', range_size] at hsize
    exact absurd (by simpa using hsize.symm) hne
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
      obtain ⟨count, c3, hcount, hne, -⟩ := hS2
      obtain ⟨count', c3', hcount', _, c4, hav, sel, c5, hloop, hres, -⟩ := hM2
      obtain ⟨rfl, rfl⟩ := det hcount hcount'
      have hsel : sel = #[] := (Prod.mk.inj hres).2
      have hsize := forIn_count (fun k (s : Array Relation.Selection) _ => s.size = k) _ (by
        intro k i s c s' c₁ hI hf
        rd_simp at hf
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl⟩ := hf
        exact ⟨_, rfl, by rw [Array.size_push, hI]⟩) _ 0 _ _ _ _ rfl hloop
      rw [hsel, List.length_range', range_size] at hsize
      exact absurd (by simpa using hsize.symm) hne
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hS2 hM2
      obtain ⟨rfl, rfl⟩ := pure_ok.mp hS2
      obtain ⟨-, rfl⟩ := pure_ok.mp hM2
      exact ⟨rfl, rfl⟩

/-! ## The whole check -/

/-- What `checkField` has checked when it accepts: the field section was read to its end, the
optional section was read to its end, and every equation value is zero. -/
theorem checkField_ok {fields extra shape x grid values : ByteArray}
    (h : Spec.checkField fields extra shape x grid values = .ok ()) :
    ∃ eqs slots eqs',
      Spec.FieldRelation.exact "fields" fields
          (Spec.FieldRelation.readFields shape x grid values) = .ok (eqs, slots) ∧
        Spec.FieldRelation.exact "optional" extra
          (Spec.FieldRelation.readExtra eqs slots) = .ok eqs' ∧
        ∀ i < eqs'.size, eqs'.getD i 0 = 0 := by
  unfold Spec.checkField Spec.FieldRelation.check at h
  obtain ⟨⟨eqs, slots⟩, h1, h⟩ := except_bind_ok.mp h
  obtain ⟨eqs', h2, h⟩ := except_bind_ok.mp h
  refine ⟨eqs, slots, eqs', h1, h2, fun i hi => ?_⟩
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h
  obtain ⟨_, h, -⟩ := except_bind_ok.mp h
  refine except_forIn_all (fun i => eqs'.getD i 0 = 0) _ (fun i r r' hstep => ?_) _ _ _ h i ?_
  · split at hstep
    · exact absurd hstep (by simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw])
    · rename_i hz
      refine ⟨?_, PUnit.unit, (Except.ok.inj hstep).symm⟩
      have hz' : eqs'[i]! = 0 := by simpa using hz
      rw [Array.getElem!_eq_getD] at hz'
      exact hz'
  · show i ∈ List.range' 0 [:eqs'.size].size 1
    rw [range_size]
    exact List.mem_range'_1.mpr ⟨Nat.zero_le _, by omega⟩

/-! ## The integer of a slot -/

/-- `FieldRelation.le` as a fold over the byte positions. -/
theorem le_eq_foldl (b : ByteArray) (s n : ℕ) :
    Spec.FieldRelation.le b s n =
      (List.range' 0 n).foldl (fun x i => (x <<< 8) + b[s + (n - 1 - i)]!.toNat) 0 := by
  unfold Spec.FieldRelation.le
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', range_size]
  rw [List.forIn_pure_yield_eq_foldl]
  rfl

/-- The little-endian integer of `n + 1` bytes is its lowest byte plus `2 ^ 8` times the integer
of the `n` bytes after it. -/
theorem le_succ (b : ByteArray) (s n : ℕ) :
    Spec.FieldRelation.le b s (n + 1) =
      2 ^ 8 * Spec.FieldRelation.le b (s + 1) n + b[s]!.toNat := by
  rw [le_eq_foldl, le_eq_foldl, List.range'_1_concat, List.foldl_append, List.foldl_cons,
    List.foldl_nil, Nat.shiftLeft_eq, Nat.mul_comm]
  have e : s + (n + 1 - 1 - (0 + n)) = s := by omega
  rw [e]
  refine congrArg (fun t => 2 ^ 8 * t + b[s]!.toNat) (List.foldl_ext _ _ _ fun x i hi => ?_)
  have hi' := (List.mem_range'_1.mp hi).2
  have e2 : s + (n + 1 - 1 - i) = s + 1 + (n - 1 - i) := by omega
  rw [e2]

/-- Bit `k` of the little-endian integer of `n` bytes from byte `s` is bit `k % 8` of byte
`s + k / 8`, and is not set from bit `8 * n` on. -/
theorem testBit_le (b : ByteArray) : ∀ (n s k : ℕ),
    (Spec.FieldRelation.le b s n).testBit k =
      (decide (k < 8 * n) && b[s + k / 8]!.toNat.testBit (k % 8))
  | 0, s, k => by
    rw [le_eq_foldl]
    show (0 : ℕ).testBit k = _
    rw [Nat.zero_testBit]
    simp
  | n + 1, s, k => by
    rw [le_succ, Nat.testBit_two_pow_mul_add _ (UInt8.toNat_lt _), testBit_le b n]
    by_cases hk : k < 8
    · have e1 : s + k / 8 = s := by omega
      have e2 : k % 8 = k := by omega
      have e3 : k < 8 * (n + 1) := by omega
      simp only [hk, ↓reduceIte, e1, e2, e3, decide_true, Bool.true_and]
    · have e1 : s + 1 + (k - 8) / 8 = s + k / 8 := by omega
      have e2 : (k - 8) % 8 = k % 8 := by omega
      have e3 : (k - 8 < 8 * n) = (k < 8 * (n + 1)) := by
        apply propext; omega
      simp only [hk, ↓reduceIte, e1, e2, e3]

/-- The bit that `SeparatedBindings.bitAt` extracts from a byte is the bit of its integer. -/
theorem byte_bit (x : UInt8) (k : ℕ) (hk : k < 8) :
    ((x >>> k.toUInt8) &&& 1 == 1) = x.toNat.testBit k := by
  have hk' : k.toUInt8.toNat % 8 = k := by
    have := @UInt8.toNat_ofNat' k
    change k.toUInt8.toNat = k % 2 ^ 8 at this
    omega
  have h1 : ((x >>> k.toUInt8) &&& 1).toNat = x.toNat / 2 ^ k % 2 := by
    rw [UInt8.toNat_and, UInt8.toNat_shiftRight, hk', Nat.shiftRight_eq_div_pow]
    exact Nat.and_one_is_mod _
  rw [Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : x.toNat / 2 ^ k % 2 = 1
  · have : (x >>> k.toUInt8) &&& 1 = 1 := UInt8.toNat_inj.mp (h1.trans h)
    simp only [this, h, beq_self_eq_true, decide_true]
  · have : ¬ ((x >>> k.toUInt8) &&& 1 = 1) := fun e => h (by rw [← h1, e]; rfl)
    simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq, this, not_false_eq_true]

/-- Bit `a` of a packed grid is bit `a % 8` of the integer of byte `a / 8`. -/
theorem gridBit_eq_testBit (grid : ByteArray) (a : ℕ) :
    Relation.gridBit grid a = grid[a / 8]!.toNat.testBit (a % 8) := by
  unfold Relation.gridBit Spec.SeparatedBindings.bitAt
  exact byte_bit _ _ (Nat.mod_lt _ (by omega))

/-- Bit `j` of the integer of the `w` grid bits from `a` is grid bit `a + j`, and is not set
from bit `w` on. -/
theorem testBit_bitsNat (grid : ByteArray) : ∀ (w a j : ℕ),
    (Relation.bitsNat grid a w).testBit j = (decide (j < w) && Relation.gridBit grid (a + j))
  | 0, a, j => by
    show (0 : ℕ).testBit j = _
    rw [Nat.zero_testBit]
    simp
  | w + 1, a, j => by
    have e : Relation.bitsNat grid a (w + 1) =
        2 ^ 1 * Relation.bitsNat grid (a + 1) w + (if Relation.gridBit grid a then 1 else 0) := by
      show _ + 2 * _ = _
      omega
    have hlt : (if Relation.gridBit grid a then 1 else 0) < 2 ^ 1 := by split <;> omega
    rw [e, Nat.testBit_two_pow_mul_add _ hlt, testBit_bitsNat grid w]
    by_cases hj : j < 1
    · have j0 : j = 0 := by omega
      subst j0
      cases Relation.gridBit grid a <;> simp
    · have e1 : a + 1 + (j - 1) = a + j := by omega
      have e3 : (j - 1 < w) = (j < w + 1) := by
        apply propext; omega
      simp only [hj, ↓reduceIte, e1, e3]

/-- **The integer that the specification reads for a slot is the integer of its grid bits.**
`FieldRelation.readSlots` reads whole bytes, shifts and masks; the evaluator sums single bits
(`Relation.bitsNat`). The two are equal for every grid, bit and width, also when the bytes
read lie outside the grid (both then read zero bytes). -/
theorem slotWord_eq (grid : ByteArray) (bit width : ℕ) :
    slotWord grid bit width = Relation.bitsNat grid bit width := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  unfold slotWord
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, testBit_le, testBit_bitsNat,
    gridBit_eq_testBit]
  by_cases hj : j < width
  · have e1 : bit / 8 + (bit % 8 + j) / 8 = (bit + j) / 8 := by omega
    have e2 : (bit % 8 + j) % 8 = (bit + j) % 8 := by omega
    have e3 : bit % 8 + j < 8 * ((bit % 8 + width + 7) / 8) := by omega
    simp only [hj, e1, e2, e3, decide_true, Bool.true_and]
  · simp only [hj, decide_false, Bool.false_and]

/-! ## The public cells are canonical -/

/-- An entry of the empty array reads zero. -/
theorem getD_empty_le (m b : ℕ) : (#[] : Array ℕ).getD b 0 ≤ m := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_empty]
  exact Nat.zero_le _

/-- A bound on every entry is kept by pushing an entry with the bound. -/
theorem getD_push_le (cells : Array ℕ) (v m : ℕ) (hv : v ≤ m) (h : ∀ b, cells.getD b 0 ≤ m)
    (b : ℕ) : (cells.push v).getD b 0 ≤ m := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_push]
  split
  · exact hv
  · have := h b
    rw [Array.getD_eq_getD_getElem?] at this
    exact this

/-- A bound on every entry of every column is kept by pushing a column with the bound. -/
theorem getD_getElem!_push_le (cols : Array (Array ℕ)) (cells : Array ℕ) (m : ℕ)
    (hc : ∀ b, cells.getD b 0 ≤ m) (h : ∀ a b : ℕ, Array.getD (cols[a]!) b 0 ≤ m) (a b : ℕ) :
    Array.getD ((cols.push cells)[a]!) b 0 ≤ m := by
  have e : (cols.push cells)[a]! = if a = cols.size then cells else cols[a]! := by
    rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_push,
      Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]
    split <;> rfl
  rw [e]
  split
  · exact hc b
  · exact h a b

/-- **The public cells are canonical.** Every cell that `FieldRelation.readShape` returns is at
most the modulus (the reader rejects a cell from the modulus on), and an index outside the
columns reads zero. -/
theorem readShape_le {shape x : ByteArray} {n rows : ℕ} {cols : Array (Array ℕ)}
    (h : Spec.FieldRelation.readShape shape x n rows = .ok cols) (a b : ℕ) :
    Array.getD (cols[a]!) b 0 ≤ modulus := by
  unfold Spec.FieldRelation.readShape at h
  obtain ⟨c', h, -⟩ := exact_ok.mp h
  rd_simp at h
  obtain ⟨_, _, _, -, _, _, _, st, c2, hloop, -, rfl, -⟩ := h
  refine forIn_inv (fun (s : Array (Array ℕ) × ℕ) _ =>
      ∀ a b : ℕ, Array.getD (s.1[a]!) b 0 ≤ modulus) _ (fun i s c s' c₁ hI hf => ?_) _ _ _ _ _
    (fun a b => ?_) hloop a b
  · rd_simp at hf
    obtain ⟨k, d1, _, -, _, d2, _, -, st', d3, hin, rfl, rfl⟩ := hf
    refine ⟨_, rfl, getD_getElem!_push_le _ _ _ ?_ hI⟩
    refine forIn_inv (fun (s : ℕ × Array ℕ) _ => ∀ b, s.2.getD b 0 ≤ modulus) _
      (fun i s c s' c₁ hI hf => ?_) _ _ _ _ _ (fun b => ?_) hin
    · rd_simp at hf
      obtain ⟨tag, e1, _, width, e2, _, hlt, -, rfl, rfl⟩ := hf
      exact ⟨_, rfl, getD_push_le _ _ _ (by omega) hI⟩
    · exact getD_empty_le modulus b
  · show Array.getD ((#[] : Array (Array ℕ))[a]!) b 0 ≤ modulus
    have e : (#[] : Array (Array ℕ))[a]! = #[] := by
      rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_empty]
      rfl
    rw [e]
    exact getD_empty_le modulus b

/-! ## The record and the check -/

/-- The field part of a record that `parse` returns: the field section and the optional section
were read to their ends by the storing readers, and the record has their tables. -/
theorem parse_fields {s : Spec.Sections} {e : Spec.Expansion} {R : Relation}
    (hR : Spec.parse s e = .ok R) :
    ∃ f : Relation.FieldPart,
      Spec.FieldRelation.exact "fields" s.fields Relation.readFields = .ok f ∧
      Spec.FieldRelation.exact "optional" s.optional Relation.readOptional =
        .ok (R.bitProducts, R.selections) ∧
      R.rows = f.rows ∧ R.advice = f.advice ∧ R.columns = f.columns ∧ R.slots = f.slots ∧
      R.coeffs = f.coeffs ∧ R.equations = f.equations ∧ R.products = f.products ∧
      R.publics = f.publics := by
  unfold Spec.parse at hR
  obtain ⟨f, hf, hR⟩ := except_bind_ok.mp hR
  obtain ⟨⟨bp, sel⟩, hopt, hR⟩ := except_bind_ok.mp hR
  obtain ⟨p, -, hR⟩ := except_bind_ok.mp hR
  split at hR
  swap
  · obtain ⟨_, hthrow, -⟩ := except_bind_ok.mp hR
    cases hthrow
  dsimp +zetaHave only at hR
  split at hR
  swap
  · obtain ⟨_, hthrow, -⟩ := except_bind_ok.mp hR
    cases hthrow
  obtain ⟨blocks, -, hR⟩ := except_bind_ok.mp hR
  obtain ⟨derived, -, hR⟩ := except_bind_ok.mp hR
  obtain ⟨gates, -, hR⟩ := except_bind_ok.mp hR
  obtain ⟨additions, -, hR⟩ := except_bind_ok.mp hR
  obtain rfl := Except.ok.inj hR
  exact ⟨f, hf, hopt, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The slot values that the specification reads and the slot values of the evaluator are the
same elements of the field. -/
theorem slotWords_cast (R : Relation) (grid : ByteArray) (s : ℕ) :
    ((((R.slots.map fun y => slotWord grid y.bit y.width % modulus).getD s 0 : ℕ)) :
        PallasBaseField) = (((R.slotValues grid).getD s 0 : ℕ) : PallasBaseField) := by
  unfold Relation.slotValues
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_map,
    Array.getElem?_map]
  cases R.slots[s]? with
  | none => rfl
  | some y =>
    show ((slotWord grid y.bit y.width % modulus : ℕ) : PallasBaseField) =
      ((Relation.bitsNat grid y.bit y.width : ℕ) : PallasBaseField)
    rw [slotWord_eq, modulus_eq]
    exact ZMod.natCast_mod _ _

/-- **The field check of the specification gives the equations of the record.** `R` is the
record of the sections, it has no bit product and no selection, and `checkField` accepts the
instance `x`, the grid and the recorded slot values. Then the instance shape was accepted for
the columns and rows of `R`, and the evaluator of the equations accepts the grid with the
public cells of `x`. No test of the record (`Relation.wf`) is assumed.

NOT claimed: anything for a record with bit products or selections (join-split); the evaluator
does not evaluate those, and `checkField` does. -/
theorem evalField_of_checkField {s : Spec.Sections} {e : Spec.Expansion} {R : Relation}
    {shape x grid values : ByteArray}
    (hR : Spec.parse s e = .ok R) (hplain : R.plain = true)
    (h : Spec.checkField s.fields s.optional shape x grid values = .ok ()) :
    (∃ cols, Spec.FieldRelation.readShape shape x R.columns R.rows = .ok cols) ∧
      R.evalField (R.publicCells shape x) grid = true := by
  obtain ⟨f, hf, hopt, hrows, hadv, hcolumns, hslots, hcoeffs, hequations, hproducts,
    hpublics⟩ := parse_fields hR
  obtain ⟨eqs, sS, eqs', h1, h2, hzero⟩ := checkField_ok h
  obtain ⟨cS, hS, -⟩ := exact_ok.mp h1
  obtain ⟨cM, hM, -⟩ := exact_ok.mp hf
  obtain ⟨-, cols, hcols, hsl, hsize, hsum⟩ :=
    readFields_pair (fun _ _ _ h a b => readShape_le h a b) hS hM
  rw [← hrows, ← hcolumns] at hcols
  rw [← hslots] at hsl
  rw [← hrows, ← hadv, ← hcoeffs, ← hequations, ← hproducts, ← hpublics] at hsum
  rw [← hequations] at hsize
  obtain ⟨cS', hS', -⟩ := exact_ok.mp h2
  obtain ⟨cM', hM', -⟩ := exact_ok.mp hopt
  unfold Relation.plain at hplain
  rw [Bool.and_eq_true, Array.isEmpty_iff, Array.isEmpty_iff] at hplain
  rw [hplain.1, hplain.2] at hM'
  obtain ⟨rfl, -⟩ := readExtra_plain hS' hM'
  refine ⟨⟨cols, hcols⟩, ?_⟩
  have hpub : cellOf cols R.advice R.rows = R.publicCells shape x :=
    funext fun c => (Relation.publicCells_of_readShape hcols c).symm
  rw [hpub] at hsum
  unfold Relation.evalField
  rw [List.all_eq_true]
  intro i hi
  have hi' := List.mem_range.mp hi
  have hs := hsum i
  rw [hzero i (by rw [hsize]; exact hi'), Nat.zero_add] at hs
  have hcast := (fieldSums_cast R sS
      (fun s => (((R.slotValues grid).getD s 0 : ℕ) : PallasBaseField))
      (fun s => by rw [hsl]; exact slotWords_cast R grid s) hi').trans
    (fieldSums_cast R (R.slotValues grid) _ (fun _ => rfl) hi').symm
  have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
  rw [← modulus_eq] at hmod
  exact beq_iff_eq.mpr (hmod.symm.trans hs.symm)

end PQZcash.Hinoki.ZK.RelationModel
