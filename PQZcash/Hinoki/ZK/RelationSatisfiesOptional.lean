module

public import PQZcash.Hinoki.ZK.RelationSatisfiesField

@[expose] public section

/-!
# The optional section: the evaluating reader against the storing reader

`FieldRelation.readExtra` reads the optional section of a key and adds each bit product and
each selection row to the equation values as it goes. `Relation.readOptional` reads the same
bytes and stores the bit products and the selections in the record. This file runs the two
from one cursor (`readExtra_pair`): they end at the same cursor, and the equation values that
the first returns are congruent modulo the field, entry by entry, to the sums that
`Relation.extraSums` computes from what the second stored, on the same slot values.

The steps:

* `readSide_pair`: `FieldRelation.readSide` returns `FieldRelation.indicators` of the subset
  monomials (`Relation.sideNat`) of the slots that `Relation.readSide` stores.
* `selection_loop`: the two nested loops of `FieldRelation.readSelection` that skip a zero
  weight return the double sums that `Relation.selectionSum` computes without skipping.
* `congMod_addEquation`: `FieldRelation.addEquation` reduces modulo the field and
  `Relation.addAt` does not; the entries stay congruent.
* `readExtra_pair`: the two readers of the optional section.

## What is not here

* Nothing about the field section (`RelationSatisfiesField.lean`) or the final zero test;
  `RelationSatisfiesExtra.lean` puts them together.
* No converse: the evaluator accepting does not give the specification accepting. The
  specification also rejects an empty block, a selection equation pair with an odd or too
  large first index, and a slot index outside the slots; the record keeps none of that.
-/

namespace PQZcash.Hinoki.ZK.RelationModel

open PQZcash.Fields CompElliptic.Fields.Pasta Checks
open PQZcash.Hinoki.Spec (Relation)
open PQZcash.Hinoki.Spec.FieldRelation (Read Cursor modulus)
open PQZcash.Hinoki.ZK.ReadPair

/-! ## Arrays congruent modulo the field -/

/-- Two arrays of the same size whose entries are congruent modulo the field. The first is the
equation values of the specification, which are reduced at each step; the second is the sums
of the evaluator, which are not. -/
def CongMod (r a : Array ℕ) : Prop :=
  r.size = a.size ∧ ∀ i, r.getD i 0 % modulus = a.getD i 0 % modulus

/-- An array is congruent to itself. -/
theorem congMod_refl (a : Array ℕ) : CongMod a a := ⟨rfl, fun _ => rfl⟩

/-- **One step of the specification against one step of the evaluator.** `addEquation` adds
`d` at `i` and reduces; `Relation.addAt` adds `d` at `i`. The entries stay congruent, and
`addEquation` leaves the cursor. -/
theorem congMod_addEquation {r a : Array ℕ} {i d : ℕ} {c c' : Cursor} {r' : Array ℕ}
    (h : CongMod r a) (hadd : Spec.FieldRelation.addEquation r i d c = .ok r' c') :
    CongMod r' (Relation.addAt a i d) ∧ c = c' := by
  obtain ⟨-, rfl, rfl⟩ := addEquation_of_ok hadd
  refine ⟨⟨by rw [Array.size_modify, size_addAt, h.1], fun j => ?_⟩, rfl⟩
  unfold Relation.addAt
  rw [getD_modify, getD_modify, h.1]
  split
  · rw [Nat.mod_mod, Nat.add_mod, h.2 j, ← Nat.add_mod]
  · exact h.2 j

/-! ## One side of a selection row -/

/-- The subset monomials after an absent slot. -/
theorem sideNat_push_none (vals : Array ℕ) (side : Array (Option ℕ)) :
    Relation.sideNat vals (side.push none) = (Relation.sideNat vals side).push 0 := by
  unfold Relation.sideNat
  rw [Array.map_push]

/-- The subset monomials after a slot. -/
theorem sideNat_push_some (vals : Array ℕ) (side : Array (Option ℕ)) (i : ℕ) :
    Relation.sideNat vals (side.push (some i)) =
      (Relation.sideNat vals side).push (vals.getD i 0) := by
  unfold Relation.sideNat
  rw [Array.map_push]

/-- **The evaluating and the storing reader of one side.** From one cursor,
`FieldRelation.readSide` returns the indicators of the subset monomials of the slots that
`Relation.readSide` stores, and both end at the same cursor. -/
theorem readSide_pair {bits : ℕ} {slots : Array ℕ} {c : Cursor} {v : Array ℕ} {c₁ : Cursor}
    {side : Array (Option ℕ)} {c₂ : Cursor}
    (hS : Spec.FieldRelation.readSide bits slots c = .ok v c₁)
    (hM : Relation.readSide bits c = .ok side c₂) :
    c₁ = c₂ ∧ v = Spec.FieldRelation.indicators bits (Relation.sideNat slots side) := by
  unfold Spec.FieldRelation.readSide at hS
  unfold Relation.readSide at hM
  rd_simp at hS
  rd_simp at hM
  obtain ⟨sS, cS, hloopS, rfl, rfl⟩ := hS
  obtain ⟨sM, cM, hloopM, rfl, rfl⟩ := hM
  have := forIn_pair (fun (s : Array ℕ) (t : Array (Option ℕ)) _ =>
      s = Relation.sideNat slots t) _ _ ?_ _ _ _ _ _ _ _ _ ?_ hloopS hloopM
  · exact ⟨this.1, by rw [this.2]⟩
  · intro i s t c s' t' c₁ c₂ hI hf hg
    obtain ⟨tag, d1, htag, hf⟩ := bind_ok.mp hf
    obtain ⟨tag', d1', htag', hg⟩ := bind_ok.mp hg
    obtain ⟨rfl, rfl⟩ := det htag htag'
    rcases tag with _ | _ | n
    · rd_simp at hf
      rd_simp at hg
      obtain ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩ := hf
      obtain ⟨rfl, rfl⟩ := hg
      exact ⟨_, _, rfl, rfl, rfl, by rw [sideNat_push_none, hI]⟩
    · rd_simp at hf
      rd_simp at hg
      simp only [checked_ok] at hf
      obtain ⟨idx, d2, hidx, a, d3, ⟨-, rfl, rfl⟩, rfl, rfl⟩ := hf
      obtain ⟨idx', d2', hidx', rfl, rfl⟩ := hg
      obtain ⟨rfl, rfl⟩ := det hidx hidx'
      exact ⟨_, _, rfl, rfl, rfl, by rw [sideNat_push_some, hI]⟩
    · rd_simp at hf
  · unfold Relation.sideNat
    rw [Array.emptyWithCapacity_eq, Array.map_empty]

/-- **A loop over a range, with an invariant that knows the index.** If each step that
returns continues and takes `Inv k` to `Inv (k + 1)`, the loop over `List.range' a n` takes
`Inv a` to `Inv (a + n)`. -/
theorem forIn_range_inv {σ : Type} (Inv : ℕ → σ → Cursor → Prop)
    (f : ℕ → σ → Read (ForInStep σ))
    (step : ∀ k s c s' c₁, Inv k s c → f k s c = .ok s' c₁ →
      ∃ s'', s' = .yield s'' ∧ Inv (k + 1) s'' c₁) :
    ∀ (n a : ℕ) (s : σ) (c : Cursor) (sf : σ) (c₁ : Cursor),
      Inv a s c → forIn (List.range' a n) s f c = .ok sf c₁ → Inv (a + n) sf c₁
  | 0, a, s, c, sf, c₁, hI, hf => by
    rw [List.range'_zero, List.forIn_nil] at hf
    obtain ⟨rfl, rfl⟩ := pure_ok.mp hf
    exact hI
  | n + 1, a, s, c, sf, c₁, hI, hf => by
    rw [List.range'_succ, List.forIn_cons] at hf
    obtain ⟨s', c', hs', hf⟩ := bind_ok.mp hf
    obtain ⟨s'', rfl, hI'⟩ := step a s c s' c' hI hs'
    have := forIn_range_inv Inv f step n (a + 1) s'' c' sf c₁ hI' hf
    rw [Nat.add_assoc, Nat.add_comm 1 n] at this
    exact this


/-! ## The sums of a selection row -/

/-- The double sum of `T j h` over `j < n` and `h < 16`, as the two folds of
`Relation.selectionSum`. -/
def doubleSum (T : ℕ → ℕ → ℕ) (n : ℕ) : ℕ :=
  (List.range n).foldl (fun acc j => (List.range 16).foldl (fun acc h => acc + T j h) acc) 0

/-- The double sum over no index is zero. -/
theorem doubleSum_zero (T : ℕ → ℕ → ℕ) : doubleSum T 0 = 0 := by
  unfold doubleSum
  rw [List.range_zero, List.foldl_nil]

/-- The double sum over one more index. -/
theorem doubleSum_succ (T : ℕ → ℕ → ℕ) (n : ℕ) :
    doubleSum T (n + 1) = (List.range 16).foldl (fun acc h => acc + T n h) (doubleSum T n) := by
  unfold doubleSum
  rw [List.range_succ (n := n), List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Adding zeros changes nothing. -/
theorem foldl_add_zero {α : Type} (f : α → ℕ) (hf : ∀ a, f a = 0) : ∀ (l : List α) (s : ℕ),
    l.foldl (fun acc a => acc + f a) s = s
  | [], _ => rfl
  | a :: l, s => by rw [List.foldl_cons, hf a, Nat.add_zero, foldl_add_zero f hf l s]

/-- The first coordinate of a selection row is a double sum. -/
theorem selectionSum_zero (table low mid high : Array ℕ) :
    Relation.selectionSum table low mid high 0 =
      doubleSum (fun j h => low.getD (j % 8) 0 * mid.getD (j / 8) 0 % modulus * high.getD h 0 %
        modulus * table.getD (j * 32 + h) 0) 64 := by
  unfold Relation.selectionSum doubleSum
  simp only [Nat.add_zero]

/-- The second coordinate of a selection row is a double sum. -/
theorem selectionSum_sixteen (table low mid high : Array ℕ) :
    Relation.selectionSum table low mid high 16 =
      doubleSum (fun j h => low.getD (j % 8) 0 * mid.getD (j / 8) 0 % modulus * high.getD h 0 %
        modulus * table.getD (j * 32 + 16 + h) 0) 64 := by
  unfold Relation.selectionSum doubleSum
  rfl

/-- **The two nested loops of `FieldRelation.readSelection`.** The outer loop skips an index
`j` with weight `W j` zero, and the inner loop skips an index with `V j h` zero. When a zero
`W j` makes every `V j h` zero (`hV`), the two sums that the loops return are the double sums
of `V j h * A j h` and `V j h * B j h` over all indices, and the cursor is unchanged. -/
theorem selection_loop (W : ℕ → ℕ) (V A B : ℕ → ℕ → ℕ) (hV : ∀ j h, W j = 0 → V j h = 0) (n : ℕ)
    {c c' : Cursor} {xy : ℕ × ℕ}
    (hloop : forIn (List.range' 0 n) ((0, 0) : ℕ × ℕ) (fun j s =>
      if (W j != 0) = true then do
        let s' ← forIn (List.range' 0 16) (s.1, s.2) (fun h s =>
          if (V j h != 0) = true then
            pure (ForInStep.yield (s.1 + V j h * A j h, s.2 + V j h * B j h))
          else pure (ForInStep.yield (s.1, s.2)))
        pure (ForInStep.yield (s'.1, s'.2))
      else pure (ForInStep.yield (s.1, s.2)) : ℕ → ℕ × ℕ → Read (ForInStep (ℕ × ℕ))) c =
        .ok xy c') :
    c' = c ∧ xy.1 = doubleSum (fun j h => V j h * A j h) n ∧
      xy.2 = doubleSum (fun j h => V j h * B j h) n := by
  have := forIn_range_inv (fun j (st : ℕ × ℕ) d => d = c ∧
    st.1 = doubleSum (fun j h => V j h * A j h) j ∧
    st.2 = doubleSum (fun j h => V j h * B j h) j) _ ?_
    n 0 _ _ _ _ ⟨rfl, (doubleSum_zero _).symm, (doubleSum_zero _).symm⟩ hloop
  · rw [Nat.zero_add] at this
    exact this
  · intro j st d s' d₁ hI hstep
    obtain ⟨rfl, h1, h2⟩ := hI
    rd_simp at hstep
    rcases hstep with ⟨hw, s'', d₂, hin, rfl, rfl⟩ | ⟨hw, rfl, rfl⟩
    · have hinner := forIn_range_inv (fun h (u : ℕ × ℕ) e => e = d ∧
        u.1 = (List.range h).foldl (fun acc h => acc + V j h * A j h) st.1 ∧
        u.2 = (List.range h).foldl (fun acc h => acc + V j h * B j h) st.2) _ ?_ 16 0 _ _ _ _
        ⟨rfl, by rw [List.range_zero, List.foldl_nil], by rw [List.range_zero, List.foldl_nil]⟩
        hin
      · rw [Nat.zero_add] at hinner
        obtain ⟨rfl, e1, e2⟩ := hinner
        refine ⟨_, rfl, rfl, ?_, ?_⟩
        · rw [doubleSum_succ, ← h1]
          exact e1
        · rw [doubleSum_succ, ← h2]
          exact e2
      · intro k u e u' e₁ hI hstep
        obtain ⟨rfl, g1, g2⟩ := hI
        rd_simp at hstep
        rcases hstep with ⟨hv, rfl, rfl⟩ | ⟨hv, rfl, rfl⟩
        · refine ⟨_, rfl, rfl, ?_, ?_⟩
          · rw [List.range_succ (n := k), List.foldl_append, List.foldl_cons, List.foldl_nil,
              ← g1]
          · rw [List.range_succ (n := k), List.foldl_append, List.foldl_cons, List.foldl_nil,
              ← g2]
        · have hv0 : V j k = 0 := Decidable.of_not_not fun hne => hv (bne_iff_ne.mpr hne)
          refine ⟨_, rfl, rfl, ?_, ?_⟩
          · rw [List.range_succ (n := k), List.foldl_append, List.foldl_cons, List.foldl_nil,
              ← g1, hv0, Nat.zero_mul, Nat.add_zero]
          · rw [List.range_succ (n := k), List.foldl_append, List.foldl_cons, List.foldl_nil,
              ← g2, hv0, Nat.zero_mul, Nat.add_zero]
    · have hw0 : W j = 0 := Decidable.of_not_not fun hne => hw (bne_iff_ne.mpr hne)
      refine ⟨_, rfl, rfl, ?_, ?_⟩
      · rw [doubleSum_succ, ← h1,
          foldl_add_zero _ (fun h => by rw [hV j h hw0, Nat.zero_mul])]
      · rw [doubleSum_succ, ← h2,
          foldl_add_zero _ (fun h => by rw [hV j h hw0, Nat.zero_mul])]

/-! ## The optional section -/

/-- **The evaluating and the storing reader of the optional section.**
`FieldRelation.readExtra` is run on the equation values `eqs` and the slot values `slots`,
and `Relation.readOptional` from the same cursor returns the bit products `bp` and the
selections `sel`. Then they end at the same cursor, and the equation values returned are
congruent, entry by entry, to the sums of the evaluator on `bp`, `sel` and `slots`, started
from any array `a` congruent to `eqs`. The two folds of the conclusion are
`Relation.extraSums` for a record with these bit products and selections.

The code after the first block is the same in both branches of the first label; the proof
names it (`JS`, `JM`) and treats it once (`tail`). -/
theorem readExtra_pair {eqs slots : Array ℕ} {c : Cursor} {r : Array ℕ} {cS cM : Cursor}
    {bp : Array Relation.BitProduct} {sel : Array Relation.Selection} (a : Array ℕ)
    (ha : CongMod eqs a)
    (hS : Spec.FieldRelation.readExtra eqs slots c = .ok r cS)
    (hM : Relation.readOptional c = .ok (bp, sel) cM) :
    cS = cM ∧ CongMod r (sel.foldl (fun acc s => s.rows.foldl (Relation.addRow s.table slots) acc)
      (bp.foldl (fun acc b => Relation.addAt acc b.eq
        (slots.getD b.left 0 * slots.getD b.right 0 + modulus - slots.getD b.out 0)) a)) := by
  unfold Spec.FieldRelation.readExtra at hS
  unfold Relation.readOptional at hM
  obtain ⟨b, c1, hb, hS1⟩ := bind_ok.mp hS
  obtain ⟨b', c1', hb', hM1⟩ := bind_ok.mp hM
  clear hS hM
  obtain ⟨rfl, rfl⟩ := det hb hb'
  extract_lets jpS at hS1
  generalize hJS : (fun (__r : Unit) (result : Array ℕ) => (_ : Read (Array ℕ))) = JS at hS1
  generalize hJM : (fun (__r : Unit) (bitProducts : Array Relation.BitProduct) =>
    (_ : Read (Array Relation.BitProduct × Array Relation.Selection))) = JM at hM1
  have tail : ∀ (res : Array ℕ) (bp1 : Array Relation.BitProduct) (c2 : Cursor) (a1 : Array ℕ),
      CongMod res a1 → JS () res c2 = .ok r cS → JM () bp1 c2 = .ok (bp, sel) cM →
      cS = cM ∧ bp = bp1 ∧ CongMod r (sel.foldl
        (fun acc s => s.rows.foldl (Relation.addRow s.table slots) acc) a1) := by
    intro res bp1 c2 a1 hres hs hm
    subst hJS hJM
    dsimp only [jpS] at hs hm
    obtain ⟨b2, d1, hb2, hs⟩ := bind_ok.mp hs
    obtain ⟨b2', d1', hb2', hm⟩ := bind_ok.mp hm
    obtain ⟨rfl, rfl⟩ := det hb2 hb2'
    cases b2 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs hm
      obtain ⟨rfl, rfl⟩ := pure_ok.mp hs
      obtain ⟨hpair, rfl⟩ := pure_ok.mp hm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      exact ⟨rfl, rfl, hres⟩
    | true =>
      simp only [↓reduceIte] at hs hm
      rd_simp at hs
      rd_simp at hm
      obtain ⟨count, d2, hcount, hne, res', d3, hloop, rfl, rfl⟩ := hs
      obtain ⟨count', d2', hcount', _, d3', hav, sel', d4, hloop', hpair, rfl⟩ := hm
      obtain ⟨rfl, rfl⟩ := det hcount hcount'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      obtain ⟨-, rfl⟩ := available_ok.mp hav
      have := forIn_pair (fun (s : Array ℕ) (t : Array Relation.Selection) _ =>
        CongMod s (t.foldl (fun acc s => s.rows.foldl (Relation.addRow s.table slots) acc) a1))
        _ _ ?_ _ _ _ _ _ _ _ _ ?_ hloop hloop'
      · exact ⟨this.1, rfl, this.2⟩
      · intro i s t c s' t' c₁ c₂ hI hf hg
        rd_simp at hf
        obtain ⟨x, e1, hsel, rfl, rfl⟩ := hf
        unfold Spec.FieldRelation.readSelection at hsel
        rd_simp at hsel
        rd_simp at hg
        obtain ⟨nRows, e2, hn, _, e3, hav1, table, e4, htab, x', e5, hrows, rfl, rfl⟩ := hsel
        obtain ⟨nRows', e2', hn', _, e3', hav1', table', e4', htab', rows, e5', hrows', rfl, rfl⟩ :=
          hg
        obtain ⟨rfl, rfl⟩ := det hn hn'
        obtain ⟨-, rfl⟩ := det hav1 hav1'
        have htable := forIn_pair (fun (s t : Array ℕ) _ => s = t) _ _ ?_ _ _ _ _ _ _ _ _ ?_
          htab htab'
        · obtain ⟨rfl, rfl⟩ := htable
          have hrow := forIn_pair (fun (s : Array ℕ) (u : Array Relation.SelectionRow) _ =>
            CongMod s (u.foldl (Relation.addRow table slots)
              (t.foldl (fun acc s => s.rows.foldl (Relation.addRow s.table slots) acc) a1)))
            _ _ ?_ _ _ _ _ _ _ _ _ ?_ hrows hrows'
          · refine ⟨_, _, rfl, rfl, hrow.1, ?_⟩
            rw [Array.foldl_push]
            exact hrow.2
          · intro i s u c s' u' c₁ c₂ hI hf hg
            rd_simp at hf
            rd_simp at hg
            obtain ⟨i, f1, hi, hok, low, f2, hlow, mid, f3, hmid, high, f4, hhigh, xy, f5, hxy,
              res1, f6, hadd1, res2, f7, hadd2, rfl, rfl⟩ := hf
            obtain ⟨i', g1, hi', lowM, g2, hlowM, midM, g3, hmidM, highM, g4, hhighM, rfl, rfl⟩ :=
              hg
            obtain ⟨rfl, rfl⟩ := det hi hi'
            obtain ⟨rfl, rfl⟩ := readSide_pair hlow hlowM
            obtain ⟨rfl, rfl⟩ := readSide_pair hmid hmidM
            obtain ⟨rfl, rfl⟩ := readSide_pair hhigh hhighM
            simp only [Array.getElem!_eq_getD, Nat.default_eq_zero, range_size] at hxy
            obtain ⟨rfl, hx, hy⟩ := selection_loop
              (fun j => (Spec.FieldRelation.indicators 3 (Relation.sideNat slots lowM)).getD
                (j % 8) 0 * (Spec.FieldRelation.indicators 3
                  (Relation.sideNat slots midM)).getD (j / 8) 0 % modulus)
              (fun j h => (Spec.FieldRelation.indicators 3 (Relation.sideNat slots lowM)).getD
                (j % 8) 0 * (Spec.FieldRelation.indicators 3
                  (Relation.sideNat slots midM)).getD (j / 8) 0 % modulus *
                (Spec.FieldRelation.indicators 4 (Relation.sideNat slots highM)).getD h 0 %
                  modulus)
              (fun j h => table.getD (j * 32 + h) 0) (fun j h => table.getD (j * 32 + 16 + h) 0)
              (fun j h hw => by rw [hw, Nat.zero_mul, Nat.zero_mod]) 64 hxy
            rw [hx.trans (selectionSum_zero _ _ _ _).symm] at hadd1
            obtain ⟨hc1, rfl⟩ := congMod_addEquation hI hadd1
            rw [hy.trans (selectionSum_sixteen _ _ _ _).symm] at hadd2
            obtain ⟨hc2, rfl⟩ := congMod_addEquation hc1 hadd2
            refine ⟨_, _, rfl, rfl, rfl, ?_⟩
            rw [Array.foldl_push]
            exact hc2
          · rw [Array.emptyWithCapacity_eq]
            exact hI
        · intro i s t c s' t' c₁ c₂ hI hf hg
          rd_simp at hf
          rd_simp at hg
          obtain ⟨v, f1, hv, rfl, rfl⟩ := hf
          obtain ⟨v', f1', hv', rfl, rfl⟩ := hg
          obtain ⟨rfl, rfl⟩ := det hv hv'
          exact ⟨_, _, rfl, rfl, rfl, by rw [hI]⟩
        · rw [Array.emptyWithCapacity_eq]
      · exact hres
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hS1 hM1
    obtain ⟨h1, rfl, h3⟩ := tail eqs #[] c1 a ha hS1 hM1
    exact ⟨h1, h3⟩
  | true =>
    simp only [↓reduceIte] at hS1 hM1
    rd_simp at hS1
    rd_simp at hM1
    obtain ⟨count, c2, hcount, hne, _, c3, hav, res, c4, hloop, hS4⟩ := hS1
    obtain ⟨count', c2', hcount', _, c3', hav', bp1, c4', hloop', hM4⟩ := hM1
    obtain ⟨rfl, rfl⟩ := det hcount hcount'
    obtain ⟨-, rfl⟩ := det hav hav'
    have := forIn_pair (fun (s : Array ℕ) (t : Array Relation.BitProduct) _ =>
      CongMod s (t.foldl (fun acc b => Relation.addAt acc b.eq
        (slots.getD b.left 0 * slots.getD b.right 0 + modulus - slots.getD b.out 0)) a))
      _ _ ?_ _ _ _ _ _ _ _ _ ?_ hloop hloop'
    · obtain ⟨rfl, hInv⟩ := this
      obtain ⟨h1, rfl, h3⟩ := tail res bp1 c4 _ hInv hS4 hM4
      exact ⟨h1, h3⟩
    · intro i s t c s' t' c₁ c₂ hI hf hg
      rd_simp at hf
      rd_simp at hg
      simp only [checked_ok] at hf
      obtain ⟨i, d1, hi, o, d2, ho, out, d3, ⟨-, rfl, rfl⟩, l_, d4, hl, lv, d5, ⟨-, rfl, rfl⟩,
        r_, d6, hr, rv, d7, ⟨-, rfl, rfl⟩, res', d8, hadd, rfl, rfl⟩ := hf
      obtain ⟨i', e1, hi', o', e2, ho', l', e3, hl', r', e4, hr', rfl, rfl⟩ := hg
      obtain ⟨rfl, rfl⟩ := det hi hi'
      obtain ⟨rfl, rfl⟩ := det ho ho'
      obtain ⟨rfl, rfl⟩ := det hl hl'
      obtain ⟨rfl, rfl⟩ := det hr hr'
      obtain ⟨hc, rfl⟩ := congMod_addEquation hI hadd
      refine ⟨_, _, rfl, rfl, rfl, ?_⟩
      rw [Array.foldl_push]
      exact hc
    · exact ha

end PQZcash.Hinoki.ZK.RelationModel
