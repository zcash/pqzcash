module

public import PQZcash.Hinoki.Soundness.Bridge.Equation
public import PQZcash.Hinoki.Soundness.ProductTree.Linear

@[expose] public section

/-!
# The bits of the leaves of the product trees

`Bitz.claim` gives a weight to the bit of each leaf that is linear in a bit, and the weight is
of a bit of the pads (`holds_claim_iff`). This file proves that the leaves are linear in bits
of the pads.

* `pads_of_padLeaves`: every leaf of the trees of `Bitz.trees` that is linear in a bit is
  linear in a bit of the pads, if that holds of the leaves of the five congruences
  (`PadLeaves`).
* `padLeaves_of_lengths`: the leaves of the five congruences are linear in bits of the pads, if
  there are no more folds, bridge columns, weights of rounds and weights of Pallas pads than
  the layout has pads for, and no more than three primes.

The tree of a fold has the leaves of the fold's mask, which are linear in the bits of the
fold's word of the pads (`bit_of_mem_maskLeaves`, `columnStart_le_endWord`). The trees of a
congruence have the leaves of the congruence (`mem_of_mem_layOut`). A leaf of a congruence is
linear in the bit of a term of its equation, or in a bit of the mask of its quotient
(`bit_of_mem_congruence`). The terms of the two equations are of bits of the pads
(`bits_pallasBridge`, `termsIn_fp64Equation`): the loops of `Bitz.pallasBridge`,
`Bitz.fp64Equation` and `CoordinateTerms.append` are followed as folds (`terms_pallasBridge`,
`terms_fp64Equation`, `append_eq`).

The loops are followed for the bits of the terms only. What the coefficients of the terms and
the targets of the equations are is not proved here.
-/

namespace PQZcash.Hinoki.Bitz.ProductTree

open PQZcash.Fields

local notation "Fq2" => BitWeights.Coordinates

/-- A leaf of the mask of an integer is linear in one of the bits of the mask. -/
theorem bit_of_mem_maskLeaves {mul : F128 → F128 → F128} {p : Powers}
    {unit start bits masked : ℕ} {factor : Factor}
    (h : factor ∈ maskLeaves mul p unit start bits masked) :
    ∃ i < bits, factor.bit = some (start + i) := by
  rw [maskLeaves, Array.mem_map] at h
  obtain ⟨i, hi, rfl⟩ := h
  exact ⟨i, Array.mem_range.mp hi, rfl⟩

/-- A leaf of a tree that a congruence is laid out in is a leaf of the congruence. -/
theorem mem_of_mem_layOut {rows width lane : ℕ} {factors : Array Factor} {tree : Tree}
    (htree : tree ∈ layOut rows width lane factors) {factor : Factor}
    (hfactor : factor ∈ tree.factors) : factor ∈ factors := by
  have hextract : ∀ i j, factor ∈ factors.extract i j → factor ∈ factors := by
    intro i j h
    rw [← Array.mem_toList_iff] at h ⊢
    rw [Array.toList_extract, List.extract] at h
    exact List.mem_of_mem_drop (List.mem_of_mem_take h)
  unfold layOut at htree
  rw [Array.mem_append] at htree
  rcases htree with htree | htree
  · split at htree
    · rw [Array.mem_singleton] at htree
      rw [htree] at hfactor
      exact hextract _ _ hfactor
    · exact absurd htree (by simp)
  · rw [Array.mem_singleton] at htree
    rw [htree] at hfactor
    exact hextract _ _ hfactor

/-- **The leaves of the congruences are linear in bits of the pads.** A leaf of one of the five
congruences is a constant, or it is linear in a bit that lies after the witness and before the
end of the pads. It is about the layout, the inputs and the messages, with no committed message
in it, and `padLeaves_of_lengths` proves it from the lengths of the inputs. -/
def PadLeaves (p : Powers) (layout : BitzLayout) (x : Inputs) (m : Messages) : Prop :=
  ∀ factors ∈ congruences p layout x m, ∀ factor ∈ factors, ∀ b,
    factor.bit = some b → layout.firstBit ≤ b ∧ b < layout.endWord * 128

/-- The words of the folds' pads end before the pads do. -/
theorem columnStart_le_endWord (layout : BitzLayout) :
    layout.firstBit + layout.activeColumns * 2 * 128 ≤ layout.endWord * 128 := by
  unfold BitzLayout.endWord BitzLayout.quotientStart BitzLayout.pallasStart
    BitzLayout.roundStart BitzLayout.columnStart BitzLayout.folds nextMultiple divCeil
  omega

/-- **Every leaf that is linear in a bit is linear in a bit of the pads**, if the leaves of the
congruences are. It is for folds of at most 128 bits, one for each word of the folds' pads. -/
theorem pads_of_padLeaves {p : Powers} {layout : BitzLayout} {x : Inputs} {m : Messages}
    (hfolds : m.folds.length = layout.activeColumns * 2) (hbits : layout.foldBits ≤ 128)
    (h : PadLeaves p layout x m) :
    ∀ tree ∈ trees (· * ·) p layout x m, ∀ factor ∈ tree.factors, ∀ b,
      factor.bit = some b → layout.firstBit ≤ b ∧ b < layout.endWord * 128 := by
  intro tree htree factor hfactor b hb
  rw [← Array.mem_toList_iff, trees_toList, List.mem_append] at htree
  rcases htree with htree | htree
  · obtain ⟨ai, hai, rfl⟩ := List.mem_map.mp htree
    obtain ⟨i, hi, hbit⟩ := bit_of_mem_maskLeaves hfactor
    rw [hbit, Option.some.injEq] at hb
    have hindex := List.snd_lt_of_mem_zipIdx hai
    have hend := columnStart_le_endWord layout
    omega
  · obtain ⟨ai, hai, hmem⟩ := List.mem_flatMap.mp htree
    exact h ai.1 (Array.mem_toList_iff.mp (List.fst_mem_of_mem_zipIdx hai)) factor
      (mem_of_mem_layOut (Array.mem_toList_iff.mp hmem) hfactor) b hb

/-! ## Folds -/

/-- A statement about the state of a fold and the number of its steps holds at the end, if it
holds at the start and each step keeps it. -/
theorem foldl_invariant {α β : Type*} (Q : ℕ → β → Prop) (g : β → α → β) (l : List α) (init : β)
    (hinit : Q 0 init) (hstep : ∀ i < l.length, ∀ b, ∀ a ∈ l, Q i b → Q (i + 1) (g b a)) :
    Q l.length (l.foldl g init) := by
  have hgeneral : ∀ (rest : List α) (k : ℕ) (b : β), (∀ a ∈ rest, a ∈ l) →
      k + rest.length = l.length → Q k b → Q l.length (rest.foldl g b) := by
    intro rest
    induction rest with
    | nil =>
      intro k b _ hk hb
      rw [List.length_nil, Nat.add_zero] at hk
      rw [List.foldl_nil, ← hk]
      exact hb
    | cons a rest ih =>
      intro k b hmem hk hb
      rw [List.length_cons] at hk
      rw [List.foldl_cons]
      exact ih (k + 1) (g b a) (fun c hc => hmem c (List.mem_cons_of_mem a hc)) (by omega)
        (hstep k (by omega) b a (hmem a List.mem_cons_self) hb)
  exact hgeneral l 0 init (fun _ h => h) (Nat.zero_add _) hinit

/-- The terms of the two coordinates are of bits with the property `P`. -/
def TermsIn (P : ℕ → Prop) (t : CoordinateTerms) : Prop :=
  (∀ term ∈ t.constant, P term.bit) ∧ ∀ term ∈ t.root, P term.bit

/-- **The state of the loop of `CoordinateTerms.append`**: the terms of the two coordinates, and
the weight of the next bit. -/
structure AppendState where
  /-- The terms of the first coordinate. -/
  constant : Array BitTerm
  /-- The terms of the second coordinate. -/
  root : Array BitTerm
  /-- The weight of the next bit. -/
  current : Fq2

/-- A step of the loop of `CoordinateTerms.append`, for the bit at `offset`. -/
def appendStep (bit complemented : ℕ) (st : AppendState) (offset : ℕ) : AppendState :=
  let zero : Fq2 := { constant := 0, root := 0 }
  let signed := if complemented.testBit offset then zero.sub st.current else st.current
  { constant :=
      if signed.constant.val ≠ 0 then
        st.constant.push { bit := bit + offset, coefficient := signed.constant.val }
      else st.constant,
    root :=
      if signed.root.val ≠ 0 then
        st.root.push { bit := bit + offset, coefficient := signed.root.val }
      else st.root,
    current := st.current.add st.current }

/-- The loop of `CoordinateTerms.append` is a fold. -/
theorem append_eq (t : CoordinateTerms) (bit width : ℕ) (weight : Fq2) (complemented : ℕ) :
    t.append bit width weight complemented
      = { constant := ((List.range' 0 width).foldl (appendStep bit complemented)
            { constant := t.constant, root := t.root, current := weight }).constant
          root := ((List.range' 0 width).foldl (appendStep bit complemented)
            { constant := t.constant, root := t.root, current := weight }).root } := by
  unfold CoordinateTerms.append
  simp only [Id.run]
  rw [forIn_range_image_eq_foldl (fun st : AppendState => (st.constant, st.root, st.current)) _
    ⟨_, _, _⟩ _ (appendStep bit complemented)]
  · rfl
  · intro offset st
    unfold appendStep
    dsimp only
    split <;> split <;> split <;> rfl

/-- Terms at bits with a property, with one more or not, are at bits with the property. -/
theorem bits_ite_push {P : ℕ → Prop} {terms : Array BitTerm} (h : ∀ term ∈ terms, P term.bit)
    (c : Prop) [Decidable c] (new : BitTerm) (hnew : P new.bit) :
    ∀ term ∈ (if c then terms.push new else terms), P term.bit := by
  split
  · intro term hterm
    rcases Array.mem_push.mp hterm with hterm | rfl
    · exact h term hterm
    · exact hnew
  · exact h

/-- A step of the loop of `CoordinateTerms.append` keeps the terms at bits with the property, if
its bit has it. -/
theorem termsIn_appendStep {P : ℕ → Prop} {bit complemented offset : ℕ}
    (hbit : P (bit + offset)) {st : AppendState}
    (h : (∀ term ∈ st.constant, P term.bit) ∧ ∀ term ∈ st.root, P term.bit) :
    (∀ term ∈ (appendStep bit complemented st offset).constant, P term.bit)
      ∧ ∀ term ∈ (appendStep bit complemented st offset).root, P term.bit :=
  ⟨bits_ite_push h.1 _ _ hbit, bits_ite_push h.2 _ _ hbit⟩

/-- **The terms that `CoordinateTerms.append` adds are of the bits that it is given.** -/
theorem termsIn_append {P : ℕ → Prop} {t : CoordinateTerms} (ht : TermsIn P t)
    (bit width : ℕ) (weight : Fq2) (complemented : ℕ)
    (hbits : ∀ offset < width, P (bit + offset)) :
    TermsIn P (t.append bit width weight complemented) := by
  rw [append_eq]
  have hfold := foldl_invariant
    (fun _ (st : AppendState) =>
      (∀ term ∈ st.constant, P term.bit) ∧ ∀ term ∈ st.root, P term.bit)
    (appendStep bit complemented) (List.range' 0 width)
    { constant := t.constant, root := t.root, current := weight } ht
    (fun _ _ st offset hoffset h => termsIn_appendStep (hbits offset (by
      have := List.mem_range'_1.mp hoffset
      omega)) h)
  exact hfold

/-! ## The equation of the terminal -/

/-- **The state of the loop of `fp64Equation` over the masked folds**: the target, the terms, and
the index of the fold. -/
structure FoldState where
  /-- The target. -/
  target : Fq2
  /-- The terms. -/
  terms : CoordinateTerms
  /-- The index of the fold. -/
  index : ℕ

/-- The body of the loop of `fp64Equation` over the masked folds. -/
def foldStep (layout : BitzLayout) (x : Inputs) (st : FoldState) (masked : ℕ) : FoldState :=
  let u : Fq2 := { constant := 0, root := 1 }
  let zero : Fq2 := { constant := 0, root := 0 }
  let column := x.columns.getD (st.index % layout.activeColumns) zero
  let weight := if st.index < layout.activeColumns then column else column.mul u
  { target := st.target.sub (weight.scale ((masked : ℕ) : Fields.Fp64.Fq)),
    terms := st.terms.append (layout.firstBit + 128 * st.index) layout.foldBits weight masked,
    index := st.index + 1 }

/-- The body of the loop of `fp64Equation` over the weights of the rounds. -/
def roundStep (layout : BitzLayout) (st : CoordinateTerms × ℕ) (weight : Fq2) :
    CoordinateTerms × ℕ :=
  let u : Fq2 := { constant := 0, root := 1 }
  ((st.1.append (layout.roundStart + 128 * st.2) 64 weight 0).append
      (layout.roundStart + 128 * st.2 + 64) 64 (weight.mul u) 0, st.2 + 1)

/-- The terms of `fp64Equation`, with its loops as folds. -/
theorem terms_fp64Equation (layout : BitzLayout) (x : Inputs) (folds : List ℕ) :
    (fp64Equation layout x folds).terms
      = ((x.bridgeWeights.zip x.announcedColumns).foldl (Bridge.bridgeStep layout)
          ((x.roundWeights.foldl (roundStep layout)
            ((folds.foldl (foldStep layout x)
              { target := x.terminal, terms := { constant := #[], root := #[] },
                index := 0 }).terms, 0)).1, 0)).1 := by
  unfold fp64Equation
  simp only [Id.run]
  rw [forIn_image_eq_foldl (fun st : FoldState => (st.target, st.terms, st.index)) _ ⟨_, _, _⟩ _
    (foldStep layout x)]
  · simp only [pure_bind]
    rw [forIn_eq_foldl (g := roundStep layout)]
    · simp only [pure_bind]
      rw [forIn_eq_foldl (g := Bridge.bridgeStep layout)]
      · rfl
      · intro _ _
        rfl
    · intro _ _
      rfl
  · intro _ _
    rfl

/-- **The terms of the terminal's equation are of bits of its pads**: of the word of a fold, of
the word of a round's coefficient, or of the pad of a bridge column. -/
theorem termsIn_fp64Equation {P : ℕ → Prop} (layout : BitzLayout) (x : Inputs) (folds : List ℕ)
    (hfold : ∀ index < folds.length, ∀ offset < layout.foldBits,
      P (layout.firstBit + 128 * index + offset))
    (hround : ∀ index < x.roundWeights.length, ∀ offset < 128,
      P (layout.roundStart + 128 * index + offset))
    (hcolumn : ∀ index < x.announcedColumns.length, ∀ offset < layout.columnBits,
      P (layout.columnStart + 64 * index + offset)) :
    TermsIn P (fp64Equation layout x folds).terms := by
  rw [terms_fp64Equation]
  have hfirst := foldl_invariant
    (fun i (st : FoldState) => st.index = i ∧ TermsIn P st.terms)
    (foldStep layout x) folds
    { target := x.terminal, terms := { constant := #[], root := #[] }, index := 0 }
    ⟨rfl, by simp [TermsIn]⟩
    (fun i hi st masked _ h => ⟨congrArg (· + 1) h.1,
      termsIn_append h.2 _ _ _ _ (fun offset hoffset => h.1 ▸ hfold i hi offset hoffset)⟩)
  have hsecond := foldl_invariant
    (fun i (st : CoordinateTerms × ℕ) => st.2 = i ∧ TermsIn P st.1)
    (roundStep layout) x.roundWeights
    ((folds.foldl (foldStep layout x)
      { target := x.terminal, terms := { constant := #[], root := #[] }, index := 0 }).terms, 0)
    ⟨rfl, hfirst.2⟩
    (fun i hi st weight _ h => ⟨congrArg (· + 1) h.1,
      termsIn_append
        (termsIn_append h.2 _ _ _ _ (fun offset hoffset =>
          h.1 ▸ hround i hi offset (by omega))) _ _ _ _
        (fun offset hoffset => by
          have hbit := hround i hi (64 + offset) (by omega)
          rw [← Nat.add_assoc] at hbit
          exact h.1 ▸ hbit)⟩)
  have hthird := foldl_invariant
    (fun i (st : CoordinateTerms × ℕ) => st.2 = i ∧ TermsIn P st.1)
    (Bridge.bridgeStep layout) (x.bridgeWeights.zip x.announcedColumns)
    ((x.roundWeights.foldl (roundStep layout)
      ((folds.foldl (foldStep layout x)
        { target := x.terminal, terms := { constant := #[], root := #[] },
          index := 0 }).terms, 0)).1, 0)
    ⟨rfl, hsecond.2⟩
    (fun i hi st pair _ h => ⟨congrArg (· + 1) h.1,
      termsIn_append h.2 _ _ _ _ (fun offset hoffset =>
        h.1 ▸ hcolumn i (by
          rw [List.length_zip] at hi
          omega) offset hoffset)⟩)
  exact hthird.2

/-! ## The Pallas bridge -/

/-- **The state of the loop of `pallasBridge` over the announced columns**: the terms, the
target, the weight of the column, and the index of the column. -/
structure BridgeColumnState where
  /-- The terms. -/
  terms : Array BitTerm
  /-- The target. -/
  target : ℕ
  /-- The weight of the column. -/
  weight : ℕ
  /-- The index of the column. -/
  index : ℕ

/-- The body of the loop of `pallasBridge` over the announced columns. -/
def bridgeColumnStep (layout : BitzLayout) (st : BridgeColumnState) (masked : ℕ) :
    BridgeColumnState :=
  { terms := ((List.range' 0 layout.columnBits).foldl
      (Bridge.columnStep (layout.columnStart + 64 * st.index) masked) (st.terms, st.weight)).1,
    target := (st.target + pallasModulus - st.weight * (masked % pallasModulus) % pallasModulus)
      % pallasModulus,
    weight := st.weight * 2 ^ 20 % pallasModulus, index := st.index + 1 }

/-- The body of the loop of `pallasBridge` over the weights of the Pallas pads. -/
def bridgePadStep (layout : BitzLayout) (st : Array BitTerm × ℕ) (padWeight : ℕ) :
    Array BitTerm × ℕ :=
  (if padWeight % pallasModulus ≠ 0 then
      ((List.range' 0 256).foldl (Bridge.padStep (layout.pallasStart + 256 * st.2))
        (st.1, (pallasModulus - padWeight % pallasModulus) % pallasModulus)).1
    else st.1,
    st.2 + 1)

/-- The terms of `pallasBridge`, with its loops as folds. -/
theorem terms_pallasBridge (layout : BitzLayout) (x : Inputs) :
    (pallasBridge layout x).terms
      = (x.pallasWeights.foldl (bridgePadStep layout)
          ((x.announcedColumns.foldl (bridgeColumnStep layout)
            { terms := #[], target := x.pallasTarget % pallasModulus, weight := 1,
              index := 0 }).terms, 0)).1 := by
  unfold pallasBridge
  simp only [Id.run]
  rw [forIn_image_eq_foldl
    (fun st : BridgeColumnState => (st.terms, st.target, st.weight, st.index)) _ ⟨_, _, _, _⟩ _
    (bridgeColumnStep layout)]
  · simp only [pure_bind]
    rw [forIn_eq_foldl (g := bridgePadStep layout)]
    · rfl
    · intro padWeight st
      unfold bridgePadStep
      split
      · rw [forIn_range_eq_foldl (g := Bridge.padStep (layout.pallasStart + 256 * st.2))]
        · rfl
        · intro _ _
          rfl
      · rfl
  · intro masked st
    rw [forIn_range_eq_foldl
      (g := Bridge.columnStep (layout.columnStart + 64 * st.index) masked)]
    · rfl
    · intro _ _
      rfl

/-- **The terms of the Pallas bridge are of bits of its pads**: of the pad of a bridge column,
or of a Pallas pad. -/
theorem bits_pallasBridge {P : ℕ → Prop} (layout : BitzLayout) (x : Inputs)
    (hcolumn : ∀ index < x.announcedColumns.length, ∀ j < layout.columnBits,
      P (layout.columnStart + 64 * index + j))
    (hpad : ∀ index < x.pallasWeights.length, ∀ j < 256,
      P (layout.pallasStart + 256 * index + j)) :
    ∀ term ∈ (pallasBridge layout x).terms, P term.bit := by
  rw [terms_pallasBridge]
  have hfirst := foldl_invariant
    (fun i (st : BridgeColumnState) => st.index = i ∧ ∀ term ∈ st.terms, P term.bit)
    (bridgeColumnStep layout) x.announcedColumns
    { terms := #[], target := x.pallasTarget % pallasModulus, weight := 1, index := 0 }
    ⟨rfl, by simp⟩
    (fun i hi st masked _ h => ⟨congrArg (· + 1) h.1,
      foldl_invariant (fun _ (inner : Array BitTerm × ℕ) => ∀ term ∈ inner.1, P term.bit)
        (Bridge.columnStep (layout.columnStart + 64 * st.index) masked)
        (List.range' 0 layout.columnBits) (st.terms, st.weight) h.2
        (fun _ _ inner j hj hinner term hterm => by
          rcases Array.mem_push.mp hterm with hterm | rfl
          · exact hinner term hterm
          · exact h.1 ▸ hcolumn i hi j (by
              have := List.mem_range'_1.mp hj
              omega))⟩)
  have hsecond := foldl_invariant
    (fun i (st : Array BitTerm × ℕ) => st.2 = i ∧ ∀ term ∈ st.1, P term.bit)
    (bridgePadStep layout) x.pallasWeights
    ((x.announcedColumns.foldl (bridgeColumnStep layout)
      { terms := #[], target := x.pallasTarget % pallasModulus, weight := 1,
        index := 0 }).terms, 0)
    ⟨rfl, hfirst.2⟩
    (fun i hi st padWeight _ h => ⟨congrArg (· + 1) h.1, by
      unfold bridgePadStep
      dsimp only
      split
      · exact foldl_invariant
          (fun _ (inner : Array BitTerm × ℕ) => ∀ term ∈ inner.1, P term.bit)
          (Bridge.padStep (layout.pallasStart + 256 * st.2)) (List.range' 0 256) _ h.2
          (fun _ _ inner j hj hinner term hterm => by
            rcases Array.mem_push.mp hterm with hterm | rfl
            · exact hinner term hterm
            · exact h.1 ▸ hpad i hi j (by
                have := List.mem_range'_1.mp hj
                omega))
      · exact h.2⟩)
  exact hsecond.2

/-! ## The congruences -/

/-- A leaf of a congruence that is linear in a bit is linear in the bit of a term, or in a bit
of the mask of the quotient. -/
theorem bit_of_mem_congruence {mul : F128 → F128 → F128} {p : Powers} {terms : Array BitTerm}
    {target modulus pad masked : ℕ} {P : ℕ → Prop} (hterms : ∀ term ∈ terms, P term.bit)
    (hpad : ∀ i < 24, P (pad + i)) {factor : Factor}
    (h : factor ∈ congruence mul p terms target modulus pad masked) {b : ℕ}
    (hb : factor.bit = some b) : P b := by
  unfold congruence at h
  rw [Array.mem_append, Array.mem_append] at h
  rcases h with (h | h) | h
  · rw [Array.mem_singleton] at h
    rw [h] at hb
    exact absurd hb (by simp [Factor.constant])
  · obtain ⟨term, hterm, rfl⟩ := Array.mem_map.mp h
    rw [Factor.ofBit, Option.some.injEq] at hb
    exact hb ▸ hterms term hterm
  · obtain ⟨i, hi, hbit⟩ := bit_of_mem_maskLeaves h
    rw [hbit, Option.some.injEq] at hb
    exact hb ▸ hpad i hi

/-- The pads of a layout in their order: the words of the folds, the pads of the bridge
columns, the words of the rounds, the Pallas pads, and the pads of the quotients. -/
theorem pads_order (layout : BitzLayout) :
    layout.columnStart = layout.firstBit + layout.activeColumns * 2 * 128
      ∧ layout.columnStart + 25 * 64 ≤ layout.roundStart
      ∧ layout.pallasStart = layout.roundStart + layout.grid.logBits * 2 * 128
      ∧ layout.quotientStart = layout.pallasStart + layout.pallas.words * 256
      ∧ layout.quotientStart + 6 * 64 ≤ layout.endWord * 128 := by
  refine ⟨rfl, ?_, rfl, rfl, ?_⟩
  · unfold BitzLayout.roundStart nextMultiple divCeil
    omega
  · unfold BitzLayout.endWord divCeil
    omega

/-- **The leaves of the congruences are linear in bits of the pads**, if there are no more
folds, bridge columns, weights of rounds and weights of Pallas pads than the layout has pads
for, and no more than three primes. -/
theorem padLeaves_of_lengths (p : Powers) {layout : BitzLayout} {x : Inputs} {m : Messages}
    (hfolds : m.folds.length ≤ layout.activeColumns * 2) (hfoldBits : layout.foldBits ≤ 128)
    (hcolumnBits : layout.columnBits ≤ 64) (hprimes : m.primes.length ≤ 3)
    (hcolumns : x.announcedColumns.length ≤ 25)
    (hrounds : x.roundWeights.length ≤ layout.grid.logBits * 2)
    (hpallas : x.pallasWeights.length ≤ layout.pallas.words) :
    PadLeaves p layout x m := by
  obtain ⟨hcolumn, hround, hpallasStart, hquotient, hend⟩ := pads_order layout
  have hbridge := bits_pallasBridge
    (P := fun b => layout.firstBit ≤ b ∧ b < layout.endWord * 128) layout x
    (fun index hindex j hj => by constructor <;> omega)
    (fun index hindex j hj => by constructor <;> omega)
  have hequation := termsIn_fp64Equation
    (P := fun b => layout.firstBit ≤ b ∧ b < layout.endWord * 128) layout x m.folds
    (fun index hindex offset hoffset => by constructor <;> omega)
    (fun index hindex offset hoffset => by constructor <;> omega)
    (fun index hindex offset hoffset => by constructor <;> omega)
  intro factors hfactors factor hfactor b hb
  rw [congruences, Array.mem_append] at hfactors
  rcases hfactors with hfactors | hfactors
  · unfold fingerprints at hfactors
    dsimp only at hfactors
    rw [List.mem_toArray] at hfactors
    obtain ⟨⟨prime, index⟩, hprime, rfl⟩ := List.mem_map.mp hfactors
    have hindex := List.snd_lt_of_mem_zipIdx hprime
    refine bit_of_mem_congruence
      (P := fun b => layout.firstBit ≤ b ∧ b < layout.endWord * 128) ?_ ?_ hfactor hb
    · intro term hterm
      unfold fingerprintTerms at hterm
      rw [Array.mem_append] at hterm
      rcases hterm with hterm | hterm
      · obtain ⟨source, hsource, rfl⟩ := Array.mem_map.mp hterm
        exact hbridge source hsource
      · obtain ⟨j, hj, rfl⟩ := Array.mem_map.mp hterm
        have hlt := Array.mem_range.mp hj
        constructor <;> (dsimp only; omega)
    · intro i hi
      dsimp only at hindex
      constructor <;> omega
  · unfold fp64Congruences at hfactors
    dsimp only at hfactors
    simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hfactors
    rcases hfactors with rfl | rfl
    · exact bit_of_mem_congruence
        (P := fun b => layout.firstBit ≤ b ∧ b < layout.endWord * 128) hequation.1
        (fun i hi => by constructor <;> omega) hfactor hb
    · exact bit_of_mem_congruence
        (P := fun b => layout.firstBit ≤ b ∧ b < layout.endWord * 128) hequation.2
        (fun i hi => by constructor <;> omega) hfactor hb

end PQZcash.Hinoki.Bitz.ProductTree
