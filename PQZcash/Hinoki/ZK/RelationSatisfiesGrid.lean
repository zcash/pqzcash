module

public import PQZcash.Hinoki.ZK.RelationSatisfiesGates
public import PQZcash.Hinoki.Spec.Keygen.BinaryBindings

@[expose] public section

/-!
# The placement reader of the specification gives the addresses of the record

`Spec.SeparatedBindings.read` reads the placement section of a key and returns the logical
grid: one byte, 0 or 1, per logical wire. It does not compute an address. It walks the address
blocks, takes the next bit of the word-addition region or of the binary-only region of the
packed grid for each wire in packed order (`unpack`), reorders the bytes by the segments of
the section (`logical`), and checks the bindings on the result.

`Relation.readPlacement` reads the same section and stores, for each logical wire, the
position of its bit in the packed grid (`address`), and the bindings.

`read_readPlacement`: run from one cursor, the two end at the same cursor; byte `i` of the
logical grid is the grid bit at `address[i]`; and every stored binding was checked
(`BindingChecked`). The first is the hypothesis `GridBytes` of
`RelationSatisfiesGates.lean`.

## How

* The digests of the address blocks. The specification compares the bytes at the cursor with
  `Spec.chunked blocks` and skips their length; the storing reader skips
  `33 * ⌈blocks.size / 65536⌉ + 9` bytes and compares nothing. `size_chunked` proves that the
  two lengths are equal, so the cursors agree. It needs that the personalization `"HinokiKC"`
  has at most eight bytes (`chunk_personal_size`): otherwise `Spec.personalizedHash` returns
  the empty array.
* The packing order: the two loops over the address blocks keep the same two counters; the
  specification pushes the grid bit at a counter where the storing reader pushes the counter.
* The logical order: `segments_contig` gives that the segments the section reader accepts
  are consecutive and cover the wires. The specification marks each entry it takes by adding
  two, and rejects a marked entry; `SrcInv` says that an unmarked entry is still the packed
  one. The storing reader rejects a destination outside the packed wires, which is what makes
  the specification's read in range.
* The bindings: the specification tests each bit of each binding against the logical grid.

No bound on the addresses is claimed (`Relation.wf` tests those), and nothing here says that a
destination is taken once in the storing reader: the statement is one direction, from what
the specification accepts.
-/

namespace PQZcash.Hinoki.ZK.RelationModel

open PQZcash.Hinoki.Spec (Relation)
open PQZcash.Hinoki.Spec.FieldRelation (Read Cursor)
open PQZcash.Hinoki.Spec.SeparatedBindings (Segment)
open PQZcash.Hinoki.ZK.ReadPair

/-! ## Bytes -/

/-- A byte read with a default is the entry of the data, or zero outside it. -/
theorem ba_get (b : ByteArray) (j : ℕ) : b[j]! = b.data[j]?.getD 0 := by
  by_cases h : j < b.size
  · rw [getElem!_pos b j h, ByteArray.getElem_eq_getElem_data, Array.getElem?_eq_getElem h]
    rfl
  · rw [getElem!_neg b j h, Array.getElem?_eq_none (Nat.le_of_not_lt h)]
    rfl

/-- The data after `set!`. -/
theorem data_set! (b : ByteArray) (i : ℕ) (v : UInt8) :
    (b.set! i v).data = b.data.setIfInBounds i v := by
  cases b
  rfl

/-- The grid bit that the specification reads is the byte of the bit of the evaluator. -/
theorem bitAt_eq (grid : ByteArray) (a : ℕ) :
    Spec.SeparatedBindings.bitAt grid a = byteOf (Relation.gridBit grid a) := by
  unfold Relation.gridBit Spec.SeparatedBindings.bitAt
  exact and_one_eq_byteOf _

/-- The byte of a bit is one exactly when the bit is set. -/
theorem byteOf_beq_one (b : Bool) : (byteOf b == 1) = b := by
  cases b <;> rfl

/-- The byte of a bit is not above one, and with two added it is. -/
theorem byteOf_le (b : Bool) : ¬byteOf b > 1 ∧ byteOf b + 2 > 1 := by
  cases b <;> decide

/-- Byte `i` of the bytes of the grid bits at the addresses `A` is the byte of the grid bit at
address `A[i]`. -/
theorem bytes_map_get {grid g : ByteArray} {A : Array ℕ}
    (h : Bytes g (A.map fun a => Relation.gridBit grid a)) {i : ℕ} (hi : i < g.size) :
    g[i]! = byteOf (Relation.gridBit grid (A.getD i 0)) := by
  have hA : i < A.size := by
    have := bytes_size h
    rw [Array.size_map] at this
    omega
  rw [bytes_get h hi, Array.getD_eq_getD_getElem?, Array.getElem?_map,
    Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hA]
  rfl

/-! ## The length of the chunk commitment -/

/-- A fold that pushes one byte per entry adds the length of the list. -/
theorem size_foldl_push {ι : Type} (F : ByteArray → ι → UInt8) : ∀ (l : List ι) (out : ByteArray),
    (l.foldl (fun o i => o.push (F o i)) out).size = out.size + l.length
  | [], out => rfl
  | i :: l, out => by
    rw [List.foldl_cons, size_foldl_push F l, ByteArray.size_push, List.length_cons]
    omega

/-- `appendDigest` appends `len` bytes. -/
theorem size_appendDigest (out : ByteArray) (words : Array UInt32) (len : ℕ) :
    (Spec.Blake2s.appendDigest out words len).size = out.size + len := by
  unfold Spec.Blake2s.appendDigest
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', range_size]
  rw [List.forIn_pure_yield_eq_foldl]
  have := size_foldl_push (fun _ i => (words[i / Spec.Blake2s.wordBytes]! >>>
    (8 * (i % Spec.Blake2s.wordBytes)).toUInt32).toUInt8) (List.range' 0 len) out
  rw [List.length_range'] at this
  exact this

/-- The personalization of the chunk digests has eight bytes. -/
theorem chunk_personal_size : "HinokiKC".toUTF8.size ≤ 2 * Spec.Blake2s.wordBytes := by
  have h : "HinokiKC".toUTF8.size = 8 := by
    rw [String.toUTF8_eq_toByteArray,
      show "HinokiKC" = String.ofList ['H', 'i', 'n', 'o', 'k', 'i', 'K', 'C'] from rfl,
      String.toByteArray_ofList]
    simp only [List.utf8Encode, List.size_toByteArray, List.length_flatMap,
      String.length_utf8EncodeChar, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have hH : 'H'.utf8Size = 1 := by decide
    have hi : 'i'.utf8Size = 1 := by decide
    have hn : 'n'.utf8Size = 1 := by decide
    have ho : 'o'.utf8Size = 1 := by decide
    have hk : 'k'.utf8Size = 1 := by decide
    have hK : 'K'.utf8Size = 1 := by decide
    have hC : 'C'.utf8Size = 1 := by decide
    omega
  have hw : Spec.Blake2s.wordBytes = 4 := rfl
  omega

/-- A chunk digest has 32 bytes. -/
theorem size_chunk_digest (x : ByteArray) :
    (Spec.personalizedHash "HinokiKC".toUTF8 x).size = 32 := by
  unfold Spec.personalizedHash
  simp only [chunk_personal_size, ↓reduceIte]
  rw [size_appendDigest]
  rfl

/-- A little-endian length has eight bytes. -/
theorem size_le (n : ℕ) : (Spec.le n).size = 8 := by
  unfold Spec.le Spec.bytes
  show (List.map _ _).toArray.size = 8
  rw [List.size_toArray, List.length_map, List.length_map, List.length_range]

/-- A fold that appends a tag byte and a digest per entry adds 33 bytes per entry. -/
theorem size_foldl_chunk {ι : Type} (H : ι → ByteArray) (hH : ∀ i, (H i).size = 32) :
    ∀ (l : List ι) (out : ByteArray),
      (l.foldl (fun o i => o.push 1 ++ H i) out).size = out.size + 33 * l.length
  | [], out => rfl
  | i :: l, out => by
    rw [List.foldl_cons, size_foldl_chunk H hH l, ByteArray.size_append, ByteArray.size_push, hH,
      List.length_cons]
    omega

/-- **The length of the chunk commitment.** `chunked b` has a tag byte and a digest of 32 bytes
for each chunk of 65536 bytes, then a tag byte and the length in eight bytes. The storing
reader skips this many bytes where the specification compares the commitment. -/
theorem size_chunked (b : ByteArray) :
    (Spec.chunked b).size = 33 * ((b.size + 65535) / 65536) + 9 := by
  unfold Spec.chunked
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  rw [List.forIn_pure_yield_eq_foldl]
  show ((List.foldl _ ByteArray.empty _).push 0 ++ Spec.le b.size).size = _
  rw [ByteArray.size_append, ByteArray.size_push, size_le,
    size_foldl_chunk (fun i => Spec.personalizedHash "HinokiKC".toUTF8 (b.extract i (i + 65536)))
      (fun i => size_chunk_digest _), List.length_range']
  show 0 + 33 * ((b.size - 0 + 65536 - 1) / 65536) + 1 + 8 = _
  omega

/-! ## The segments -/

/-- `Contig a l b`: the segments `l` are consecutive runs of logical wires from `a` to `b`. -/
def Contig : ℕ → List Segment → ℕ → Prop
  | a, [], b => a = b
  | a, s :: l, b => s.start = a ∧ s.start ≤ s.stop ∧ Contig s.stop l b

/-- One more segment at the end. -/
theorem contig_snoc : ∀ {l : List Segment} {a b : ℕ} {s : Segment},
    Contig a l b → s.start = b → s.start ≤ s.stop → Contig a (l ++ [s]) s.stop
  | [], a, b, s, h, h1, h2 => by
    cases h
    exact ⟨h1, h2, rfl⟩
  | t :: l, a, b, s, ⟨ht1, ht2, h⟩, h1, h2 => ⟨ht1, ht2, contig_snoc h h1 h2⟩

/-- The segments that `SeparatedBindings.segments` accepts are none, or consecutive runs that
cover the `n` logical wires. -/
theorem segments_contig {n : ℕ} {c : Cursor} {segs : Array Segment} {c' : Cursor}
    (h : Spec.SeparatedBindings.segments n c = .ok segs c') :
    segs.isEmpty = true ∨ Contig 0 segs.toList n := by
  unfold Spec.SeparatedBindings.segments at h
  rd_simp at h
  obtain ⟨tag, c1, -, h⟩ := h
  rcases h with ⟨-, rfl, -⟩ | ⟨-, -, grouped, c2, -, count, c3, -, _, c4, -, -, st, c5, hloop,
    hfin, rfl, -⟩
  · exact Or.inl rfl
  · refine Or.inr ?_
    have hI := forIn_inv (fun (s : ℕ × ℕ × Array Segment) _ => Contig 0 s.2.2.toList s.1) _ (by
      intro i s cur s' cur₁ hI hf
      rd_simp at hf
      obtain ⟨start, d1, -, stop, d2, -, first, d3, -, stride, d4, -, hcond, hf⟩ := hf
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
      have hs : Contig 0 (s.2.2.toList ++ [⟨start, stop, first, stride⟩]) stop :=
        contig_snoc (s := ⟨start, stop, first, stride⟩) hI hcond.1.1.1 (by
          have := hcond.1.1.2
          show start ≤ stop
          omega)
      rcases hf with ⟨-, -, rfl, -⟩ | ⟨-, -, rfl, -⟩
      · exact ⟨_, rfl, by rw [Array.toList_push]; exact hs⟩
      · exact ⟨_, rfl, by rw [Array.toList_push]; exact hs⟩) _ _ _ _ _
      (show Contig 0 [] 0 from rfl) hloop
    simp only [Bool.and_eq_true, beq_iff_eq] at hfin
    rw [hfin.1] at hI
    exact hI

/-- `SrcInv P src`: the working copy `src` of the packed bytes `P` in
`SeparatedBindings.logical`: an entry that is still 0 or 1 is the entry of `P`. The reader
adds two to an entry when it takes it. -/
def SrcInv (P src : ByteArray) : Prop :=
  src.data.size = P.data.size ∧
    ∀ (d : ℕ) (x : UInt8), src.data[d]? = some x → ¬x > 1 → P.data[d]? = some x

/-- An entry of the working copy that is 0 or 1 is the byte of the grid bit at the packed
address. -/
theorem src_read {grid P src : ByteArray} {A : Array ℕ}
    (hP : Bytes P (A.map fun a => Relation.gridBit grid a)) (hS : SrcInv P src) {d a : ℕ}
    (ha : A[d]? = some a) (hv : ¬src[d]! > 1) :
    src[d]! = byteOf (Relation.gridBit grid a) := by
  have hd : d < A.size := (Array.getElem?_eq_some_iff.mp ha).1
  have hsz : P.data.size = A.size := by
    have := bytes_size hP
    rw [Array.size_map] at this
    exact this
  have hd' : d < src.data.size := by rw [hS.1, hsz]; exact hd
  have e1 : src.data[d]? = some src[d]! := by
    rw [ba_get, Array.getElem?_eq_getElem hd']
    rfl
  have e2 := hS.2 d _ e1 hv
  unfold Bytes at hP
  rw [hP, Array.getElem?_map, Array.getElem?_map, ha] at e2
  exact (Option.some.inj e2).symm

/-- Taking an entry keeps the invariant of the working copy. -/
theorem src_set {P src : ByteArray} (hS : SrcInv P src) (d : ℕ) {b : Bool}
    (hb : src[d]! = byteOf b) : SrcInv P (src.set! d (src[d]! + 2)) := by
  refine ⟨?_, fun j x hx hx1 => ?_⟩
  · rw [data_set!, Array.size_setIfInBounds]
    exact hS.1
  · rw [data_set!, Array.getElem?_setIfInBounds] at hx
    split at hx
    · split at hx
      · rw [hb] at hx
        rw [← Option.some.inj hx] at hx1
        exact absurd (byteOf_le b).2 hx1
      · exact absurd hx (by simp)
    · exact hS.2 j x hx hx1

/-! ## The placement section -/

/-- What the binding loop of the specification checks of one binding, on the addresses `A`:
wire `start + j` has the grid bit `j` of the cell, or zero beyond the width of the cell, or
bit `j` of the constant. -/
def BindingChecked (A : Array ℕ) (grid : ByteArray) (B : Relation.Binding) : Prop :=
  ∀ j < B.width, Relation.gridBit grid (A.getD (B.start + j) 0) =
    match B.source with
    | .cell bit width => decide (j < width) && Relation.gridBit grid (bit + j)
    | .constant v => v.testBit j

/-- **The evaluating and the storing reader of the placement section.**
`SeparatedBindings.read` unpacks the grid bit of each logical wire by consuming the two
regions in the order of the address blocks, reorders them by the segments, and checks the
bindings. `Relation.readPlacement` computes the address of each wire from the same blocks and
segments, and stores the bindings. Run from one cursor, they end at the same cursor; the bytes
of the first are the grid bits at the addresses of the second; and every stored binding is
checked. -/
theorem read_readPlacement {blocks grid : ByteArray} {c : Cursor} {bits : ByteArray}
    {c₁ : Cursor} {p : Relation.PlacementPart} {c₂ : Cursor}
    (h₁ : Spec.SeparatedBindings.read blocks grid true c = .ok bits c₁)
    (h₂ : Relation.readPlacement blocks c = .ok p c₂) :
    c₁ = c₂ ∧ Bytes bits (p.address.map fun a => Relation.gridBit grid a) ∧
      ∀ B ∈ p.bindings.toList, BindingChecked p.address grid B := by
  unfold Spec.SeparatedBindings.read at h₁
  unfold Relation.readPlacement at h₂
  rd_simp at h₁
  rd_simp at h₂
  obtain ⟨_, c1, hlab, arithmetic, c2, h1, projection, c3, h2, endBit, c4, h3, n, c5, h4, -,
    segs, c6, hsegs, -, _, c7, hav, s, c8, ⟨rfl, rfl⟩, -, _, c9, rfl, h₁⟩ := h₁
  obtain ⟨_, d1, glab, arithmetic', d2, g1, projection', d3, g2, endBit', d4, g3, n', d5, g4,
    segs', d6, gsegs, h₂⟩ := h₂
  obtain ⟨-, rfl⟩ := det hlab glab
  obtain ⟨rfl, rfl⟩ := det h1 g1
  obtain ⟨rfl, rfl⟩ := det h2 g2
  obtain ⟨rfl, rfl⟩ := det h3 g3
  obtain ⟨rfl, rfl⟩ := det h4 g4
  obtain ⟨rfl, rfl⟩ := det hsegs gsegs
  clear hlab glab h1 g1 h2 g2 h3 g3 h4 g4 gsegs
  obtain ⟨a, e1, hunpack, bitsL, e2, hlogical, countS, e3, hcountS, _, e4, havS, _, e5, hbindS,
    rfl, rfl⟩ := h₁
  obtain ⟨-, _, d7, gav, _, d8, gmod, st, d9, gloop, h₂⟩ := h₂
  -- the digests of the address blocks
  obtain ⟨-, rfl⟩ := available_ok.mp hav
  obtain ⟨-, rfl⟩ := available_ok.mp gav
  rw [size_chunked] at hunpack
  obtain rfl := modify_ok.mp gmod
  -- the packing order
  unfold Spec.SeparatedBindings.unpack at hunpack
  rd_simp at hunpack
  obtain ⟨-, -, stS, e1', hloopS, -, rfl, rfl⟩ := hunpack
  obtain ⟨rfl, -, -, hP, hPsize⟩ := forIn_pair_range (fun k (s : ℕ × ℕ × ByteArray)
      (t : ℕ × ℕ × Array ℕ) _ => s.1 = t.1 ∧ s.2.1 = t.2.1 ∧
        Bytes s.2.2 (t.2.2.map fun a => Relation.gridBit grid a) ∧
        s.2.2.size = min (64 * k) n) _ _ (by
    intro k s t cur s' t' cur₁ cur₂ hI hf hg
    rd_simp at hf
    rd_simp at hg
    obtain ⟨-, -, r, cf, hfin, rfl, rfl⟩ := hf
    obtain ⟨-, r', cg, hgin, rfl, rfl⟩ := hg
    obtain ⟨rfl, hJ⟩ := forIn_pair_range (fun j (u : ℕ × ℕ × ByteArray)
        (w : ℕ × ℕ × Array ℕ) _ => u.1 = w.1 ∧ u.2.1 = w.2.1 ∧
          Bytes u.2.2 (w.2.2.map fun a => Relation.gridBit grid a) ∧
          u.2.2.size = min (64 * k) n + j) _ _ (by
      intro j u w cur u' w' cu₁ cu₂ hJ hf hg
      rd_simp at hf
      rd_simp at hg
      rcases hf with ⟨hb, -, rfl, rfl⟩ | ⟨hb, -, rfl, rfl⟩
      · rcases hg with ⟨-, rfl, rfl⟩ | ⟨hb', -⟩
        · refine ⟨_, _, rfl, rfl, rfl, by rw [hJ.1], hJ.2.1, ?_, ?_⟩
          · rw [Array.map_push, bitAt_eq, hJ.1]
            exact bytes_push hJ.2.2.1 _
          · rw [ByteArray.size_push, hJ.2.2.2]
            omega
        · exact absurd hb hb'
      · rcases hg with ⟨hb', -⟩ | ⟨-, rfl, rfl⟩
        · exact absurd hb' hb
        · refine ⟨_, _, rfl, rfl, rfl, hJ.1, by rw [hJ.2.1], ?_, ?_⟩
          · rw [Array.map_push, bitAt_eq, hJ.2.1]
            exact bytes_push hJ.2.2.1 _
          · rw [ByteArray.size_push, hJ.2.2.2]
            omega) _ 0 _ _ _ _ _ _ _ ⟨hI.1, hI.2.1, hI.2.2.1, hI.2.2.2⟩ hfin hgin
    rw [range_size] at hJ
    refine ⟨_, _, rfl, rfl, rfl, hJ.1, hJ.2.1, hJ.2.2.1, ?_⟩
    have := hJ.2.2.2
    change r.2.2.size = min (64 * (k + 1)) n
    omega) _ 0 _ _ _ _ _ _ _
    ⟨rfl, rfl, by
      rw [Array.emptyWithCapacity_eq, Array.map_empty]
      exact bytes_empty n, by
      show (0 : ℕ) = _
      omega⟩ hloopS gloop
  rw [range_size] at hPsize
  have hPn : stS.2.2.size = n := by omega
  clear hPsize
  -- the logical order
  unfold Spec.SeparatedBindings.logical at hlogical
  rd_simp at hlogical
  rcases h₂ with ⟨hne, A, dA, gseg, countM, dB, gcount, _, dC, gav2, bindings, dD, gbind, rfl,
    rfl⟩ | ⟨hemp, countM, dB, gcount, _, dC, gav2, bindings, dD, gbind, rfl, rfl⟩
  case' inl =>
    obtain ⟨hA, hsize, rfl⟩ : Bytes bitsL (A.map fun a => Relation.gridBit grid a) ∧
        bitsL.size = n ∧ e2 = dA := by
      rcases hlogical with ⟨hE, -⟩ | ⟨-, stL, eL, hsegS, rfl, rfl⟩
      · rw [hE] at hne
        exact absurd hne (by decide)
      · rw [← Array.forIn_toList] at hsegS gseg
        have hcontig : Contig 0 segs.toList n := by
          rcases segments_contig hsegs with hE | hC
          · rw [hE] at hne
            exact absurd hne (by decide)
          · exact hC
        obtain ⟨rfl, ⟨b, hb, hbsize⟩, hbytes, -⟩ := forIn_pair_list
          (fun rest (s : ByteArray × ByteArray) (t : Array ℕ) _ =>
            (∃ b, Contig b rest n ∧ s.2.size = b) ∧
              Bytes s.2 (t.map fun a => Relation.gridBit grid a) ∧ SrcInv stS.2.2 s.1) _ _ (by
          intro seg rest s t cur s' t' cu₁ cu₂ hI hf hg
          rd_simp at hf
          rd_simp at hg
          obtain ⟨r, cf, hfin, rfl, rfl⟩ := hf
          obtain ⟨r', cg, hgin, rfl, rfl⟩ := hg
          obtain ⟨⟨b, ⟨hb1, hb2, hb3⟩, hbsize⟩, hbytes, hsrc⟩ := hI
          have e : List.range' seg.start (seg.stop - seg.start) =
              (List.range' 0 (seg.stop - seg.start)).map (fun x => seg.start + x) := by
            rw [List.map_add_range', Nat.add_zero]
          rw [range_size', e, List.forIn_map] at hfin
          rw [range_size] at hgin
          obtain ⟨rfl, hJ⟩ := forIn_pair_range (fun k (u : ByteArray × ByteArray × ℕ)
              (w : Array ℕ) _ => u.2.2 = seg.first + k * seg.stride ∧
                Bytes u.2.1 (w.map fun a => Relation.gridBit grid a) ∧ SrcInv stS.2.2 u.1 ∧
                u.2.1.size = b + k) _ _ (by
            intro k u w cur u' w' cv₁ cv₂ hJ hf hg
            rd_simp at hf
            obtain ⟨hv, rfl, rfl⟩ := hf
            rw [hJ.1] at hv
            generalize heq : st.2.2[seg.first + k * seg.stride]? = o at hg
            cases o with
            | none => rd_simp at hg
            | some x =>
              rd_simp at hg
              obtain ⟨rfl, rfl⟩ := hg
              have hval := src_read hP hJ.2.2.1 heq hv
              refine ⟨_, _, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
              · show u.2.2 + seg.stride = seg.first + (k + 1) * seg.stride
                rw [hJ.1, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
              · show Bytes (u.2.1.push u.1[u.2.2]!) _
                rw [hJ.1, hval, Array.map_push]
                exact bytes_push hJ.2.1 _
              · show SrcInv stS.2.2 (u.1.set! u.2.2 (u.1[u.2.2]! + 2))
                rw [hJ.1]
                exact src_set hJ.2.2.1 _ hval
              · show (u.2.1.push u.1[u.2.2]!).size = b + (k + 1)
                rw [ByteArray.size_push, hJ.2.2.2]
                omega) _ 0 _ _ _ _ _ _ _
            ⟨by
              show seg.first = seg.first + 0 * seg.stride
              omega, hbytes, hsrc, hbsize⟩ hfin hgin
          refine ⟨_, _, rfl, rfl, rfl, ⟨seg.stop, hb3, ?_⟩, hJ.2.1, hJ.2.2.1⟩
          have := hJ.2.2.2
          show r.2.1.size = seg.stop
          omega) _ _ _ _ _ _ _ _
          ⟨⟨0, hcontig, rfl⟩, by
            rw [Array.emptyWithCapacity_eq, Array.map_empty]
            exact bytes_empty stS.2.2.size, rfl, fun d x hx _ => hx⟩ hsegS gseg
        cases hb
        exact ⟨hbytes, hbsize, rfl⟩
  case' inr =>
    obtain ⟨hA, hsize, rfl⟩ : Bytes bitsL (st.2.2.map fun a => Relation.gridBit grid a) ∧
        bitsL.size = n ∧ e2 = e1' := by
      rcases hlogical with ⟨-, rfl, rfl⟩ | ⟨hnE, -⟩
      · exact ⟨hP, hPn, rfl⟩
      · have h0 : segs.isEmpty = false := (Bool.not_eq_true _).mp hnE
        rw [h0] at hemp
        exact absurd rfl hemp
    generalize st.2.2 = A at hA ⊢
  all_goals
  -- the bindings
  obtain ⟨rfl, rfl⟩ := det hcountS gcount
  obtain ⟨-, rfl⟩ := det havS gav2
  obtain ⟨rfl, hall⟩ := forIn_pair (fun (_ : PUnit) (bs : Array Relation.Binding) _ =>
      ∀ B ∈ bs.toList, BindingChecked A grid B) _ _ (by
    intro i u bs cur u' bs' cu₁ cu₂ hI hf hg
    rd_simp at hf
    rd_simp at hg
    obtain ⟨start, f1, k1, width, f2, k2, hcond, tag, f3, k3, hf⟩ := hf
    obtain ⟨start', g1, l1, width', g2, l2, tag', g3, l3, hg⟩ := hg
    obtain ⟨rfl, rfl⟩ := det k1 l1
    obtain ⟨rfl, rfl⟩ := det k2 l2
    obtain ⟨rfl, rfl⟩ := det k3 l3
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    have hmem : ∀ {X : Relation.Binding}, BindingChecked A grid X →
        ∀ B ∈ (bs.push X).toList, BindingChecked A grid B := by
      intro X hX B hB
      rw [Array.toList_push] at hB
      rcases List.mem_append.mp hB with hB | hB
      · exact hI B hB
      · rw [List.mem_singleton.mp hB]
        exact hX
    have hget : ∀ j, j < width → bitsL[start + j]! =
        byteOf (Relation.gridBit grid (A.getD (start + j) 0)) := fun j hj =>
      bytes_map_get hA (by omega)
    rcases hf with ⟨ht, bit, f4, k4, cw, f5, k5, -, r, f6, hchk, rfl, rfl⟩ |
      ⟨ht, -, v, f4, k4, r, f5, hchk, rfl, rfl⟩
    · rcases hg with ⟨-, bit', g4, l4, cw', g5, l5, rfl, rfl⟩ | ⟨hnt, -⟩
      · obtain ⟨rfl, rfl⟩ := det k4 l4
        obtain ⟨rfl, rfl⟩ := det k5 l5
        obtain ⟨hP', rfl⟩ := forIn_all (fun j => bitsL[start + j]! =
            if j < cw then Spec.SeparatedBindings.bitAt grid (bit + j) else 0) _ (by
          intro j u c r c₁ h
          rd_simp at h
          obtain ⟨hc, rfl, rfl⟩ := h
          simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at hc
          exact ⟨hc, ⟨_, rfl⟩, rfl⟩) _ _ _ _ _ hchk
        refine ⟨_, _, rfl, rfl, rfl, hmem fun j hj => ?_⟩
        replace hj : j < width := hj
        have hj' : j ∈ List.range' 0 [:width].size := by
          rw [range_size]
          exact List.mem_range'_1.mpr ⟨Nat.zero_le _, by omega⟩
        have := hP' j hj'
        rw [hget j hj] at this
        show Relation.gridBit grid (A.getD (start + j) 0) =
          (decide (j < cw) && Relation.gridBit grid (bit + j))
        split at this
        · rename_i hlt
          rw [bitAt_eq] at this
          rw [byteOf_inj this, decide_eq_true hlt, Bool.true_and]
        · rename_i hlt
          rw [byteOf_inj (b := false) this, decide_eq_false hlt, Bool.false_and]
      · exact absurd ht hnt
    · rcases hg with ⟨ht', -⟩ | ⟨-, -, v', g4, l4, rfl, rfl⟩
      · exact absurd ht' ht
      · obtain ⟨rfl, rfl⟩ := det k4 l4
        obtain ⟨hP', rfl⟩ := forIn_all (fun j => (bitsL[start + j]! == 1) = v.testBit j) _ (by
          intro j u c r c₁ h
          rd_simp at h
          obtain ⟨hc, rfl, rfl⟩ := h
          simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at hc
          exact ⟨hc, ⟨_, rfl⟩, rfl⟩) _ _ _ _ _ hchk
        refine ⟨_, _, rfl, rfl, rfl, hmem fun j hj => ?_⟩
        replace hj : j < width := hj
        have hj' : j ∈ List.range' 0 [:width].size := by
          rw [range_size]
          exact List.mem_range'_1.mpr ⟨Nat.zero_le _, by omega⟩
        have := hP' j hj'
        rw [hget j hj, byteOf_beq_one] at this
        exact this) _ _ _ _ _ _ _ _
    (by
      rw [Array.emptyWithCapacity_eq]
      exact fun B hB => absurd hB List.not_mem_nil) hbindS gbind
  exact ⟨rfl, hA, hall⟩

end PQZcash.Hinoki.ZK.RelationModel
