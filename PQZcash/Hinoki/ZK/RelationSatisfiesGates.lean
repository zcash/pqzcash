module

public import PQZcash.Hinoki.ZK.ReadPair
public import PQZcash.Hinoki.Spec.Keygen.RelationEval

@[expose] public section

/-!
# The gate check of the specification gives the gates of the record

`Spec.Binary.evaluate` reads the derived and the gate sections of an expansion with parsers
that evaluate on the logical grid as they read: `Binary.form`, `Binary.derivations` and
`Binary.gates`. `Spec.parse` reads the same sections with parsers that store forms and gates
(`Relation.readForm`, `Relation.readDerived`, `Relation.readGates`), and the evaluator
`Relation.evalBinary` evaluates the stored ones. This file relates the two kinds, each pair
run from one cursor (`ReadPair.lean`).

The specification keeps the logical grid and the derived wires as one byte, 0 or 1, per wire.
`Bytes g B` says that the bytes `g` are the bits `B`; `GridBytes R grid g` says that they are
the bits of the packed grid at the addresses of the record `R`. Both are hypotheses here;
`RelationSatisfiesGrid.lean` proves the second for the placement section.

* `form_readForm`: the byte that `Binary.form` computes is the bit `Relation.formBit` of the
  form that `Relation.readForm` stores.
* `derivations_readDerived`: the bytes of the derived wires are the bits that
  `Relation.derivedBits` computes from the stored forms (`derivedOf`).
* `readGates_run`, `gates_run`: the two gate readers have different loops (the storing one
  also follows the alignment blocks to give each gate its index). Each is compared with a
  sequence of runs of `readGate`, one gate without indices; together they give, for every
  stored gate, the equation `GateChecked` that the specification tested.

Nothing here reads the placement section, the word additions or the binary inputs.
-/

namespace PQZcash.Hinoki.ZK.RelationModel

open PQZcash.Hinoki.Spec (Relation)
open PQZcash.Hinoki.Spec.FieldRelation (Read Cursor)
open PQZcash.Hinoki.ZK.ReadPair

/-! ## Bytes that are bits -/

/-- The byte of a bit: 1 for `true`, 0 for `false`. The specification keeps one such byte for
each logical wire and each derived wire. -/
def byteOf (b : Bool) : UInt8 := if b then 1 else 0

/-- Exclusive or of two such bytes. -/
theorem byteOf_xor (a b : Bool) : byteOf a ^^^ byteOf b = byteOf (a ^^ b) := by
  cases a <;> cases b <;> rfl

/-- Conjunction of two such bytes. -/
theorem byteOf_and (a b : Bool) : byteOf a &&& byteOf b = byteOf (a && b) := by
  cases a <;> cases b <;> rfl

/-- The byte determines the bit. -/
theorem byteOf_inj {a b : Bool} (h : byteOf a = byteOf b) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- The low bit of a number, as a byte. -/
theorem toUInt8_mod_two (n : ℕ) : (n % 2).toUInt8 = byteOf (n % 2 == 1) := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h] <;> rfl

/-- A byte masked to its low bit is the byte of a bit. -/
theorem and_one_eq_byteOf (x : UInt8) : x &&& 1 = byteOf (x &&& 1 == 1) := by
  have h : (x &&& 1).toNat = x.toNat % 2 := by
    rw [UInt8.toNat_and]
    exact Nat.and_one_is_mod _
  rcases Nat.mod_two_eq_zero_or_one x.toNat with h0 | h1
  · have e : x &&& 1 = 0 := UInt8.toNat_inj.mp (h.trans h0)
    rw [e]
    rfl
  · have e : x &&& 1 = 1 := UInt8.toNat_inj.mp (h.trans h1)
    rw [e]
    rfl

/-- `Bytes g B`: the byte array `g` holds the bits `B`, one byte 0 or 1 for each. -/
def Bytes (g : ByteArray) (B : Array Bool) : Prop := g.data = B.map byteOf

/-- The empty byte array holds no bit. -/
theorem bytes_empty (n : ℕ) : Bytes (ByteArray.emptyWithCapacity n) #[] := by
  unfold Bytes
  rw [Array.map_empty]
  exact Array.eq_empty_of_size_eq_zero rfl

/-- One more byte for one more bit. -/
theorem bytes_push {g : ByteArray} {B : Array Bool} (h : Bytes g B) (b : Bool) :
    Bytes (g.push (byteOf b)) (B.push b) := by
  unfold Bytes at h ⊢
  rw [ByteArray.data_push, h, Array.map_push]

/-- As many bytes as bits. -/
theorem bytes_size {g : ByteArray} {B : Array Bool} (h : Bytes g B) : g.size = B.size := by
  unfold Bytes at h
  show g.data.size = _
  rw [h, Array.size_map]

/-- Byte `i` is the byte of bit `i`. -/
theorem bytes_get {g : ByteArray} {B : Array Bool} (h : Bytes g B) {i : ℕ} (hi : i < g.size) :
    g[i]! = byteOf (B.getD i false) := by
  have hB : i < B.size := by rw [← bytes_size h]; exact hi
  unfold Bytes at h
  have h1 : g.data[i]? = some (byteOf (B.getD i false)) := by
    rw [h, Array.getElem?_map, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hB]
    rfl
  rw [getElem!_pos g i hi, ByteArray.getElem_eq_getElem_data]
  exact Option.some.inj ((Array.getElem?_eq_getElem _).symm.trans h1)

/-! ## A form -/

variable (R : Relation) (grid : ByteArray)

/-- `GridBytes R grid g`: the byte array `g` holds, for each logical wire, its grid bit at the
address of the record. This is what the placement reader of the specification returns
(`RelationSatisfiesGrid.lean`). -/
def GridBytes (g : ByteArray) : Prop :=
  Bytes g (R.address.map fun a => Relation.gridBit grid a)

/-- Byte `i` of the logical grid is the byte of the grid bit of wire `i`. -/
theorem gridBytes_get {g : ByteArray} (h : GridBytes R grid g) {i : ℕ} (hi : i < g.size) :
    g[i]! = byteOf (Relation.gridBit grid (R.address.getD i 0)) := by
  have hA : i < R.address.size := by
    have := bytes_size h
    rw [Array.size_map] at this
    omega
  rw [bytes_get h hi, Array.getD_eq_getD_getElem?, Array.getElem?_map,
    Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hA]
  rfl

/-- **The evaluating and the storing reader of a form.** `Binary.form` is run on the logical
grid `g` and the derived bytes `aux`, which hold the grid bits of the wires and the bits
`auxB`; `Relation.readForm` is run from the same cursor. Then they end at the same cursor and
the byte of the first is the value of the form that the second returns. -/
theorem form_readForm {g aux : ByteArray} {auxB : Array Bool} {limit : ℕ}
    (hg : GridBytes R grid g) (ha : Bytes aux auxB)
    {c : Cursor} {v : UInt8} {c₁ : Cursor} {F : Relation.Form} {c₂ : Cursor}
    (h₁ : Spec.Binary.form g aux limit c = .ok v c₁) (h₂ : Relation.readForm c = .ok F c₂) :
    c₁ = c₂ ∧ v = byteOf (Relation.formBit R grid auxB F) := by
  unfold Spec.Binary.form at h₁
  unfold Relation.readForm at h₂
  rd_simp at h₁
  rd_simp at h₂
  obtain ⟨head, ca, hhead, _, cb, hav, s, cc, ⟨rfl, rfl⟩, v', cd, hloop, _, ce, rfl, rfl,
    rfl⟩ := h₁
  obtain ⟨head', ca', hhead', _, cb', hav', s', cc', ⟨rfl, rfl⟩, wires, cd', hloop', _, ce',
    rfl, rfl, rfl⟩ := h₂
  obtain ⟨rfl, rfl⟩ := det hhead hhead'
  obtain ⟨-, rfl⟩ := det hav hav'
  obtain ⟨rfl, hI⟩ := forIn_pair (fun (v : UInt8) (ws : Array Relation.Wire) _ =>
      v = byteOf (ws.foldl (fun acc w => acc ^^ Relation.wireBit R grid auxB w)
        (head % 2 == 1))) _ _ (by
    intro i s t c s' t' c₁ c₂ hI hf hg'
    rd_simp at hf
    rd_simp at hg'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
    rcases hf with ⟨⟨htag, hix⟩, rfl, rfl⟩ | ⟨hno, ⟨⟨htag, -⟩, hix⟩, rfl, rfl⟩
    · rcases hg' with ⟨-, rfl, rfl⟩ | ⟨hno', -⟩
      · refine ⟨_, _, rfl, rfl, rfl, ?_⟩
        rw [Array.foldl_push, ← byteOf_xor, ← hI, gridBytes_get R grid hg hix]
        rfl
      · exact absurd htag hno'
    · rcases hg' with ⟨htag', -⟩ | ⟨-, -, rfl, rfl⟩
      · rw [beq_iff_eq] at htag htag'
        rw [htag] at htag'
        exact absurd htag' (by decide)
      · refine ⟨_, _, rfl, rfl, rfl, ?_⟩
        rw [Array.foldl_push, ← byteOf_xor, ← hI, bytes_get ha hix]
        rfl) _ _ _ _ _ _ _ _
    (by rw [Array.emptyWithCapacity_eq, Array.foldl_empty]; exact toUInt8_mod_two head)
    hloop hloop'
  exact ⟨rfl, hI⟩

/-! ## The derived wires -/

/-- The bits of the derived wires of an array of forms, each from the earlier ones:
`Relation.derivedBits` as a function of the forms. -/
def derivedOf (forms : Array Relation.Form) : Array Bool :=
  forms.foldl (fun aux f => aux.push (Relation.formBit R grid aux f)) #[]

/-- **The evaluating and the storing reader of the derived wires.** From one cursor,
`Binary.derivations` returns the bytes of the derived bits of the forms that
`Relation.readDerived` returns. -/
theorem derivations_readDerived {g : ByteArray} (hg : GridBytes R grid g) {n : ℕ}
    {c : Cursor} {aux : ByteArray} {c₁ : Cursor} {forms : Array Relation.Form} {c₂ : Cursor}
    (h₁ : Spec.Binary.derivations g n c = .ok aux c₁)
    (h₂ : Relation.readDerived n c = .ok forms c₂) :
    c₁ = c₂ ∧ Bytes aux (derivedOf R grid forms) := by
  unfold Spec.Binary.derivations at h₁
  unfold Relation.readDerived at h₂
  rd_simp at h₁
  rd_simp at h₂
  obtain ⟨_, ca, hav, aux', cb, hloop, rfl, rfl⟩ := h₁
  obtain ⟨_, ca', hav', forms', cb', hloop', rfl, rfl⟩ := h₂
  obtain ⟨-, rfl⟩ := det hav hav'
  exact forIn_pair (fun (a : ByteArray) (fs : Array Relation.Form) _ =>
      Bytes a (derivedOf R grid fs)) _ _ (by
    intro i s t c s' t' c₁ c₂ hI hf hg'
    rd_simp at hf
    rd_simp at hg'
    obtain ⟨bit, d1, hbit, rfl, rfl⟩ := hf
    obtain ⟨F, d2, hF, rfl, rfl⟩ := hg'
    obtain ⟨rfl, rfl⟩ := form_readForm R grid hg hI hbit hF
    refine ⟨_, _, rfl, rfl, rfl, ?_⟩
    unfold derivedOf
    rw [Array.foldl_push]
    exact bytes_push hI _) _ _ _ _ _ _ _ _
    (by
      unfold derivedOf
      rw [Array.emptyWithCapacity_eq, Array.foldl_empty]
      exact bytes_empty n) hloop hloop'

/-! ## The gates -/

/-- One gate of the gate section without its indices: the output wire, the bound on the
derived wires, the affine form, and the two operands of the product if there is one. It is
the step of `Relation.readGates`, which adds the indices. -/
def readGate : Read (ℕ × ℕ × Relation.Form × Option (Relation.Form × Relation.Form)) := do
  let output ← Spec.FieldRelation.readN 4
  let limit ← Spec.Binary.varint
  let linear ← Relation.readForm
  let tag ← Spec.FieldRelation.readN 1
  if tag == 1 then
    let left ← Relation.readForm
    let right ← Relation.readForm
    return (output, limit, linear, some (left, right))
  else if tag == 0 then return (output, limit, linear, none)
  else Spec.FieldRelation.failRead "gate product tag"

/-- What `readGate` reads of a stored gate. -/
def gateCore (G : Relation.Gate) :
    ℕ × ℕ × Relation.Form × Option (Relation.Form × Relation.Form) :=
  (G.output, G.stop, G.linear, G.product.map fun f => (f.left, f.right))

/-- `readGate` on a gate with a product. -/
theorem readGate_some {c c₁ c₂ c₃ c₄ c₅ c₆ : Cursor} {output limit tag : ℕ}
    {linear left right : Relation.Form}
    (h1 : Spec.FieldRelation.readN 4 c = .ok output c₁)
    (h2 : Spec.Binary.varint c₁ = .ok limit c₂) (h3 : Relation.readForm c₂ = .ok linear c₃)
    (h4 : Spec.FieldRelation.readN 1 c₃ = .ok tag c₄) (ht : (tag == 1) = true)
    (h5 : Relation.readForm c₄ = .ok left c₅) (h6 : Relation.readForm c₅ = .ok right c₆) :
    readGate c = .ok (output, limit, linear, some (left, right)) c₆ := by
  unfold readGate
  refine bind_ok.mpr ⟨_, _, h1, bind_ok.mpr ⟨_, _, h2, bind_ok.mpr ⟨_, _, h3,
    bind_ok.mpr ⟨_, _, h4, ite_ok.mpr (Or.inl ⟨ht, ?_⟩)⟩⟩⟩⟩
  exact bind_ok.mpr ⟨_, _, h5, bind_ok.mpr ⟨_, _, h6, pure_ok.mpr ⟨rfl, rfl⟩⟩⟩

/-- `readGate` on a gate without a product. -/
theorem readGate_none {c c₁ c₂ c₃ c₄ : Cursor} {output limit tag : ℕ} {linear : Relation.Form}
    (h1 : Spec.FieldRelation.readN 4 c = .ok output c₁)
    (h2 : Spec.Binary.varint c₁ = .ok limit c₂) (h3 : Relation.readForm c₂ = .ok linear c₃)
    (h4 : Spec.FieldRelation.readN 1 c₃ = .ok tag c₄) (ht : ¬(tag == 1) = true)
    (ht0 : (tag == 0) = true) :
    readGate c = .ok (output, limit, linear, none) c₄ := by
  unfold readGate
  exact bind_ok.mpr ⟨_, _, h1, bind_ok.mpr ⟨_, _, h2, bind_ok.mpr ⟨_, _, h3,
    bind_ok.mpr ⟨_, _, h4, ite_ok.mpr (Or.inr ⟨ht, ite_ok.mpr (Or.inl ⟨ht0,
      pure_ok.mpr ⟨rfl, rfl⟩⟩)⟩)⟩⟩⟩⟩

/-- **The gates of the record are a sequence of runs of `readGate`.** `Relation.readGates`
loops over the alignment blocks and over the gates of each block; whatever the blocks are, it
returns `ng` gates, read one after the other from the start of the section. -/
theorem readGates_run {blocks : Array Spec.BlockExpansion.Aligned} {ng np : ℕ} {c : Cursor}
    {out : Array Relation.Gate} {c' : Cursor}
    (h : Relation.readGates blocks ng np c = .ok out c') :
    Run readGate (out.toList.map gateCore) c c' ∧ out.size = ng := by
  unfold Relation.readGates at h
  rd_simp at h
  obtain ⟨_, ca, hav, st, cb, hloop, hng, rfl, rfl⟩ := h
  obtain ⟨-, rfl⟩ := available_ok.mp hav
  have hI := forIn_inv (fun (s : Array Relation.Gate × ℕ × ℕ) cur =>
      Run readGate (s.1.toList.map gateCore) c cur ∧ s.1.size = s.2.1) _ (by
    intro t s cur s' cur₁ hI hf
    rd_simp at hf
    obtain ⟨-, hrange, r, c2, hin, rfl, rfl⟩ := hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hrange
    have hJ := forIn_count (fun k (r : Array Relation.Gate × ℕ) cur =>
        Run readGate (r.1.toList.map gateCore) c cur ∧ r.1.size = s.2.1 + k) _ (by
      intro k i r cur r' cur₁ hI hf
      rd_simp at hf
      obtain ⟨output, d1, h1, limit, d2, h2, linear, d3, h3, tag, d4, h4, hf⟩ := hf
      rcases hf with ⟨ht, left, d5, h5, right, d6, h6, rfl, rfl⟩ | ⟨ht, ht0, rfl, rfl⟩
      · refine ⟨_, rfl, ?_, ?_⟩
        · rw [Array.toList_push, List.map_append]
          exact run_snoc hI.1 (readGate_some h1 h2 h3 h4 ht h5 h6)
        · rw [Array.size_push, hI.2]
          omega
      · refine ⟨_, rfl, ?_, ?_⟩
        · rw [Array.toList_push, List.map_append]
          exact run_snoc hI.1 (readGate_none h1 h2 h3 h4 ht ht0)
        · rw [Array.size_push, hI.2]
          omega) _ 0 _ _ _ _ ⟨hI.1, by rw [hI.2]; rfl⟩ hin
    rw [List.length_range', range_size'] at hJ
    refine ⟨_, rfl, hJ.1, ?_⟩
    have h2 := hJ.2
    have h3 := hrange.1
    change r.1.size = (blocks[t + 1]?.elim ng fun x => x.gate)
    omega) _ _ _ _ _
    ⟨by rw [Array.emptyWithCapacity_eq]; rfl, by rw [Array.emptyWithCapacity_eq]; rfl⟩ hloop
  simp only [Bool.and_eq_true, beq_iff_eq] at hng
  exact ⟨hI.1, by rw [hI.2]; exact hng.1⟩

/-- What the gate loop of the specification checks of one gate: the grid bit of the output
wire is the value of the affine form, exclusive or the conjunction of the operands. -/
def GateChecked (auxB : Array Bool)
    (a : ℕ × ℕ × Relation.Form × Option (Relation.Form × Relation.Form)) : Prop :=
  Relation.gridBit grid (R.address.getD a.1 0) =
    (Relation.formBit R grid auxB a.2.2.1 ^^
      match a.2.2.2 with
      | none => false
      | some f => Relation.formBit R grid auxB f.1 && Relation.formBit R grid auxB f.2)

/-- **The gate loop of the specification against the gates of the record.** The gate section
is a sequence `l` of `n` runs of `readGate`. If `Binary.gates` accepts from the same cursor,
it ends where the sequence ends and every gate of `l` is checked. -/
theorem gates_run {g aux : ByteArray} {auxB : Array Bool} (hg : GridBytes R grid g)
    (ha : Bytes aux auxB) {n products : ℕ} {c c₁ c₂ : Cursor}
    {l : List (ℕ × ℕ × Relation.Form × Option (Relation.Form × Relation.Form))}
    (h : Spec.Binary.gates g aux n products true c = .ok () c₁)
    (hr : Run readGate l c c₂) (hlen : l.length = n) :
    c₁ = c₂ ∧ ∀ a ∈ l, GateChecked R grid auxB a := by
  unfold Spec.Binary.gates at h
  rd_simp at h
  obtain ⟨_, ca, hav, st, cb, hloop, hrest⟩ := h
  obtain ⟨-, rfl⟩ := available_ok.mp hav
  have := forIn_run (step := readGate) (fun (_ : ℕ × ℕ) pre =>
      ∀ a ∈ pre, GateChecked R grid auxB a) _ (by
    intro i s pre cur s' cur₁ a cur₂ hI hf ha'
    rd_simp at hf
    unfold readGate at ha'
    rd_simp at ha'
    obtain ⟨output, d1, h1, stop, d2, h2, hcond, bit, d3, h3, product, d4, h4, hf⟩ := hf
    obtain ⟨output', e1, g1, limit, e2, g2, linear, e3, g3, tag, e4, g4, hg'⟩ := ha'
    obtain ⟨rfl, rfl⟩ := det h1 g1
    obtain ⟨rfl, rfl⟩ := det h2 g2
    obtain ⟨rfl, rfl⟩ := form_readForm R grid hg ha h3 g3
    obtain ⟨rfl, rfl⟩ := det h4 g4
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    have hout := gridBytes_get R grid hg hcond.1.1
    rcases hf with ⟨ht, x, d5, h5, y, d6, h6, hchk, rfl, rfl⟩ | ⟨ht, -, hchk, rfl, rfl⟩
    · rcases hg' with ⟨-, left, e5, g5, right, e6, g6, rfl, rfl⟩ | ⟨hnt, -⟩
      · obtain ⟨rfl, rfl⟩ := form_readForm R grid hg ha h5 g5
        obtain ⟨rfl, rfl⟩ := form_readForm R grid hg ha h6 g6
        refine ⟨_, rfl, rfl, fun a' ha'' => ?_⟩
        rcases List.mem_append.mp ha'' with hp | hp
        · exact hI a' hp
        · rw [List.mem_singleton.mp hp]
          simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at hchk
          rw [hout, byteOf_and, byteOf_xor] at hchk
          exact byteOf_inj hchk
      · exact absurd ht hnt
    · rcases hg' with ⟨ht', -⟩ | ⟨-, -, rfl, rfl⟩
      · exact absurd ht' ht
      · refine ⟨_, rfl, rfl, fun a' ha'' => ?_⟩
        rcases List.mem_append.mp ha'' with hp | hp
        · exact hI a' hp
        · rw [List.mem_singleton.mp hp]
          simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at hchk
          rw [hout] at hchk
          have := byteOf_inj hchk
          unfold GateChecked
          rw [this]
          exact (Bool.xor_false _).symm) _ l [] _ _ _ _ c₂
    (by rw [List.length_range', range_size]; exact hlen.symm)
    (fun a ha' => absurd ha' List.not_mem_nil) hloop hr
  rw [List.nil_append] at this
  obtain ⟨-, -, rfl⟩ := hrest
  exact this

end PQZcash.Hinoki.ZK.RelationModel
