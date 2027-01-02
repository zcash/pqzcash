module

public import PQZcash.Hinoki.ZK.Blake2sChains
public import PQZcash.Hinoki.ZK.OpenWork

@[expose] public section

/-!
# The format of BLAKE2s with an early opening whose first tree has no salts

`Blake2sOpenLayout.lean` has the format of BLAKE2s with two salted trees. In Hinoki the first
tree, of level 0 of the opening of BEEP, has no salts: its leaf hashes a column of 16 field elements
in 16 bytes each under the personalization of a plain leaf (`hash_leaf(row, None)`), the first
opening holds no salt (`salted(level) = level > 0`, `pcs/beep/mod.rs`). Before upstream #1511 the
transcript absorbed its fields and then its sibling digests; at common `2e9acf38a` it absorbs
its fields alone (`rustRowsOpeningEntries`). The second tree keeps its salts.

## Results

* `PlainOpening`, `plainOpeningEntries`: an opening without salts and the steps that it adds to
  the transcript, the fields of its columns and then its siblings.
* `rustOpeningEntries`, `rustRowsOpeningEntries`: the same steps in the framing of the Rust
  before upstream #1511 (the rows as one string, the siblings as one) and after it (the rows as
  one string, nothing else).
* `blake2sPlainLayoutFormat₃`: the format with the first opening without salts. Its third stage
  reads the opening, with placeholder salts `keepRows`, through a layout of `Merkle.Opening`; it
  is faithful for a layout that reads only `Merkle.Opening.toPlain` of it (`plainRules` in
  `WorkChainsPlain.lean`).
* `plainLayoutProver`: a prover of `blake2sLayoutFormat₃` as a prover of the format without
  salts. Its view, its columns and its first two stages are those of the prover, so its honest view
  is the same (`openView_plainLayoutProver`) and it has the same shape
  (`OpenShape.plainLayout`).

The game of this format is `fsPlainRealGame` of `FiatShamirPlain.lean` with the leaves
`plainLeafBytes` of the first tree.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp PQZcash.Fields CompPoly
open MeasureTheory
open scoped ENNReal

/-! ## The opening without salts -/

/-- An opened column of a tree without salts: its position and its field elements. -/
structure PlainOpenedRow where
  /-- The position of the column's leaf. -/
  position : ℕ
  /-- The field elements of the column, one for each lane. -/
  row : List F128
  deriving DecidableEq

/-- An opening of a tree without salts: the opened columns by increasing position, and the
digests of the paths in the order in which the climb uses them. -/
structure PlainOpening where
  /-- The opened columns, by increasing position. -/
  rows : List PlainOpenedRow
  /-- The digests that the proof adds. -/
  siblings : List Digest
  deriving DecidableEq

/-- The opening without its salts: the positions and columns, and the siblings. -/
def Merkle.Opening.toPlain (o : Merkle.Opening) : PlainOpening :=
  ⟨o.rows.map fun r => ⟨r.position, r.row⟩, o.siblings⟩

/-- The steps that an opening without salts adds to the transcript: every field element of
every opened column as one message of 16 bytes, then every sibling digest as one message.
`openingEntries` without the salts. The order of the bytes is that of the Rust; the cuts into
messages are not: the Rust absorbs the rows as one string and the siblings as one
(`rustOpeningEntries`). -/
def plainOpeningEntries (o : PlainOpening) : List Transcript.Entry :=
  (o.rows.flatMap fun r => r.row.map fun f => .absorbed (ByteCodec.encodeList [f])) ++
    o.siblings.map fun d => .absorbed d.toList

/-- Every step of an opening without salts is shorter than `2 ^ 64` bytes: a field element is
16 bytes and a digest 32. The steps of the third stage are short, as the separation of its
queries needs. -/
theorem plainOpeningEntries_valid (o : PlainOpening) :
    ∀ e ∈ plainOpeningEntries o, e.payload.length < 2 ^ 64 := by
  intro e he
  rw [plainOpeningEntries, List.mem_append] at he
  rcases he with he | he
  · obtain ⟨r, -, he⟩ := List.mem_flatMap.mp he
    obtain ⟨f, -, rfl⟩ := List.mem_map.mp he
    change (ByteCodec.encodeList [f]).length < 2 ^ 64
    rw [ByteCodec.length_encodeList, show ByteCodec.width F128 = 16 from rfl]
    norm_num
  · obtain ⟨d, -, rfl⟩ := List.mem_map.mp he
    simp [Transcript.Entry.payload]

/-- **The steps that an opening without salts adds to the transcript, in the framing of the
Rust**: the field elements of all the opened columns as one string, 16 bytes each, and then the
sibling digests as one string (`pcs/beep/mod.rs:1001` and `:1607` at `2b8f971e4`: one
`absorb_slice` of the flattened rows, one of the flattened siblings). The bytes are those of
`plainOpeningEntries` in its order, by the same `ByteCodec.encodeList [f]` and `d.toList`; only
the cuts into strings differ. Each string is cut at `2 ^ 64 - 1` bytes: the transcript writes
the length of a string in 8 bytes, and an opening of that size does not occur. The definition
claims nothing: no theorem says that the prover of the Rust absorbs these strings, and no
lemma relates the two lists of entries.

This is the Rust **before upstream #1511** (common `9d1ae7649`), which took the siblings out of
the transcript: at common `2e9acf38a` the first opening absorbs the rows alone
(`rustRowsOpeningEntries`). The definition and the statements at it are kept as they are. -/
def rustOpeningEntries (o : PlainOpening) : List Transcript.Entry :=
  [.absorbed ((o.rows.flatMap fun r => r.row.flatMap fun f => ByteCodec.encodeList [f]).take
      (2 ^ 64 - 1)),
    .absorbed ((o.siblings.flatMap fun d => d.toList).take (2 ^ 64 - 1))]

/-- Each of the two strings of `rustOpeningEntries` is shorter than `2 ^ 64` bytes, by the
cut. -/
theorem rustOpeningEntries_valid (o : PlainOpening) :
    ∀ e ∈ rustOpeningEntries o, e.payload.length < 2 ^ 64 := by
  intro e he
  simp only [rustOpeningEntries, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;>
    · simp only [Transcript.Entry.payload, List.length_take]
      omega

/-- **The steps that an opening without salts adds to the transcript, in the framing of the
Rust after upstream #1511**: the field elements of all the opened columns as one string, 16
bytes each, and nothing else. At common `2e9acf38a` the first level of the opening absorbs its
rows by one `absorb_slice` of the flattened rows (`Transcript::fields`, `pcs/beep/mod.rs:1143`,
called at `:1849`) and puts its siblings on the wire without absorbing them (`:1851-1854`, the
comment at `:1876-1882`). The string is the first string of `rustOpeningEntries`, cut at
`2 ^ 64 - 1` bytes in the same way. The definition claims nothing: no theorem says that the
prover of the Rust absorbs this string, and no lemma relates it to the other entries. -/
def rustRowsOpeningEntries (o : PlainOpening) : List Transcript.Entry :=
  [.absorbed ((o.rows.flatMap fun r => r.row.flatMap fun f => ByteCodec.encodeList [f]).take
      (2 ^ 64 - 1))]

/-- The string of `rustRowsOpeningEntries` is shorter than `2 ^ 64` bytes, by the cut. -/
theorem rustRowsOpeningEntries_valid (o : PlainOpening) :
    ∀ e ∈ rustRowsOpeningEntries o, e.payload.length < 2 ^ 64 := by
  intro e he
  simp only [rustRowsOpeningEntries, List.mem_cons, List.not_mem_nil, or_false] at he
  subst he
  simp only [Transcript.Entry.payload, List.length_take]
  omega

/-- The steps of an opening without salts are those of the opening with salts without the
last steps, the salts. -/
theorem openingEntries_eq_plain (o : Merkle.Opening) :
    openingEntries o =
      plainOpeningEntries o.toPlain ++ o.rows.map fun r => .absorbed r.salt.toList := by
  simp [openingEntries, plainOpeningEntries, Merkle.Opening.toPlain, List.flatMap_map]

/-! ## The format -/

/-- The published proof of the format whose first tree has no salts: `Blake2sProof₃` with the
first opening without salts. The last opening keeps the salts of the second tree. -/
structure Blake2sPlainProof₃ where
  /-- The root of the first tree. -/
  root₁ : Digest
  /-- The prover's messages before the second commitment. -/
  msgs₁ : List (List UInt8)
  /-- The root of the second tree. -/
  root₂ : Digest
  /-- The prover's messages before the first opening. -/
  msgs₂ : List (List UInt8)
  /-- The first opening: columns of the first tree, without salts, and the digests of the
  paths. -/
  opening₁ : PlainOpening
  /-- The prover's messages after the first opening. -/
  msgs₃ : List (List UInt8)
  /-- The last opening, columns of the second tree with their salts. -/
  opening₂ : Merkle.Opening

/-- The salts with which `openedRowsAt` keeps every opened column: it keeps a column whose salt
is not `none`. They are placeholders, not salts of the Rust: the published proof holds the opening
through `Merkle.Opening.toPlain`, without them, and they are not read by a layout that reads the
opening through `Merkle.Opening.toPlain`, as `plainRules` does. -/
def keepRows (n : ℕ) : Fin n → Option Digest := fun _ => some (Vector.replicate 32 0)

/-- The first opening without salts of a view: the columns of the first tree at the positions `I`
and the digests of the paths. Its salts are the placeholders `keepRows`; only its
`Merkle.Opening.toPlain` is an opening of the Rust. -/
def plainFirstOpening {h₁ h₂ : ℕ}
    (paths₁ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
    (t₁ : List (List Digest)) (I : Finset (Fin (2 ^ h₁ + 2 ^ h₂)))
    (rows : (j : Fin (2 ^ h₁ + 2 ^ h₂)) → j ∈ I → List F128) : Merkle.Opening :=
  firstOpening paths₁ t₁ I rows (keepRows _)

/-- **The format of BLAKE2s with an early opening whose first tree has no salts**, for a layout
of the transcript. It is `blake2sLayoutFormat₃` except at the first opening: the third stage
reads the first opening with every opened column (`plainFirstOpening`) whatever the salts, and the
published proof holds it without salts. The layout `lay` receives this opening with the
placeholder salts `keepRows`, so the format is faithful only for a layout that reads it through
`Merkle.Opening.toPlain`, as `plainRules`, the layout of the endpoints, does. The salts `σ` of the
game name only columns of the second tree, which the last opening publishes. The second tree has
`saltedLeafBytes`; the leaves of the first tree are given by the game (`fsPlainRealGame` with
`plainLeafBytes`). -/
def blake2sPlainLayoutFormat₃ {h₁ h₂ : ℕ} (lay : Layout₃ h₁ h₂)
    (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest) :
    FSFormat₃ blake2s .transcript .merkleLeaf Digest (List F128) (Blake2sView₃ h₁ h₂)
      (List (List Digest)) (List (List Digest)) Digest Digest Blake2sPlainProof₃ (2 ^ h₁)
      (2 ^ h₂) where
  enc := saltedLeafBytes
  tree₁ := merkleLevels h₁
  tree₂ := merkleLevels h₂
  root₁ := treeRoot
  root₂ := treeRoot
  inputs₁ r₁ v := lay.inputs₁ r₁ v
  inputs₂ r₁ r₂ v := lay.inputs₂ r₁ r₂ v
  coins₁ v := v.coins₁
  coins₂ v := v.coins₂
  opened v := v.opened
  openedRow v := v.rows
  publish t₁ t₂ v salts :=
    ⟨treeRoot t₁, v.msgs₁, treeRoot t₂, v.msgs₂,
      (plainFirstOpening paths₁ t₁ v.opened₁ v.rows₁).toPlain, v.msgs₃,
      ⟨openedRowsAt (Fin.natAdd (2 ^ h₁)) v.opened v.rows salts, paths₂ t₂ v.opened⟩⟩
  opened₁ v := v.opened₁
  openedRow₁ v := v.rows₁
  inputs₃ t₁ t₂ _ v :=
    lay.inputs₃ (treeRoot t₁) (treeRoot t₂) (plainFirstOpening paths₁ t₁ v.opened₁ v.rows₁) v
  coins₃ v := v.coins₃

section Prover

variable {h₁ h₂ : ℕ} {lay : Layout₃ h₁ h₂}
  {paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest} {Ω : Type}

/-- **A prover of the format with salts as a prover of the format without salts in the first
tree.** Its columns, its first two stages and its view are those of `P`; a round of its third
stage is that of `P` with every opened column kept (`keepRows`), whatever the salts. -/
def plainLayoutProver (P : FSProver₃ (blake2sLayoutFormat₃ lay paths₁ paths₂) Ω) :
    FSProver₃ (blake2sPlainLayoutFormat₃ lay paths₁ paths₂) Ω where
  rows₁ := P.rows₁
  rows₂ := P.rows₂
  next₁ := P.next₁
  next₂ := P.next₂
  next₃ ω t₁ t₂ _ := P.next₃ ω t₁ t₂ (keepRows _)
  view := P.view
  coins₁_view := P.coins₁_view
  coins₂_view := P.coins₂_view
  coins₃_view := P.coins₃_view
  inputs₁_view := P.inputs₁_view
  inputs₂_view := P.inputs₂_view
  inputs₃_view ω t₁ t₂ _ b₁ b₂ b₃ := P.inputs₃_view ω t₁ t₂ (keepRows _) b₁ b₂ b₃
  opened₁_view := P.opened₁_view
  openedRow₁_view := P.openedRow₁_view
  openedRow_view := P.openedRow_view

/-- **The honest view of the prover without salts is that of `P`**: the interactive run does
not hash, so the target of the simulator is the same. -/
theorem openView_plainLayoutProver (P : FSProver₃ (blake2sLayoutFormat₃ lay paths₁ paths₂) Ω)
    (S : OpenRules Ω Block) (μ : PMF Ω) :
    openView (plainLayoutProver P) S μ = openView P S μ :=
  rfl

/-- **The prover without salts has the shape of `P`.** The laws of `OpenShape` on the third
stage hold for every salts, and a round of the third stage of the prover without salts is one of
`P` at the salts `keepRows`. The first root is `treeRoot` in both formats. -/
theorem OpenShape.plainLayout {P : FSProver₃ (blake2sLayoutFormat₃ lay paths₁ paths₂) Ω}
    {S : OpenRules Ω Block} {rootOf : Context × List UInt8 → Digest} {D Kx : Type}
    {dg : Block → D} {winp : D → Kx → Context × List UInt8} {kval : Kx → Prop}
    {seed₁ : Ω → List Block → Option (ℕ × Kx)}
    {seed₂ : Ω → List Block → List Block → Option (ℕ × Kx)}
    {seed₃ : Ω → List Block → List Block → List Block → Option (ℕ × Kx)}
    (h : OpenShape P S rootOf dg winp kval seed₁ seed₂ seed₃) :
    OpenShape (plainLayoutProver P) S rootOf dg winp kval seed₁ seed₂ seed₃ where
  winp_seed := h.winp_seed
  winp_index := h.winp_index
  main₁ := h.main₁
  work₁ := h.work₁
  sep₁ := h.sep₁
  main₂ := h.main₂
  work₂ := h.work₂
  sep₂ := h.sep₂
  main₃ ω t₁ t₂ _ := h.main₃ ω t₁ t₂ (keepRows _)
  work₃ ω t₁ t₂ _ := h.work₃ ω t₁ t₂ (keepRows _)
  sep₃ ω t₁ t₂ _ := h.sep₃ ω t₁ t₂ (keepRows _)
  cross₁₂ := h.cross₁₂
  cross₁₃ ω r₁ t₁ t₂ _ := h.cross₁₃ ω r₁ t₁ t₂ (keepRows _)
  cross₂₃ ω r₁ r₂ t₁ t₂ _ := h.cross₂₃ ω r₁ r₂ t₁ t₂ (keepRows _)

end Prover

end PQZcash.Hinoki.ZK
