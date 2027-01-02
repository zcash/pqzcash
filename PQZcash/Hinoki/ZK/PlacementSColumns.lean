module

public import PQZcash.Hinoki.ZK.PlacementSRounds

@[expose] public section

/-!
# The committed columns of the placement S and the columns that the opening shows

The hashed layer with two trees (`FiatShamirTrees.lean`) asks that the columns which a view opens
are columns that the prover committed (`hrows`). This file proves it for the prover in rounds of
the placement S (`CompactS.roundsProver`), for the columns of an encoded table.

## The encoding assumed

`ColumnCode` is a linear code read by columns. `ev₀ j` is the functional that gives symbol `j` of
the encoding of a message of level 1, for `j < m₁`, and `ev₁ j` the one that gives symbol `j` of
the encoding of a final message, for `j < m₂`. The first tree commits the columns of the encoded
table of level 0: column `j` has, for every lane of level 0 in the order of the flat index, symbol
`j` of the encoding of that lane of the word `D.E d + P S p` (`rows₁`). The second tree commits
the columns of the encoded table of level 1, which is the fold of the word by the challenges of
level 0 (`rows₂`). The second commitment is made after `nh + np + (G.lanes₀ + 1)` challenges,
and `rows₂` reads these challenges only.

`ColumnCode.Reads` says that the opened positions of the frame are positions of the code: the
tensor point `column₀ a` of the coins is the functional `ev₀ (pos₀ a)`, and `column₁ a` is
`ev₁ (pos₁ a)`. It is a statement about the public coins. It is a hypothesis: the code of the
Rust (`pcs/commitment.rs:58`, `evaluate_rows`) is not modelled.

## The reader

A view of the game shows the later rows `LmapC` of the opening as one vector of values. A
`ColumnReader` is a public function that reads from it the column at each opened position. Its
two laws say that what it reads is the committed column: all the lanes of level 0, and all the lanes
of level 1, the omitted lane included.

## Results

* `placementS_rows`: the column that a reader finds in the final response of `roundsProver` at
  an opened position is the committed column. Conditional on `F.InRounds`. The positions of level 1
  are opened only when the split of the challenges is the one of the second commitment.

## What is not covered

* That the code of the Rust is a `ColumnCode` that the frame reads.
* A computable reader by slices of the later rows, with the omitted lane solved from the final
  message, which is what the Rust verifier does (`pcs/beep/mod.rs:612-651`).
* The Rust opens the columns of level 0 inside the loop of level 1 (`pcs/beep/mod.rs:913-932`).
  Here every column is read from the final response.
-/

namespace PQZcash.Hinoki.ZK.CompactS

open Disclosures Interactive LayoutS Fold Level
open scoped ENNReal

/-! ## The code and the reader -/

section Code

variable {B : Type} [Field B] [DecidableEq B] {G : Geometry} {Hd OC Pub : Type*} {m₁ m₂ : ℕ}

/-- A linear code read by columns, with the positions that the coins of an opening query. `ev₀ j`
gives symbol `j` of the encoding of a message of level 1, `ev₁ j` symbol `j` of the encoding of
a final message. -/
structure ColumnCode (B : Type) [Field B] (G : Geometry) (Hd OC : Type*) (m₁ m₂ : ℕ) where
  /-- Symbol `j` of the encoding of a message of level 1. -/
  ev₀ : Fin m₁ → Module.Dual B (Mid B G)
  /-- Symbol `j` of the encoding of a final message. -/
  ev₁ : Fin m₂ → Module.Dual B (Final B G)
  /-- The queried positions of level 0. -/
  pos₀ : Hd → OC → Fin G.queries₀ → Fin m₁
  /-- The queried positions of level 1. -/
  pos₁ : Hd → OC → Fin G.queries₁ → Fin m₂

variable (K : ColumnCode B G Hd OC m₁ m₂)

/-- The opened positions of the frame are positions of the code. -/
def ColumnCode.Reads (F : Frame B G Hd OC) : Prop :=
  (∀ hd oc a, evalPt ((F.coins hd oc).column₀ a) = K.ev₀ (K.pos₀ hd oc a)) ∧
    ∀ hd oc a, (F.coins hd oc).column₁ a = K.ev₁ (K.pos₁ hd oc a)

/-- Column `j` of the encoded table of level 0: symbol `j` of every lane of the word, in the
order of the flat index. -/
def ColumnCode.column₀ (word : Words B G) (j : Fin m₁) : List B :=
  (lanesC G.lanes₀).map fun lam => K.ev₀ j (word lam)

/-- Column `j` of the encoded table of level 1. -/
def ColumnCode.column₁ (mid : Mid B G) (j : Fin m₂) : List B :=
  (lanesC G.lanes₁).map fun lam => K.ev₁ j (mid lam)

/-- The opened positions: those of level 0 in the first tree and, if `both` holds, those of
level 1 in the second tree. -/
def ColumnCode.opened (hd : Hd) (oc : OC) (both : Bool) : Finset (Fin (m₁ + m₂)) :=
  (Finset.univ.image fun a => Fin.castAdd m₂ (K.pos₀ hd oc a)) ∪
    if both then Finset.univ.image fun a => Fin.natAdd m₁ (K.pos₁ hd oc a) else ∅

/-- A public reader of the opened columns from the later rows of the opening. `columnOf₀` and
`columnOf₁` say that it reads the committed columns at the queried positions. -/
structure ColumnReader (F : Frame B G Hd OC) (ext : Pub → Module.Dual B (Words B G)) where
  /-- The column at a position, from the header, the final public state, the coins of the opening
  and the later rows. -/
  columnOf : Hd → Pub → OC → (Fin G.laterCount → B) → Fin (m₁ + m₂) → List B
  columnOf₀ : ∀ hd pub oc word a,
    columnOf hd pub oc (LmapC (F.coins hd oc) (ext pub) word) (Fin.castAdd m₂ (K.pos₀ hd oc a)) =
      K.column₀ word (K.pos₀ hd oc a)
  columnOf₁ : ∀ hd pub oc word a,
    columnOf hd pub oc (LmapC (F.coins hd oc) (ext pub) word) (Fin.natAdd m₁ (K.pos₁ hd oc a)) =
      K.column₁ (fold₀ (F.coins hd oc) word) (K.pos₁ hd oc a)

end Code

/-! ## The columns of the prover in rounds -/

section Prover

variable {B : Type} [Field B] [DecidableEq B] [Fintype B] {G : Geometry} {Hd C : Type*}
  [Fintype C] [Inhabited C] {S : Placement G} {ι Pub : Type*} [Fintype ι] [DecidableEq ι]
  {Stmt Wit HC TV CS Ab : Type*} {TP : Type} {Mp : Type*} [Inhabited Mp]
  (Γ : PrefixGame B Stmt Wit HC Hd (Fin G.pins → B) TP TV CS Ab Pub (ι → B))
  {τ : Tapes HC TP TV CS} {nh np : ℕ} {εh εv : ℝ≥0∞} (Pr : PrefixRounds Γ τ nh np C Mp εh εv)
  (D : DataLayout S ι) (piv : Fin G.pins → S.PadIdx) (u : ι)
  (F : Frame B G Hd (Fin G.groups → C))
  (good : Hd → (Fin G.pins → B) → Hd × Pub × (Fin G.groups → C) → Bool)
  {m₁ m₂ : ℕ} (K : ColumnCode B G Hd (Fin G.groups → C) m₁ m₂)

/-- The columns of the first tree: the encoded table of level 0 of the word `D.E d + P S p`. -/
def rows₁ (x : Stmt) (w : Wit) (ω : TP × (S.PadIdx → B)) (j : Fin m₁) : List B :=
  K.column₀ (D.E (Γ.data x w ω.1) + P S ω.2) j

/-- The columns of the second tree: the encoded table of level 1, which is the fold of the word
by the challenges of level 0 that the list `b₁` gives. -/
def rows₂ (x : Stmt) (w : Wit) (ω : TP × (S.PadIdx → B)) (b₁ : List C) (j : Fin m₂) : List B :=
  K.column₁ (fold₀ (F.coins (Γ.header x (Pr.headerCoins b₁)) (groupsOf G (nh + np) b₁))
    (D.E (Γ.data x w ω.1) + P S ω.2)) j

/-- The positions that a response opens. A response that is a passing view opens the positions of
its coins. A response that is not one opens `j₀`: it does not occur for the prover in rounds, and
with the choice every response opens a position. -/
def openedOf (j₀ : Fin (m₁ + m₂)) (both : Bool) :
    Option (StagedView B G Hd Ab Pub C) → Finset (Fin (m₁ + m₂))
  | none => ∅
  | some v =>
    match viewParts v with
    | some (hd, _, _, oc, _) => K.opened hd oc both
    | none => {j₀}

variable {K} in
/-- The column that a reader finds in a response. -/
def columnOfView {F : Frame B G Hd (Fin G.groups → C)} {ext : Pub → Module.Dual B (Words B G)}
    (Rd : ColumnReader K F ext) (z : Option (StagedView B G Hd Ab Pub C)) (j : Fin (m₁ + m₂)) :
    List B :=
  match z.bind viewParts with
  | some (hd, _, pub, oc, rest) => Rd.columnOf hd pub oc rest j
  | none => []

variable {Γ Pr F}

omit [Fintype B] [DecidableEq B] [Fintype ι] [DecidableEq ι] [Inhabited Mp] in
/-- The fold challenges of level 0 are read from the challenges before the second
commitment. -/
theorem x₀_of_split (hF : F.InRounds) (x : Stmt) (b₁ b₂ : List C)
    (hb : b₁.length = nh + np + (G.lanes₀ + 1)) :
    (F.coins (Γ.header x (Pr.headerCoins b₁)) (groupsOf G (nh + np) b₁)).x₀ =
      (F.coins (Γ.header x (Pr.headerCoins (b₁ ++ b₂))) (groupsOf G (nh + np) (b₁ ++ b₂))).x₀ := by
  have ht : (b₁ ++ b₂).take b₁.length = b₁ := List.take_left' rfl
  have hh : Pr.headerCoins b₁ = Pr.headerCoins (b₁ ++ b₂) := by
    conv_lhs => rw [← ht]
    exact Pr.headerCoins_take _ (by omega)
  have hA := hF (Γ.header x (Pr.headerCoins (b₁ ++ b₂))) (nh + np) (b₁ ++ b₂) b₁.length
  rw [ht] at hA
  rw [hh]
  funext k
  exact (hA.fold₀ k (by have := k.2; omega)).1

variable {D piv u good}

omit [Fintype B] in
/-- **The columns that the opening shows are committed columns.** Let the frame be read in
rounds. At every position that the final response of `roundsProver` opens, the column that a
reader finds in this response is the committed column: a column of `rows₁` in the first tree, a
column of `rows₂` in the second. The positions of level 1 count as opened only when `b₁` has the
`nh + np + (G.lanes₀ + 1)` challenges that are drawn before the second commitment. -/
theorem placementS_rows (hF : F.InRounds)
    (Rd : ColumnReader K F fun pub => D.extend (Γ.query pub)) (j₀ : Fin (m₁ + m₂)) (x : Stmt)
    (w : Wit) (ω : TP × (S.PadIdx → B)) (b₁ b₂ : List C) (j : Fin (m₁ + m₂))
    (h : j ∈ openedOf K j₀ (decide (b₁.length = nh + np + (G.lanes₀ + 1)))
      ((roundsProver Γ Pr D piv u F good x w).last ω (b₁ ++ b₂))) :
    columnOfView Rd ((roundsProver Γ Pr D piv u F good x w).last ω (b₁ ++ b₂)) j =
      Fin.append (rows₁ Γ D K x w ω) (rows₂ Γ Pr D F K x w ω b₁) j := by
  cases hz : (roundsProver Γ Pr D piv u F good x w).last ω (b₁ ++ b₂) with
  | none =>
    rw [hz] at h
    simp [openedOf] at h
  | some v =>
    rw [hz] at h
    have hv : stagedAttempt Γ Pr D piv u F good x w ω (b₁ ++ b₂) = some v := by
      simp only [roundsProver] at hz
      split_ifs at hz
      exact hz
    obtain ⟨pub, -, -, -, rfl⟩ := doneView_placementS_eq_some hv
    simp only [openedOf, columnOfView, Option.bind_some, viewParts, ColumnCode.opened,
      Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at h ⊢
    rcases h with ⟨a, rfl⟩ | h
    · rw [Rd.columnOf₀, Fin.append_left]
      rfl
    · by_cases hb : b₁.length = nh + np + (G.lanes₀ + 1)
      · simp only [hb, decide_true, ↓reduceIte, Finset.mem_image, Finset.mem_univ,
          true_and] at h
        obtain ⟨a, rfl⟩ := h
        rw [Rd.columnOf₁, Fin.append_right, rows₂, Disclosures.fold₀, Disclosures.fold₀,
          x₀_of_split hF x b₁ b₂ hb]
      · simp [hb] at h

end Prover

end PQZcash.Hinoki.ZK.CompactS
