module

public import PQZcash.Hinoki.ZK.ClaimTables
public import PQZcash.Hinoki.ZK.RecoveryCompact

@[expose] public section

/-!
# The assembled endpoints for a prover given by tables, with the relation in place of `StepFacts`

`RecoveryCompact` proves the endpoints for the Recovery step list from `StepFacts`, which is about
the clear prover. `ClaimTables` proves `StepFacts` for the table model from `TableFacts`. This file
composes the two, and then replaces the fields of `TableFacts` that speak of the prover and of the
relation by a relation on the witness.

## Objects

* `Kind.Bounded` is the type of the clear values of a step whose integers are below their widths
  by type. `Kind.Bounded.clear` forgets the bound.
* `Base p words …` is the witness side of a prover: the packed witness words as a function of the
  statement, the witness and the draws of rows 1 to 17 of `notes/schedule.md`, and the clear
  values of rows 1 to 17 as total functions into `Kind.Bounded`. `Base.committed` and
  `Base.model` are its committed vector and its prover model for those rows.
* `Source.GateRel` is the relation of the gates for a `Source`: the committed bits satisfy the
  binary circuit and its bindings.
* `PublicFacts P S` holds the facts about public data that remain.

## Results

* `gatesHold_of_gateRel`: `GatesHold` on every reachable state, from the relation.

## What this is and is not

The theorems are zero knowledge for every circuit and every leaf table given as a `Source`, and
for every prover of the shape `tableModel P B.committed S B.model`. They are not a model of the
Recovery circuit, and no `Source` or `Base` of Hinoki is defined.

* In a `Base` the clear integers of rows 1 to 17 are below their widths by type, and every clear
  value is defined. So the five range hypotheses and `defined` of `TableFacts` are not hypotheses
  here: they are part of the claim that a prover has this shape. For the Rust they say that the
  clear integers are below the widths that the key fixes, and that the prover's own checks in
  rows 1 to 17 never fail for a valid witness. `notes/assembly.md` lists the statement for each
  row. The range check of the Rust is on the masked integer, which is public.
* The witness words of a `Base` read the draws of rows 1 to 17 only, and its committed vector has
  the layout of `Claim.DataLayout` and `Claim.MasksLayout` by definition.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Fields

/-! ## Clear values with integers bounded by type -/

namespace Schedule

namespace Kind

variable {Φ Γ : Type} (𝔖 : Sorts Φ Γ)

/-- The clear values of a step, with each integer below its width by type. For the kinds
without integers it is `Kind.Clear`. -/
abbrev Bounded : Kind Φ Γ → Type
  | coins _ => Unit
  | free _ _ => Unit
  | mask φ n _ => Fin n → 𝔖.El φ
  | xor n w _ => (i : Fin n) → Fin (2 ^ w i)
  | triple φ _ => 𝔖.El φ × 𝔖.El φ
  | trace n _ _ => Fin n → 𝔖.B

variable {𝔖}

/-- The clear values of bounded clear values. -/
def Bounded.clear : (k : Kind Φ Γ) → k.Bounded 𝔖 → k.Clear 𝔖
  | coins _, v => v
  | free _ _, v => v
  | mask _ _ _, v => v
  | xor _ _ _, v => fun i => (v i).val
  | triple _ _, v => v
  | trace _ _ _, v => v

/-- Bounded clear values of every kind: zero. -/
def Bounded.zero : (k : Kind Φ Γ) → k.Bounded 𝔖
  | coins _ => ()
  | free _ _ => ()
  | mask _ _ _ => 0
  | xor _ _ _ => fun _ => ⟨0, Nat.two_pow_pos _⟩
  | triple _ _ => 0
  | trace _ _ _ => 0

end Kind

end Schedule

namespace Recovery

open Schedule Checks CompactS Interactive LayoutS Disclosures Sampling
open scoped ENNReal

/-! ## The witness side of a prover -/

section Base

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd Pins Why : Type} {p : Profile}

/-- Rows 1 to 17 of `notes/schedule.md` and the unused bits, as a Boolean: the steps before the
product trees. These are the steps of `Abstract`. -/
def beforeTrees : Label → Bool
  | .slack | .headerWork | .pallasLinear | .pallasRound _ | .terminalFactor _ _
  | .productOperands _ _ | .projection | .batchMix | .batchRound _ | .batchTerminal | .pallasFinal
  | .columns | .fp64Round _ | .context | .folds | .pallasQuotient | .fingerprintQuotients
  | .coordinateQuotients => true
  | _ => false

/-- A step of the layers of the product trees is not before the trees. -/
theorem beforeTrees_of_treeStep {l : Label} (h : TreeStep l) : beforeTrees l = false := by
  cases l <;> first | rfl | exact h.elim

/-- A step of `Late` is not before the trees. -/
theorem beforeTrees_of_late {l : Label} (h : Late l) : beforeTrees l = false := by
  cases l <;> first | rfl | exact h.elim

omit [Fintype Fp] [Fintype Fq2] in
/-- The draws of rows 1 to 17 among the draws `pads`. -/
def earlyPads (pads : List (PadEv (sorts Fp Fq2) (kind p))) :
    List (PadEv (sorts Fp Fq2) (kind p)) :=
  pads.filter fun e => beforeTrees e.1

omit [Fintype Fp] [Fintype Fq2] in
/-- A later draw is not among the draws of rows 1 to 17. -/
theorem earlyPads_concat (pads : List (PadEv (sorts Fp Fq2) (kind p))) {l : Label}
    (u : (kind p l).Pad (sorts Fp Fq2)) (h : beforeTrees l = false) :
    earlyPads (pads ++ [⟨l, u⟩]) = earlyPads pads := by
  simp [earlyPads, List.filter_append, h]

/-- The witness side of a prover of the Recovery step list. Nothing is assumed of the two
fields.

For the Rust the type says two things. The clear values of rows 1 to 17 are defined on every
state, so no check of the prover on its secret fails (`sumcheck.rs:257-259`,
`pcs/bitz/mod.rs:280-289`, `prime_fingerprints.rs:206-223`). And each clear integer is below its
width, so the width check of a masked integer does not fail (`pcs/mod.rs:521-523`,
`fp64_bit_sumcheck.rs:155-160`). -/
structure Base (p : Profile) (words : ℕ) (Fp Fq2 Stmt Wit Hd Pins : Type) [Field Fp]
    [DecidableEq Fp] [Field Fq2] [DecidableEq Fq2] where
  /-- The packed witness words, from the statement, the witness and the draws of rows 1 to
  17. -/
  words : Stmt → Wit → List (PadEv (sorts Fp Fq2) (kind p)) → Fin words → F128
  /-- The clear values of rows 1 to 17, with integers below their widths. The table model does
  not read the values at the other steps. -/
  clear : (l : Label) → Pub (sorts Fp Fq2) (kind p) Stmt Hd Pins →
    Sec (sorts Fp Fq2) (kind p) Wit → (kind p l).Bounded (sorts Fp Fq2)

namespace Base

variable {words : ℕ} (B : Base p words Fp Fq2 Stmt Wit Hd Pins)

omit [Fintype Fp] [Fintype Fq2] in
/-- The committed words of a `Base`: its witness words on the draws of rows 1 to 17, and the
mask words by position as `maskWordsOf` gives them. -/
def committed : Committed p words Fp Fq2 Stmt Wit where
  words x w pads := B.words x w (earlyPads pads)
  masks _ _ pads k := (maskWordsOf pads).getD k 0

omit [Fintype Fp] [Fintype Fq2] in
/-- The committed vector from the draws before the last and the last draw. After trace packing
it is the witness words, the mask words, the seeds, the blind and its square. -/
def lastData (wds : Fin words → F128) (pre : List (PadEv (sorts Fp Fq2) (kind p))) :
    Option (PadEv (sorts Fp Fq2) (kind p)) → Data p words
  | some ⟨.trace, u⟩ =>
      Trace.committed wds (fun k => (maskWordsOf pre).getD k 0) ⟨u.1, u.2, u.2 ^ 2⟩
  | _ => 0

omit [Fintype Fp] [Fintype Fq2] in
/-- The prover model of a `Base` for rows 1 to 17: every clear value is defined, and the
committed vector is `lastData` of the committed words. -/
def model : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd Pins (Data p words) where
  clear l q t := some (Kind.Bounded.clear (kind p l) (B.clear l q t))
  data x w pads := lastData (B.committed.words x w pads.dropLast) pads.dropLast pads.getLast?

omit [Fintype Fp] [Fintype Fq2] in
/-- The mask words of a `Base` are the draws by position. -/
theorem masksLayout : MasksLayout B.committed :=
  fun _ _ _ _ => rfl

omit [Fintype Fp] [Fintype Fq2] in
/-- The witness words of a `Base` are fixed from the end of the product trees on. -/
theorem wordsFixed : WordsFixed B.committed := by
  intro x w pads l u hl
  change B.words x w (earlyPads (pads ++ [⟨l, u⟩])) = B.words x w (earlyPads pads)
  rw [earlyPads_concat pads u (beforeTrees_of_late hl)]

omit [Fintype Fp] [Fintype Fq2] in
/-- The witness words of a `Base` are fixed in the layers of the product trees. -/
theorem treeWordsFixed : TreeWordsFixed B.committed := by
  intro x w pads l u hl
  change B.words x w (earlyPads (pads ++ [⟨l, u⟩])) = B.words x w (earlyPads pads)
  rw [earlyPads_concat pads u (beforeTrees_of_treeStep hl)]

end Base

omit [Fintype Fp] [Fintype Fq2] in
/-- The committed vector of a `Base` has the layout of `DataLayout`. -/
theorem Base.dataLayout (P : Compiled p Fp Fq2 Stmt Hd Pins)
    (B : Base p P.witnessWords Fp Fq2 Stmt Wit Hd Pins) : DataLayout P B.committed B.model := by
  intro x w pads u
  simp only [Base.model, List.getLast?_concat, List.dropLast_concat]
  rfl

/-! ## The relation of a source -/

variable {P : Compiled p Fp Fq2 Stmt Hd Pins}

omit [Fintype Fp] [Fintype Fq2] in
/-- The committed bits satisfy the circuit. For every header, all pins and all draws of rows 1
to 17, the table of the bits of the witness words satisfies every gate and every cell binding of
the circuit of the source. -/
def Source.GateRel (Src : Source p Fp Fq2 Stmt Hd Pins) (P : Compiled p Fp Fq2 Stmt Hd Pins)
    (B : Base p P.witnessWords Fp Fq2 Stmt Wit Hd Pins) (x : Stmt) (w : Wit) : Prop :=
  ∀ (ctx : Ctx Stmt Hd Pins) (pads : List (PadEv (sorts Fp Fq2) (kind p))), ctx.stmt = x →
    (Src.circuit ctx).Holds (2 ^ p.logBits) (bitTable P (B.words x w pads))

variable {Src : Source p Fp Fq2 Stmt Hd Pins} {B : Base p P.witnessWords Fp Fq2 Stmt Wit Hd Pins}
  {M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd Pins (Data p P.witnessWords)}
  {R : Replay (sorts Fp Fq2) (kind p) Stmt HC Hd Pins Why (Data p P.witnessWords)}
  {ν : Laws (sorts Fp Fq2) HC} {Satisfies : Stmt → Wit → Prop}

/-- **`GatesHold` from the relation.** If every satisfying pair has `Source.GateRel` (`hrel`), the
committed bits satisfy the circuit on every reachable state, for every prover model `M`. -/
theorem gatesHold_of_gateRel (hrel : ∀ x w, Satisfies x w → Src.GateRel P B x w) :
    GatesHold P B.committed Src M R ν Satisfies :=
  fun h => hrel _ _ (reach_satisfies h) _ _ rfl

/-! ## The facts about public data -/

omit [Fintype Fp] [Fintype Fq2] in
/-- What the endpoints for a source assume of the public data `P` and `Src`. No field mentions a
prover, a witness or a law.

* `basis`: the basis parameters are a trace-dual basis.
* `packing`: the point of the opening has at least `packingLog` coordinates.
* `agrees`, `weight_at`: the two constants of the replay and its weight of the opened bit are
  those of the tables. Both hold by definition for `Source.compiled`.
* `leaves_below`: the addresses of the leaves are bits of the table.
* `circuit_shape`: the products of the circuit fit the rounds, and each has a gate. -/
structure PublicFacts (P : Compiled p Fp Fq2 Stmt Hd Pins) (Src : Source p Fp Fq2 Stmt Hd Pins) :
    Prop where
  /-- The basis parameters are a trace-dual basis. -/
  basis : DualBasis 128 P.coord P.basis P.dual P.rho
  /-- The point has at least `packingLog` coordinates. -/
  packing : P.packingLog ≤ p.logBits
  /-- The constants of the replay are those of the two forms. -/
  agrees : Agrees P Src
  /-- The weight of the opened bit is entry zero of the folded weight table. -/
  weight_at : ∀ ctx evs pt, P.weightAt ctx evs pt = (wfold Src.tables ctx evs).weight 0
  /-- The addresses of the leaves are bits of the table. -/
  leaves_below : ∀ ctx evs i, (Src.leaves ctx evs i).Below (2 ^ p.logBits)
  /-- The products of the circuit fit the rounds, and each has a gate. -/
  circuit_shape : ∀ ctx, (Src.circuit ctx).WellFormed p.productLog

omit [Fintype Fp] [Fintype Fq2] in
/-- For the replay data built from the tables, `PublicFacts` is the basis, the packing, the
addresses of the leaves and the shape of the circuit. -/
theorem publicFacts_compiled (Src : Source p Fp Fq2 Stmt Hd Pins) {words packing : ℕ}
    {coord : F128 → Fin p.lanes → F128} {basis dual : Fin p.lanes → F128} {rho : F128}
    (root : Ctx Stmt Hd Pins → List (Event p Fp Fq2) → List F128 → F128)
    (hbasis : DualBasis 128 coord basis dual rho) (hpacking : packing ≤ p.logBits)
    (hleaves : ∀ ctx evs i, (Src.leaves ctx evs i).Below (2 ^ p.logBits))
    (hshape : ∀ ctx, (Src.circuit ctx).WellFormed p.productLog) :
    PublicFacts (Src.compiled words packing coord basis dual rho root) Src where
  basis := hbasis
  packing := hpacking
  agrees := Src.agrees_compiled _ _ _ _ _ _ _
  weight_at := fun _ _ _ => rfl
  leaves_below := hleaves
  circuit_shape := hshape

end Base

end Recovery

end PQZcash.Hinoki.ZK
