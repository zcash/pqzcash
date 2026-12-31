module

public import PQZcash.Hinoki.ZK.RecoveryRomFullLoop
public import PQZcash.Hinoki.ZK.RecoveryRomSqueeze

@[expose] public section

/-!
# The hashed Recovery prover with one hash call for each squeeze, in the format of any rules

`Recovery.fullProver₃` is `rulesLoopProver₃` (`RecoveryRomFullLoop.lean`) for the game of the
squeezes of the layout `wideLayout` with wide challenges. The first tree is opened and the opening
absorbed before the challenges of level 1, each squeeze is one hash call, and the positions of a
level are drawn by a loop. Its columns, messages, positions and view are those of `sqProver₃`
(`RecoveryRomSqueeze.lean`), and its queries are those of the rules `R`.

`RecoveryRomWork.lean` states the interactive statement of this prover and adds the searches of the
proofs of work.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks
open scoped ENNReal

section Model

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd : Type} {p : Profile} {G : Geometry} {S : Placement G}
  {header : Stmt → HC → Hd} {k : ℕ}
  (E : Decoder p Fp Fq2 Stmt HC Hd header G (Fin k → Block)) (Why : Type)
  {P : Compiled p Fp Fq2 Stmt Hd (Fin G.pins → F128)}
  (D : LayoutS.DataLayout S (DataIdx p P.witnessWords)) (piv : Fin G.pins → S.PadIdx)
  (Src : Source p Fp Fq2 Stmt Hd (Fin G.pins → F128))
  (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
  (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin G.pins → F128)
    (Data p P.witnessWords))
  (Sat : Stmt → Wit → Prop) {h₁ h₂ : ℕ} (R : Rules₃)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
  (ser serO : RoundMsg (Fin G.pins → F128) (Chunk (sorts Fp Fq2)) F128 → List UInt8)
  (Kc : ColumnCode F128 G Hd (Fin G.groups → Fin k → Block) (2 ^ h₁) (2 ^ h₂))
  (ws₁ ws₂ ws₃ : List ℕ)

variable [chk : PublicCheck S] in
/-- `fullProver₃` with `Decoder.goodChk`, the check of a `PublicCheck`, in place of `Decoder.good`.
`fullProver₃` is the case `PublicCheck.pruned`. -/
noncomputable def fullProverChk₃ (x : Stmt) (w : Wit) :
    FSProver₃ (blake2sLayoutFormat₃ (R.layout h₁ h₂) paths₁ paths₂)
      (((ProverTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128)) ×
        (Fin (ws₁ ++ ws₂ ++ ws₃).length → Fin k → Block)) ×
          (Fin ws₂.sum → Block) × (Fin ws₃.sum → Block)) :=
  rulesLoopProver₃ R paths₁ paths₂ (optSer ser) (optSer serO) (sqOpened₁ E Kc ws₁ ws₂ x)
    (fun _ _ _ z => lastOpenedOf Kc (firstLeaf h₁ h₂) z)
    (((wideLayoutChk E Why D piv Src Cm M₀ Sat).prover x w).squeeze
      ((wideLayoutChk E Why D piv Src Cm M₀ Sat).halt x) (ws₁ ++ ws₂ ++ ws₃))
    (fun ω => wideRows₁ (header := header) Why D Src Cm M₀ Kc x w ω.1)
    (sqRows₂ E Why D Src Cm M₀ Kc ws₁ ws₂ ws₃ x w) ws₂.sum ws₃.sum

/-- **The hashed prover of a table model with one hash call for each squeeze, in the format of
a layout by rules.** `rulesLoopProver₃` for the game of the squeezes of `wideLayout`, with the
widths `ws₁`, `ws₂`, `ws₃`. Its columns, messages, positions and view are those of
`sqProver₃`.
Its queries are those of the rules `R`. -/
noncomputable def fullProver₃ (x : Stmt) (w : Wit) :
    FSProver₃ (blake2sLayoutFormat₃ (R.layout h₁ h₂) paths₁ paths₂)
      (((ProverTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128)) ×
        (Fin (ws₁ ++ ws₂ ++ ws₃).length → Fin k → Block)) ×
          (Fin ws₂.sum → Block) × (Fin ws₃.sum → Block)) :=
  fullProverChk₃ (chk := PublicCheck.pruned S) E Why D piv Src Cm M₀ Sat R paths₁ paths₂ ser serO Kc
    ws₁ ws₂ ws₃ x w

end Model

end Recovery

end PQZcash.Hinoki.ZK
