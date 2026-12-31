module

public import PQZcash.Hinoki.ZK.RecoveryRom

@[expose] public section

/-!
# The public check of an attempt as a parameter

The hashed prover of `RecoveryRom.lean` ends an attempt with `Decoder.good`: the computable
pruned test `Prune.goodCheckPruned` and the reject of a zero coin. The pruned test is sufficient
for hiding and not necessary. Hiding uses one consequence of it: the pads cover the data at the
coins of the opening (`Covers`, `Covers.lean`).

This file makes the test a parameter. `PublicCheck S` is a test of the coins of the opening and
the weights of the query that implies coverage for the placement `S`. The modules under
`Check/` repeat the games and theorems of the hashed prover for `Decoder.goodChk`, the check of
a `PublicCheck` with the same reject of a zero coin.

## Instances

* `PublicCheck.pruned`: the pruned test. `Decoder.goodChk` is then `Decoder.good`
  (`Decoder.goodChk_pruned`).
* `PublicCheck.exact`: coverage itself, decided classically. No program runs it. It is the
  weakest `PublicCheck` (`PublicCheck.chk_le_exact`), so it rejects least often.

Neither is a global instance: a statement names the check it is about.

## What is kept

`Decoder.goodChk` keeps the reject of a zero fold challenge or batching scalar
(`CompactS.zeroBad`). The prover in rounds stops at such a coin, and the lemmas on its stops are
used as they are.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS
open scoped ENNReal

/-- A public check for the placement `S`: a test `chk` of the coins of an opening and the weights
of the query, for every data layout, that implies coverage (`covers`). The test reads public
values only. It need not be computable. -/
class PublicCheck {G : Geometry} (S : Placement G) where
  /-- The test, at a data layout, the coins of the opening and the weights of the query. -/
  chk : ∀ {ι : Type} [Fintype ι] [DecidableEq ι], LayoutS.DataLayout S ι → Coins F128 G →
    Module.Dual F128 (ι → F128) → Bool
  /-- When the test passes, the pads cover the data against the pins and the later
  disclosures. -/
  covers : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (D : LayoutS.DataLayout S ι)
    (κ : Coins F128 G) (ℓ : Module.Dual F128 (ι → F128)), chk D κ ℓ = true →
      Covers ℓ D.E (P S) ((J κ).prod (Lmap κ (D.extend ℓ)))

/-- The pruned test `Prune.goodCheckPruned` as a public check. It implies coverage by
`Prune.coversSPruned`. -/
@[instance_reducible]
def PublicCheck.pruned {G : Geometry} (S : Placement G) : PublicCheck S where
  chk D κ ℓ := Prune.goodCheckPruned S κ (D.extend ℓ)
  covers D κ ℓ h := Prune.coversSPruned D κ ℓ (Prune.goodSPruned_of_goodCheckPruned S κ _ h)

open Classical in
/-- Exact coverage as a public check: the test passes exactly when the pads cover the data at
these coins and weights. It is decided classically and is for reference games only. -/
@[instance_reducible]
noncomputable def PublicCheck.exact {G : Geometry} (S : Placement G) : PublicCheck S where
  chk D κ ℓ := decide (Covers ℓ D.E (P S) ((J κ).prod (Lmap κ (D.extend ℓ))))
  covers _ _ _ h := of_decide_eq_true h

/-- The exact check passes exactly when the pads cover the data. -/
theorem PublicCheck.exact_chk_iff {G : Geometry} (S : Placement G) {ι : Type} [Fintype ι]
    [DecidableEq ι] (D : LayoutS.DataLayout S ι) (κ : Coins F128 G)
    (ℓ : Module.Dual F128 (ι → F128)) :
    (PublicCheck.exact S).chk D κ ℓ = true ↔
      Covers ℓ D.E (P S) ((J κ).prod (Lmap κ (D.extend ℓ))) := by
  classical exact decide_eq_true_iff

/-- **The exact check is the weakest public check.** Whenever the test of a `PublicCheck`
passes, the exact check passes. In particular it passes whenever the pruned test does. -/
theorem PublicCheck.chk_le_exact {G : Geometry} {S : Placement G} (K : PublicCheck S) {ι : Type}
    [Fintype ι] [DecidableEq ι] (D : LayoutS.DataLayout S ι) (κ : Coins F128 G)
    (ℓ : Module.Dual F128 (ι → F128)) (h : K.chk D κ ℓ = true) :
    (PublicCheck.exact S).chk D κ ℓ = true :=
  (PublicCheck.exact_chk_iff S D κ ℓ).mpr (K.covers D κ ℓ h)

section Rom

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd : Type} {p : Profile} {G : Geometry} {S : Placement G}
  {C : Type} [Fintype C] [Inhabited C]

variable [chk : PublicCheck S]

variable {header : Stmt → HC → Hd} (E : Decoder p Fp Fq2 Stmt HC Hd header G C)

variable {Why : Type} {P : Compiled p Fp Fq2 Stmt Hd (Fin G.pins → F128)}
  (D : LayoutS.DataLayout S (DataIdx p P.witnessWords))

/-- The check at the end of an attempt, for a `PublicCheck`: its test at the coins that the frame
reads and the weights of the query, and no challenge of the opening rejected by `zeroBad`. It
is `Decoder.good` with the test in place of the pruned check. -/
def Decoder.goodChk :
    Hd → (Fin G.pins → F128) → FinalPub p Fp Fq2 Stmt Hd G (Fin G.groups → C) → Bool :=
  goodWith (zeroBad E.rd) fun hd _ v =>
    PublicCheck.chk D (E.frame.coins hd v.2.2) ((replay (Why := Why) P header).query v.2.1)

variable {D} in
omit [Fintype Fp] [Fintype Fq2] [Fintype C] in
/-- A view that passes `Decoder.goodChk` has coins at which the pads cover the data. Hiding uses
the check through this lemma only. -/
theorem Decoder.covers_of_goodChk {hd : Hd} {h : Fin G.pins → F128}
    {pub : Pub (sorts Fp Fq2) (kind p) Stmt Hd (Fin G.pins → F128)} {oc : Fin G.groups → C}
    (hg : E.goodChk (Why := Why) D hd h (hd, pub, oc) = true) :
    Covers ((replay (Why := Why) P header).query pub) D.E (LayoutS.P S)
      ((J (E.frame.coins hd oc)).prod
        (Lmap (E.frame.coins hd oc) (D.extend ((replay (Why := Why) P header).query pub)))) :=
  PublicCheck.covers D _ _ ((Bool.and_eq_true _ _).mp hg).1

end Rom

section Pruned

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd : Type} {p : Profile} {G : Geometry} {S : Placement G}
  {C : Type} [Fintype C] [Inhabited C] {header : Stmt → HC → Hd}
  (E : Decoder p Fp Fq2 Stmt HC Hd header G C) {Why : Type}
  {P : Compiled p Fp Fq2 Stmt Hd (Fin G.pins → F128)}
  (D : LayoutS.DataLayout S (DataIdx p P.witnessWords))

omit [Fintype Fp] [Fintype Fq2] [Fintype C] in
/-- At the pruned test, `Decoder.goodChk` is the check `Decoder.good` of the designed prover. -/
theorem Decoder.goodChk_pruned :
    letI := PublicCheck.pruned S
    E.goodChk (Why := Why) D = E.good (Why := Why) D :=
  rfl

end Pruned

end Recovery

end PQZcash.Hinoki.ZK
