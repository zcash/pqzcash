/-
Copyright (c) 2026 Zcash Protocol Developers.
Released under the Apache License, Version 2.0, or the MIT license, at your option,
as described in the files LICENSE-APACHE and LICENSE-MIT.
-/
module

public import PQZcash.Ledger.Balance
public import PQZcash.Ledger.IronwoodPool
public import Mathlib.Data.List.Forall2

/-!
# The Ironwood pool in the model's ledger

`PQZcash/Ledger/IronwoodPool.lean` has a ledger of the Ironwood pool's own. Its descriptions
carry instances and witnesses. `PQZcash/Ledger/Model.lean` has the ledger that balance
integrity is stated over. A description of the model's ledger is a view: its statement, the
notes that it spends and creates, and its nullifiers. This file relates the two for the
Ironwood pool, in two results.

## Balance-subset

The two ledgers *agree on the Ironwood pool* (`Agrees`) when they have the same transactions
at the same heights, and each transaction spends and creates the same notes in the Ironwood
pool in both. Agreement is a hypothesis. It says that the model's descriptions for the pool
are views of the pool's descriptions.

If the ledgers agree, the pool's result carries over. The model's ledger has Balance-subset
for the Ironwood pool, or the pool's ledger computes a break. This is `balanceSubsetOrBreak`.
The hypotheses are those of the pool's result: its ledger is valid by consensus, and its
Actions' spends have Balance-subset.

## Conservation

`ironwoodJoinSplitDescription` is the model's view of an instance of the IronwoodJoinSplit
statement. A bundle of such descriptions (`ironwoodJoinSplitBundle`) declares, for the Ironwood
pool, the sum of its instances' balance values, and zero for every other pool. Such a bundle
conserves value (`ironwoodJoinSplitBundle_conserves`), because the statement has balance over
the integers as a condition.

How the interim protocol's transaction format gives a bundle its balance value is not settled.
The sum of the instances' values is what this file takes.

## What this does not give

Balance integrity of a ledger needs Balance-subset for every shielded pool, and conservation for
every bundle (`Balance.balanceIntegrityBefore_of_balanceSubset`). For the Ironwood pool, this file
has the first or a break, under the hypotheses above. It has the second for bundles of
IronwoodJoinSplit descriptions. A ledger of the interim protocol also has bundles of the
recovery statements, which spend notes of the other pools and do not create any note.
Nothing here is about those, or about the other pools.
-/

@[expose] public section

namespace PQZcash.Ledger.IronwoodBalance
open PQZcash.Statements.IronwoodJoinSplit PQZcash.Vocabulary.IronwoodJoinSplit
open PQZcash.Ledger.IronwoodJoinSplit PQZcash.Ledger.IronwoodPool
open Orchard.Spec Halo2.Gadgets Halo2.Gadgets.Pasta Halo2.Gadgets.Ecc

variable {params : JoinSplitParams}

/-- The value of a note. The notes here are those of the witnesses, so it is an annotated
value. -/
def noteValue (n : Note) : ℕ := n.v.val

/-- A spend as a positioned note: the note that it spends, at the position that its witness
gives. -/
def positionedSpend (r : Spend params) : Model.Positioned Note := ⟨r.pos, r.note⟩

/-- The value of a spend's note is the value of the spend. -/
theorem noteValue_note (r : Spend params) : noteValue r.note = r.value := by
  cases r <;> rfl

/-! ## Agreement -/

/-- A transaction of the model's ledger and one of the pool's ledger agree on the Ironwood
pool: they have one height, and the model's transaction spends and creates in the pool the
notes that the pool's transaction does. -/
structure TxAgrees (tx : Model.Tx Note Fp) (ptx : Tx params) : Prop where
  /-- The heights are equal. -/
  height : tx.height = ptx.height
  /-- The spends from the Ironwood pool are the same, in order. -/
  spends : tx.spends .ironwood
    = (ptx.descriptions.flatMap Description.spends).map positionedSpend
  /-- The notes created in the Ironwood pool are the same, in order. -/
  created : tx.createdNotes .ironwood
    = (ptx.descriptions.flatMap Description.outputs).map CreatedNote.note

/-- The model's ledger and the pool's ledger agree on the Ironwood pool: they have the same
number of transactions, and the transactions agree in order. -/
def Agrees (ledger : Model.TxLedger Note Fp) (txs : List (Tx params)) : Prop :=
  List.Forall₂ TxAgrees ledger txs

variable {ledger : Model.TxLedger Note Fp} {txs : List (Tx params)}

/-- Ledgers that agree have the same number of transactions. -/
theorem Agrees.length_eq (h : Agrees ledger txs) : ledger.length = txs.length :=
  List.Forall₂.length_eq h

/-- Prefixes of ledgers that agree also agree. -/
theorem Agrees.take (h : Agrees ledger txs) (n : ℕ) : Agrees (ledger.take n) (txs.take n) :=
  List.forall₂_take n h

/-- Transactions at one index of ledgers that agree have one height. -/
theorem Agrees.height_eq (h : Agrees ledger txs) {i : ℕ} (hi : i < ledger.length)
    (hi₂ : i < txs.length)
  : ledger[i].height = txs[i].height :=
  (List.Forall₂.get h hi hi₂).height

/-- Ledgers that agree spend the same positioned notes from the Ironwood pool. -/
theorem Agrees.spends (h : Agrees ledger txs)
  : Effects.spends ledger .ironwood
      = (txs.flatMap fun tx => tx.descriptions.flatMap Description.spends).map
        positionedSpend := by
  have h₂ : List.Forall₂ TxAgrees ledger txs := h
  clear h
  induction h₂ with
  | nil => rfl
  | cons hab _ ih =>
      simp only [Effects.spends, List.flatMap_cons, List.map_append] at ih ⊢
      rw [hab.spends, ih]

/-- Ledgers that agree create the same notes in the Ironwood pool. -/
theorem Agrees.createdNotes (h : Agrees ledger txs)
  : Effects.createdNotes ledger .ironwood
      = (txs.flatMap fun tx => tx.descriptions.flatMap Description.outputs).map
        CreatedNote.note := by
  have h₂ : List.Forall₂ TxAgrees ledger txs := h
  clear h
  induction h₂ with
  | nil => rfl
  | cons hab _ ih =>
      simp only [Effects.createdNotes, List.flatMap_cons, List.map_append] at ih ⊢
      rw [hab.created, ih]

/-- The blocks before a height, of ledgers that agree, also agree. -/
theorem Agrees.blocksBefore (h : Agrees ledger txs) (k : ℕ)
  : Agrees (Effects.blocksBefore ledger k) (blocksBefore txs k) := by
  have h₂ : List.Forall₂ TxAgrees ledger txs := h
  clear h
  induction h₂ with
  | nil => exact List.Forall₂.nil
  | cons hab _ ih =>
      simp only [Agrees, Effects.blocksBefore, IronwoodPool.blocksBefore, List.takeWhile_cons,
        hab.height] at ih ⊢
      split
      · exact List.Forall₂.cons hab ih
      · exact List.Forall₂.nil

/-- For ledgers that agree, the model's spends of nonzero value from the Ironwood pool are
the pool's. -/
theorem Agrees.nonZeroSpends (h : Agrees ledger txs) (i : ℕ)
  : Effects.nonZeroSpends noteValue ledger .ironwood (i+1)
      = ↑((nonzeroSpendsUpTo txs i).map positionedSpend) := by
  have hpred
    : ((fun s : Model.Positioned Note => decide (noteValue s.note ≠ 0)) ∘ positionedSpend)
      = fun r : Spend params => decide (r.value ≠ 0) := by
    funext r
    simp [positionedSpend, noteValue_note]
  rw [Effects.nonZeroSpends, (h.take (i+1)).spends, List.filter_map, hpred]
  rfl

/-- For ledgers that agree, the model's positioned outputs of the blocks before a height are
the pool's created notes before that height, at their positions. -/
theorem Agrees.positionedOutputs (h : Agrees ledger txs) (k : ℕ)
  : Effects.positionedOutputs (Effects.blocksBefore ledger k) .ironwood
      = Effects.positioned ((createdBefore txs k).map CreatedNote.note) := by
  rw [Effects.positionedOutputs, (h.blocksBefore k).createdNotes]
  rfl

/-- **Balance-subset of the model's ledger for the Ironwood pool, or a break.** Take a ledger
of the pool's model, and a ledger of the model that agrees with it on the Ironwood pool.
Suppose that the pool's ledger is valid by consensus, and that its Actions' spends have
Balance-subset. Then either:

* the model's ledger has Balance-subset for the Ironwood pool; or
* the pool's ledger computes a break. -/
def balanceSubsetOrBreak {activation : ℕ} (valid : Valid activation txs)
    (hactions : ActionsBalanceSubset txs) (hagree : Agrees ledger txs)
  : BalanceBreak params ⊕' BalanceSubset noteValue ledger .ironwood :=
  match BalanceSubset.collect (B := BalanceBreak params)
      (fun t : Fin txs.length => IronwoodPool.balanceSubsetOrBreak valid hactions t.isLt) with
  | .inl b => .inl b
  | .inr hall =>
      .inr (by
        intro i hi
        have hi₂ : i < txs.length := hagree.length_eq ▸ hi
        rw [hagree.nonZeroSpends i, hagree.height_eq hi hi₂, hagree.positionedOutputs]
        exact hall ⟨i, hi₂⟩)

/-! ## Conservation -/

/-- The model's view of an instance of the IronwoodJoinSplit statement: its statement, its
two spends at their positions, its two nullifiers, and its two created notes. -/
def ironwoodJoinSplitDescription (inst : Instance params) : Model.Description Note Fp where
  statement := .ironwoodJoinSplit
  spends := inst.spends.map positionedSpend
  nullifiers := inst.spends.map Spend.nf
  outputs := inst.outputs.map CreatedNote.note

/-- A bundle of IronwoodJoinSplit descriptions: the views of a list of instances. For the
Ironwood pool it declares the sum of the instances' balance values, and for every other pool
it declares zero. -/
def ironwoodJoinSplitBundle (insts : List (Instance params)) : Model.Bundle Note Fp where
  descriptions := insts.map ironwoodJoinSplitDescription
  poolBalance
    | .ironwood => (insts.map fun inst => (inst.pub.ironwoodPoolBalance : ℤ)).sum
    | _ => 0

/-- The notes that a bundle of IronwoodJoinSplit descriptions creates in a pool: its instances'
created notes for the Ironwood pool, and none for any other pool. -/
theorem createdNotes_ironwoodJoinSplitBundle (insts : List (Instance params))
    (p : Model.ShieldedPool)
  : (ironwoodJoinSplitBundle insts).createdNotes p
      = if p = .ironwood then insts.flatMap fun inst => inst.outputs.map CreatedNote.note
        else [] := by
  induction insts with
  | nil => simp [ironwoodJoinSplitBundle, Model.Bundle.createdNotes]
  | cons inst L ih =>
      have hstep : (ironwoodJoinSplitBundle (inst :: L)).createdNotes p
          = (if some Model.ShieldedPool.ironwood = some p then inst.outputs.map CreatedNote.note
              else [])
            ++ (ironwoodJoinSplitBundle L).createdNotes p := rfl
      rw [hstep, ih]
      cases p <;> simp

/-- The spends that a bundle of IronwoodJoinSplit descriptions makes from a pool: its instances'
spends for the Ironwood pool, and none for any other pool. -/
theorem spends_ironwoodJoinSplitBundle (insts : List (Instance params)) (p : Model.ShieldedPool)
  : (ironwoodJoinSplitBundle insts).spends p
      = if p = .ironwood then insts.flatMap fun inst => inst.spends.map positionedSpend
        else [] := by
  induction insts with
  | nil => simp [ironwoodJoinSplitBundle, Model.Bundle.spends]
  | cons inst L ih =>
      have hstep : (ironwoodJoinSplitBundle (inst :: L)).spends p
          = (if some Model.ShieldedPool.ironwood = some p then inst.spends.map positionedSpend
              else [])
            ++ (ironwoodJoinSplitBundle L).spends p := rfl
      rw [hstep, ih]
      cases p <;> simp

/-- The notes that an instance creates have the values `v^new_0` and `v^new_1`. -/
theorem sum_noteValue_outputs (inst : Instance params)
  : ((inst.outputs.map CreatedNote.note).map noteValue).sum
      = (inst.aux.vNew[0] : ℕ) + inst.aux.vNew[1] := rfl

/-- The notes that an instance spends have the values `v^old_0` and `v^old_1`. -/
theorem sum_noteValue_spends (inst : Instance params)
  : (((inst.spends.map positionedSpend).map Model.Positioned.note).map noteValue).sum
      = (inst.aux.vOld[0] : ℕ) + inst.aux.vOld[1] := rfl

/-- **A bundle of IronwoodJoinSplit descriptions conserves value.** For each shielded pool, the
net value that it takes from the pool, in annotated values, is the balance value that it
declares. For the Ironwood pool that is the statement's balance condition, summed over the
instances. The bundle does not spend from any other pool or create notes in one. -/
theorem ironwoodJoinSplitBundle_conserves (insts : List (Instance params))
  : (ironwoodJoinSplitBundle insts).Conserves noteValue := by
  intro p
  rw [Model.Bundle.shieldedDelta, Model.Bundle.spentNotes, createdNotes_ironwoodJoinSplitBundle,
    spends_ironwoodJoinSplitBundle]
  cases p
  case ironwood =>
    rw [ite_eq_left rfl, ite_eq_left rfl]
    induction insts with
    | nil => simp [ironwoodJoinSplitBundle]
    | cons inst L ih =>
        have hbal := inst.sat.balance
        simp only [ironwoodJoinSplitBundle, List.flatMap_cons, List.map_append, List.sum_append,
          List.map_cons, List.sum_cons] at ih ⊢
        rw [sum_noteValue_outputs, sum_noteValue_spends]
        push_cast at ih ⊢
        linarith
  all_goals simp [ironwoodJoinSplitBundle]

end PQZcash.Ledger.IronwoodBalance
