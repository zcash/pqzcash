/-
Copyright (c) 2026 Post-Quantum Zcash Contributors.
Released under the Apache License, Version 2.0, or the MIT license, at your option,
as described in the files LICENSE-APACHE and LICENSE-MIT.
-/
module

public import PQZcash.Ledger.BalanceSubset
public import PQZcash.Ledger.IronwoodJoinSplit
import Mathlib.Data.Nat.Find

/-!
# Balance-subset for the Ironwood pool under the IronwoodJoinSplit

A ledger of instances of the IronwoodJoinSplit statement, each annotated with a witness that
satisfies the statement, on top of a pool whose earlier notes are taken as given. For such a
ledger that is valid by consensus, the notes of nonzero value that the transactions of index
at most `t` spend are among the positioned notes that the pool held before transaction `t`,
with multiplicity, or the ledger computes a break (`balanceSubsetOrBreak`).

## The model

A transaction is its list of instances. The pool's tree before transaction `s` has one
entry for each note created so far: the entries given at the start, then the two outputs of
each instance of the first `s` transactions, in order.

Consensus is two rules (`Valid`).

* Every instance's anchor is the root of the pool's tree before some transaction that is
  not after its own.
* The nullifiers that the instances reveal are all different.

## What is taken as given

The entries at the start are the notes that the pool held before the first of these
transactions, with the x-coordinate of each one's commitment. They are annotations, as an
instance's witness is. Nothing is assumed of them here beyond that.
-/

@[expose] public section

namespace PQZcash.Ledger.IronwoodPool
open PQZcash.Statements PQZcash.Vocabulary.RehashedTree PQZcash.Vocabulary.IronwoodJoinSplit
open PQZcash.Ledger.IronwoodJoinSplit
open Orchard.Spec Halo2.Gadgets Halo2.Gadgets.Pasta Halo2.Gadgets.Ecc

variable (params : JoinSplitParams)

/-- An instance of the IronwoodJoinSplit statement that a verifier accepted, annotated with
a witness that satisfies the statement at that instance. -/
structure Instance where
  /-- The primary input. -/
  pub : JoinSplitPrimaryInput
  /-- The auxiliary input. -/
  aux : JoinSplitAuxiliaryInput
  /-- The values that the conditions define. -/
  d : JoinSplitDerived
  /-- The conditions hold. -/
  sat : JoinSplitConditions params pub aux d

variable {params}

/-- The entry of an instance's output `j`. -/
def Instance.output (inst : Instance params) (j : Fin 2) : Entry params where
  note := createdNote params inst.pub inst.aux j
  cmx := inst.pub.cmxNew[j]
  opens := inst.sat.newNoteCommitment j

/-- The entries of an instance's two outputs, in order. -/
def Instance.outputs (inst : Instance params) : List (Entry params) :=
  [inst.output 0, inst.output 1]

/-- A spend: an input of an instance. -/
structure Spend (params : JoinSplitParams) where
  /-- The instance. -/
  inst : Instance params
  /-- The input. -/
  i : Fin 2

/-- The note that a spend spends. -/
def Spend.note (r : Spend params) : Note := spentNote params r.inst.aux r.inst.d r.i

/-- The nullifier that a spend reveals. -/
def Spend.nf (r : Spend params) : Fp := r.inst.pub.nfOld[r.i]

/-- The value of the note that a spend spends. -/
def Spend.value (r : Spend params) : ℕ := r.inst.aux.vOld[r.i]

/-- An instance's two spends, in order. -/
def Instance.spends (inst : Instance params) : List (Spend params) := [⟨inst, 0⟩, ⟨inst, 1⟩]

/-- The pool's entries before transaction `s`: the entries given at the start, then the
outputs of the first `s` transactions. -/
def entriesBefore (initial : List (Entry params)) (txs : List (List (Instance params))) (s : ℕ)
  : List (Entry params) :=
  initial ++ (txs.take s).flatMap fun tx => tx.flatMap Instance.outputs

/-- The spends that the transactions of index at most `t` make, in order. -/
def spendsUpTo (txs : List (List (Instance params))) (t : ℕ) : List (Spend params) :=
  (txs.take (t+1)).flatMap fun tx => tx.flatMap Instance.spends

/-- The spends of nonzero value that the transactions of index at most `t` make, in order. -/
def nonzeroSpendsUpTo (txs : List (List (Instance params))) (t : ℕ) : List (Spend params) :=
  (spendsUpTo txs t).filter fun r => r.value ≠ 0

/-- The root of the pool's tree before transaction `s`, if the pool holds a note. -/
def rootBefore (initial : List (Entry params)) (txs : List (List (Instance params))) (s : ℕ)
  : Option MerkleRehash :=
  treeRoot params.rehashNode 32 0 (leaves params (entriesBefore initial txs s))

/-- The consensus rules for a ledger of instances of the IronwoodJoinSplit statement. -/
structure Valid (initial : List (Entry params)) (txs : List (List (Instance params))) : Prop where
  /-- Every instance's anchor is the root of the pool's tree before some transaction that is
  not after its own. -/
  anchored : ∀ (u : ℕ) (hu : u < txs.length), ∀ inst ∈ txs[u],
    ∃ s ≤ u, rootBefore initial txs s = some inst.pub.rtRehashed
  /-- The nullifiers that the instances reveal are all different. -/
  nullifiers_nodup : ((txs.flatMap fun tx => tx.flatMap Instance.spends).map Spend.nf).Nodup

/-- The pool's entries before a transaction begin with its entries before an earlier one. -/
theorem entriesBefore_eq_append (initial : List (Entry params))
    (txs : List (List (Instance params))) {s t : ℕ} (hst : s ≤ t)
  : ∃ rest, entriesBefore initial txs t = entriesBefore initial txs s ++ rest := by
  refine ⟨((txs.take t).drop s).flatMap fun tx => tx.flatMap Instance.outputs, ?_⟩
  have h : txs.take t = txs.take s ++ (txs.take t).drop s := by
    conv_lhs => rw [← List.take_append_drop s (txs.take t)]
    rw [List.take_take, Nat.min_eq_left hst]
  simp only [entriesBefore, List.append_assoc]
  rw [← List.flatMap_append, ← h]

/-- Every spend that the transactions of index at most `t` make has an anchor: the root of the
pool's tree before some transaction of index at most `t`. -/
theorem exists_anchor {initial : List (Entry params)} {txs : List (List (Instance params))}
    (valid : Valid initial txs) {t : ℕ} {r : Spend params} (hr : r ∈ spendsUpTo txs t)
  : ∃ s, s ≤ t ∧ rootBefore initial txs s = some r.inst.pub.rtRehashed := by
  simp only [spendsUpTo, List.mem_flatMap] at hr
  obtain ⟨tx, htx, inst, hinst, hrinst⟩ := hr
  obtain ⟨u, hu, rfl⟩ := List.mem_iff_getElem.mp htx
  have hu' : u < t+1 ∧ u < txs.length := by simpa [List.length_take] using hu
  have hrw : r.inst = inst := by
    simp only [Instance.spends, List.mem_cons, List.not_mem_nil, or_false] at hrinst
    rcases hrinst with rfl | rfl <;> rfl
  obtain ⟨s, hs, hroot⟩ := valid.anchored u hu'.2 inst (by simpa [List.getElem_take] using hinst)
  exact ⟨s, by omega, hrw ▸ hroot⟩

/-- A balance-subset break: what a ledger computes when its spends are not among its
positioned notes. -/
inductive BalanceBreak (params : JoinSplitParams) where
  /-- A spend that is not pinned. -/
  | pin (c : PinBreak params)
  /-- Two spends of one note with two nullifiers. -/
  | key (c : KeyBindingBreak params)

/-- A spend of nonzero value is pinned to a positioned note of the pool before transaction
`t`, or computes a pinning break. -/
def pinSpend {initial : List (Entry params)} {txs : List (List (Instance params))}
    (valid : Valid initial txs) (t : ℕ) (r : Spend params) (hr : r ∈ nonzeroSpendsUpTo txs t)
  : PinBreak params ⊕
      { j : Fin ((entriesBefore initial txs t).map Entry.note).length //
        ((entriesBefore initial txs t).map Entry.note)[j] = r.note } :=
  have hmem : r ∈ spendsUpTo txs t ∧ r.value ≠ 0 := by
    simpa [nonzeroSpendsUpTo] using hr
  have hex := exists_anchor valid hmem.1
  let s := Nat.find hex
  have hs : s ≤ t ∧ rootBefore initial txs s = some r.inst.pub.rtRehashed := Nat.find_spec hex
  have hv : r.inst.aux.vOld[r.i] ≠ 0 := fun h => hmem.2 (by simp [Spend.value, h])
  match pinOrBreak params (entriesBefore initial txs s) r.inst.sat r.i hv hs.2 with
  | .inl c => .inl c
  | .inr ⟨k, hk⟩ =>
      have hlt : k.val < (entriesBefore initial txs t).length := by
        obtain ⟨rest, hrest⟩ := entriesBefore_eq_append initial txs hs.1
        rw [hrest, List.length_append]
        omega
      .inr ⟨⟨k.val, by simpa using hlt⟩, by
        obtain ⟨rest, hrest⟩ := entriesBefore_eq_append initial txs hs.1
        have hget : (entriesBefore initial txs t)[k.val]'hlt
            = (entriesBefore initial txs s)[k] := by
          simp [hrest, List.getElem_append_left k.isLt]
        simp only [List.getElem_map, Fin.getElem_fin]
        rw [hget]
        exact hk⟩

/-- Two different spends of nonzero value reveal different nullifiers. -/
theorem nf_ne {initial : List (Entry params)} {txs : List (List (Instance params))}
    (valid : Valid initial txs) {t : ℕ} {i i' : Fin (nonzeroSpendsUpTo txs t).length}
    (hne : i ≠ i')
  : (nonzeroSpendsUpTo txs t)[i].nf ≠ (nonzeroSpendsUpTo txs t)[i'].nf := by
  have hsub : (spendsUpTo txs t).Sublist
      (txs.flatMap fun tx => tx.flatMap Instance.spends) := by
    conv_rhs => rw [← List.take_append_drop (t+1) txs, List.flatMap_append]
    exact List.sublist_append_left _ _
  have hnodup : ((nonzeroSpendsUpTo txs t).map Spend.nf).Nodup :=
    valid.nullifiers_nodup.sublist ((List.filter_sublist.trans hsub).map Spend.nf)
  intro heq
  apply hne
  have h := (List.Nodup.getElem_inj_iff hnodup (i := i.val) (j := i'.val)
    (hi := by simp) (hj := by simp)).mp (by simpa using heq)
  exact Fin.ext h

/-- The spend at a position of the list of spends of nonzero value is pinned, or computes a
balance-subset break. -/
def pinAt {initial : List (Entry params)} {txs : List (List (Instance params))}
    (valid : Valid initial txs) (t : ℕ) (i : Fin (nonzeroSpendsUpTo txs t).length)
  : BalanceBreak params ⊕
      MultiPool.Pinned Spend.note (nonzeroSpendsUpTo txs t)
        ((entriesBefore initial txs t).map Entry.note) i :=
  let pinned : PinBreak params ⊕
      { j : Fin ((entriesBefore initial txs t).map Entry.note).length //
        ((entriesBefore initial txs t).map Entry.note)[j] = (nonzeroSpendsUpTo txs t)[i].note } :=
    pinSpend valid t (nonzeroSpendsUpTo txs t)[i] (List.getElem_mem _)
  match pinned with
  | .inl c => .inl (.pin c)
  | .inr a => .inr a

/-- **Balance-subset for the Ironwood pool under the IronwoodJoinSplit, or a break.** For a
valid ledger, the notes of nonzero value that the transactions of index at most `t` spend
are among the positioned notes that the pool held before transaction `t`, with multiplicity.
Otherwise the ledger computes a pinning break, or two sets of keys for one address. -/
def balanceSubsetOrBreak {initial : List (Entry params)} {txs : List (List (Instance params))}
    (valid : Valid initial txs) (t : ℕ)
  : BalanceBreak params ⊕'
      ((↑((nonzeroSpendsUpTo txs t).map Spend.note) : Multiset Note)
        ≤ ↑((entriesBefore initial txs t).map Entry.note)) :=
  MultiPool.balanceSubsetOrBreak Spend.note (nonzeroSpendsUpTo txs t)
    ((entriesBefore initial txs t).map Entry.note)
    (pinAt valid t)
    (fun i i' a a' hne heq =>
      have hnote : (nonzeroSpendsUpTo txs t)[i].note = (nonzeroSpendsUpTo txs t)[i'].note :=
        a.2.symm.trans (heq ▸ a'.2)
      let nullifiers : KeyBindingBreak params ⊕'
          ((nonzeroSpendsUpTo txs t)[i].nf = (nonzeroSpendsUpTo txs t)[i'].nf) :=
        nullifierEqOrBreak params (nonzeroSpendsUpTo txs t)[i].inst.sat
          (nonzeroSpendsUpTo txs t)[i'].inst.sat (nonzeroSpendsUpTo txs t)[i].i
          (nonzeroSpendsUpTo txs t)[i'].i hnote
      match nullifiers with
      | .inl c => .key c
      | .inr hnf => absurd hnf (nf_ne valid hne))

end PQZcash.Ledger.IronwoodPool
