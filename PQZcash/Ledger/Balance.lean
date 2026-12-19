/-
Copyright (c) 2026 Post-Quantum Zcash Contributors.
Released under the Apache License, Version 2.0, or the MIT license, at your option,
as described in the files LICENSE-APACHE and LICENSE-MIT.
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith

/-!
# Multi-pool balance integrity

The ledger has a transparent pool and four shielded pools. *Balance integrity* after a
prefix of the ledger says three things: each shielded pool's balance is non-negative, the
transparent pool's balance is non-negative, and all the balances sum to the issuance so
far, less the value removed from circulation. It generalizes the two-pool property of the Ironwood formalization, which has one
shielded pool.

## A witness-annotated ledger

The model is the one that the Ironwood formalization uses for its ledger games. A
transaction has bundles, and a bundle is a list of descriptions. A description is an instance
of a statement that a verifier accepted, annotated with a witness that satisfies the
statement at that instance. The annotations are not part of the
public ledger, and they are not a function of it: a commitment hides its opening. They are
what the knowledge-soundness extractor of the statement's proof system returns from the
prover's run. So the property here is stated for ledgers that already carry their
witnesses, and it says nothing by itself about ledgers that carry only proofs.

Connecting the two is knowledge soundness, and not soundness: the arguments use the
witness, and not only that one exists. An extractor is a computable function from a
prover's run to a witness or to a failure. The arguments about this model are computable
reductions too, from a violation to a break as data. So the connection is made by composing
functions, one proof system at a time, and the probabilities are taken once, at the end.
That composition is not here.

## Which balances

The transparent balance is the declared one, and consensus keeps it non-negative.

A shielded pool's balance is the *annotated* one: the values of the notes created in the
pool, less the values of the notes spent from it, where the values are those in the
annotations. The declared balances that the turnstiles keep non-negative are another
quantity. A spend of a counterfeit note of a closed pool leaves every declared balance as
it should be. In annotated balances it lowers the closed pool's balance by the note's value,
with no note created to match. That makes the balance negative at once if the pool has too
little left. Otherwise it does so only if enough of the pool's other notes are spent later.
So the clause for each pool is the one that such a spend can violate, though not necessarily
when it is made.

A stronger condition would exclude such a spend when it is made: that a pool's spends are
among the notes created in it by then, with multiplicity. It is the condition under
[Non-negativity](#non-negativity), and it implies the clause. It is not proved here. The
arguments for each statement have to establish it, and balance integrity needs conservation
as well.

## Statements, proof systems, and lifetimes

Each description is an instance of a `Statement`. A statement here is a statement
as deployed: it has one proof system, at most one pool that it spends notes from, at most
one that it creates notes in, and a `Lifetime`, the block heights from which it is accepted
and, if applicable, from which it is turned off. Every statement has a height at which it is
turned on, as in Zcash's history. `LifetimesRespected` is the consensus rule that each description
is an instance of a statement, and the transaction's height occurs within that statement's
lifetime.

The lifetimes matter to the arguments and not to this definition. What an extractor's
annotation certifies depends on the proof system, as does the adversary against which it
certifies it. A discrete-logarithm-breaking adversary is assumed to exist only after the
statements whose proof systems it breaks are turned off.

## Bundles and value balances

The structure is that of the extensible transaction format of ZIP 248. A bundle declares a
balance value for each shielded pool that it involves: the net value that leaves that pool.
A Sapling, Orchard, or Ironwood bundle involves one pool. A bundle of a ToIronwood statement
involves two, the pool that it spends from and the Ironwood pool. A bundle's value pool
delta is the sum of its balance values, and a transaction balances when the net value that
it adds to the transparent pool is the sum of its bundles' deltas (`Tx.Balances`).

How a ToIronwood bundle's two balance values are encoded in that format is not settled.

Balance integrity is about how much value each pool holds, and not about who holds it within
a pool. So the format's transparent, coinbase, and fee bundles are not modelled as bundles:
the transparent pool's delta is one declared value for the transaction. What is modelled is
ZIP 233's `zip233_amount`, the value that a transaction removes from circulation, since it
enters no pool and so changes the total.

## Block heights and issuance

A transaction has the height of its block. From one transaction to the next the height
stays the same or goes up by one (`HeightsStep`), so heights do not decrease
(`heightsMonotone_of_heightsStep`). Every block has a transaction, its coinbase, so no
height is skipped.

Issuance is a function from a block height to the value issued in that block. Value removed
from circulation is subtracted from the total, and is not netted against issuance here. It is
credited to the transparent pool at the transactions where the height goes up, and the
first transaction of the ledger counts as one. So each block's issuance is credited once,
and the issuance so far is that of the blocks so far (`sum_creditsFrom_none`).

## What is here

The definitions, and the two deterministic halves of the property. If every transaction
conserves value, then the balances sum to the issuance after every prefix
(`sum_balances_eq_issuance`). A transaction conserves value when each of its bundles does and
it balances (`Tx.conserves_of_bundles`). And if a pool's spends are covered by the notes
created in it by then, its balance is non-negative (`shieldedBalance_nonneg`).
`balanceIntegrityAt_of_covered` puts them together. That each statement conserves value, and that
its spends are covered or compute a break, are what the security arguments have to show,
and they are not here.
-/

@[expose] public section

namespace PQZcash.Ledger.MultiPool

/-- A shielded pool. -/
inductive ShieldedPool where
  | sprout
  | sapling
  | orchard
  | ironwood
deriving DecidableEq, Repr

/-- The shielded pools, as a list, so that a sum over them is a sum of a list. -/
def ShieldedPool.all : List ShieldedPool := [.sprout, .sapling, .orchard, .ironwood]

/-- Every shielded pool is in the list. -/
theorem ShieldedPool.mem_all (p : ShieldedPool) : p ∈ ShieldedPool.all := by
  cases p <;> simp [ShieldedPool.all]

/-- A proof system, in the ordinary sense. It says which knowledge-soundness extractor
returns a description's annotation, and for which adversaries. -/
inductive ProofSystem where
  | bctv14
  | groth16
  | halo2
  /-- The interim protocol's proof system. -/
  | interim
deriving DecidableEq, Repr

/-- A statement as deployed: each has one proof system and a lifetime, and at most one pool
that it spends notes from and one that it creates notes in. A statement that was deployed
under two proof systems, or for two pools, is two entries: the Sprout JoinSplit under BCTV14
and under Groth16, and the Action statement in the Orchard pool and in the Ironwood pool. -/
inductive Statement where
  /-- The Sprout JoinSplit statement, proved with BCTV14. -/
  | sproutJoinSplitBCTV14
  /-- The Sprout JoinSplit statement, proved with Groth16. -/
  | sproutJoinSplitGroth16
  /-- Sapling's Spend statement, which spends one note and creates none. -/
  | saplingSpend
  /-- Sapling's Output statement, which creates one note and spends none. -/
  | saplingOutput
  /-- The Action statement in the Orchard pool. -/
  | orchardAction
  /-- The Action statement in the Ironwood pool. -/
  | ironwoodAction
  | ironwoodJoinSplit
  | sproutToIronwood
  | saplingToIronwood
  | orchardToIronwood
deriving DecidableEq, Repr

/-- A statement's proof system. -/
def Statement.proofSystem : Statement → ProofSystem
  | .sproutJoinSplitBCTV14 => .bctv14
  | .sproutJoinSplitGroth16 | .saplingSpend | .saplingOutput => .groth16
  | .orchardAction | .ironwoodAction => .halo2
  | .ironwoodJoinSplit | .sproutToIronwood | .saplingToIronwood | .orchardToIronwood => .interim

/-- A statement's input pool: the pool that it spends notes from, if it spends any. Sapling's
Output statement spends none. -/
def Statement.inputPool : Statement → Option ShieldedPool
  | .sproutJoinSplitBCTV14 | .sproutJoinSplitGroth16 | .sproutToIronwood => some .sprout
  | .saplingSpend | .saplingToIronwood => some .sapling
  | .saplingOutput => none
  | .orchardAction | .orchardToIronwood => some .orchard
  | .ironwoodAction | .ironwoodJoinSplit => some .ironwood

/-- A statement's output pool: the pool that it creates notes in, if it creates any. It is
the input pool, except that Sapling's Spend statement creates none, and that a ToIronwood
statement's output pool is the Ironwood pool. -/
def Statement.outputPool : Statement → Option ShieldedPool
  | .sproutJoinSplitBCTV14 | .sproutJoinSplitGroth16 => some .sprout
  | .saplingOutput => some .sapling
  | .saplingSpend => none
  | .orchardAction => some .orchard
  | .ironwoodAction | .ironwoodJoinSplit | .sproutToIronwood | .saplingToIronwood
  | .orchardToIronwood => some .ironwood

/-- A description, annotated: the statement of which it is an accepted instance, the notes
that it spends and the notes that it creates, as the witness that annotates it has them, and
the nullifiers that it reveals, which are public. The notes spent are in the statement's
input pool and the notes created in its output pool. A statement with no input pool spends
none, and one with no output pool creates none.

This is the view of an instance and its witness that balance consumes. A statement's
instance and witness have more in them, and what it means for the witness to satisfy the
statement is specified with each statement. -/
structure Description (N NF : Type) where
  statement : Statement
  spends : List N
  nullifiers : List NF
  outputs : List N

/-- A bundle: a list of descriptions, with the pool balance values that it declares. The
descriptions need not be instances of one statement: a Sapling bundle has Spend descriptions
and Output descriptions. A pool's balance value is the net value that leaves that pool, as
in the protocol specification, and it is zero for a pool that the bundle does not touch. -/
structure Bundle (N NF : Type) where
  descriptions : List (Description N NF)
  poolBalance : ShieldedPool → ℤ

/-- A transaction: the height of the block that holds it, its bundles, the net value that it
adds to the transparent pool, which is declared, and the value that it removes from
circulation, which is ZIP 233's `zip233_amount`. Issuance is not in it. -/
structure Tx (N NF : Type) where
  height : ℕ
  bundles : List (Bundle N NF)
  transparentDelta : ℤ
  zip233Amount : ℕ

/-- A ledger: a list of transactions. -/
abbrev TxLedger (N NF : Type) := List (Tx N NF)

variable {N NF : Type}

/-- The notes that a bundle spends from a pool. -/
def Bundle.spentNotes (b : Bundle N NF) (p : ShieldedPool) : List N :=
  b.descriptions.flatMap fun d => if d.statement.inputPool = some p then d.spends else []

/-- The nullifiers that a bundle reveals for a pool. -/
def Bundle.nullifiers (b : Bundle N NF) (p : ShieldedPool) : List NF :=
  b.descriptions.flatMap fun d => if d.statement.inputPool = some p then d.nullifiers else []

/-- The notes that a bundle creates in a pool. -/
def Bundle.createdNotes (b : Bundle N NF) (p : ShieldedPool) : List N :=
  b.descriptions.flatMap fun d => if d.statement.outputPool = some p then d.outputs else []

/-- The notes that a transaction spends from a pool. -/
def Tx.spentNotes (tx : Tx N NF) (p : ShieldedPool) : List N :=
  tx.bundles.flatMap fun b => b.spentNotes p

/-- The nullifiers that a transaction reveals for a pool. -/
def Tx.nullifiers (tx : Tx N NF) (p : ShieldedPool) : List NF :=
  tx.bundles.flatMap fun b => b.nullifiers p

/-- The notes that a transaction creates in a pool. -/
def Tx.createdNotes (tx : Tx N NF) (p : ShieldedPool) : List N :=
  tx.bundles.flatMap fun b => b.createdNotes p

/-- The notes that a ledger spends from a pool, in order. -/
def spentNotes (ledger : TxLedger N NF) (p : ShieldedPool) : List N :=
  ledger.flatMap fun tx => tx.spentNotes p

/-- The nullifiers that a ledger reveals for a pool, in order: the pool's nullifier set. -/
def nullifiers (ledger : TxLedger N NF) (p : ShieldedPool) : List NF :=
  ledger.flatMap fun tx => tx.nullifiers p

/-- The notes that a ledger creates in a pool, in order. -/
def createdNotes (ledger : TxLedger N NF) (p : ShieldedPool) : List N :=
  ledger.flatMap fun tx => tx.createdNotes p

/-! ## Block heights and issuance -/

/-- The block heights of a ledger's transactions, in order. -/
def heights (ledger : TxLedger N NF) : List ℕ := ledger.map fun tx => tx.height

/-- The consensus rule on block heights: from one transaction to the next, the height stays
the same or goes up by one. -/
def HeightsStep (ledger : TxLedger N NF) : Prop :=
  (heights ledger).IsChain fun a b => b = a ∨ b = a+1

/-- Block heights do not decrease along the ledger. -/
def HeightsMonotone (ledger : TxLedger N NF) : Prop :=
  (heights ledger).Pairwise (· ≤ ·)

/-- Heights that step by zero or one do not decrease. -/
theorem heightsMonotone_of_heightsStep {ledger : TxLedger N NF} (h : HeightsStep ledger)
  : HeightsMonotone ledger :=
  List.IsChain.pairwise (h.imp fun a b hab => by omega)

/-- The issuance credited at a transaction of height `h`, given the height of the transaction
before it, if there is one. It is the issuance of block `h` if `h` is the first height or is
above the previous one, and zero otherwise. -/
def credit (issuance : ℕ → ℕ) (prev : Option ℕ) (h : ℕ) : ℕ :=
  match prev with
  | none => issuance h
  | some k => if k < h then issuance h else 0

/-- The issuance credited at each transaction, from the list of heights and the height
before the first of them, if there is one. -/
def creditsFrom (issuance : ℕ → ℕ) : Option ℕ → List ℕ → List ℕ
  | _, [] => []
  | prev, h :: hs => credit issuance prev h :: creditsFrom issuance (some h) hs

/-- In a list of heights that step by zero or one, the last is at least the first. -/
theorem le_getLast_of_isChain
  : ∀ (k : ℕ) (hs : List ℕ),
    (k :: hs).IsChain (fun a b => b = a ∨ b = a+1) → k ≤ (k :: hs).getLast (by simp)
  | _, [], _ => by simp
  | k, h :: hs, hc => by
      have ih := le_getLast_of_isChain h hs (List.IsChain.of_cons hc)
      have hstep := List.IsChain.rel hc
      rw [List.getLast_cons_cons]
      omega

/-- After a transaction of height `k`, the credits for heights that step by zero or one sum
to the issuance of the blocks above `k`, up to the last height. -/
theorem sum_creditsFrom_some (issuance : ℕ → ℕ)
  : ∀ (k : ℕ) (hs : List ℕ),
    (k :: hs).IsChain (fun a b => b = a ∨ b = a+1) →
      (creditsFrom issuance (some k) hs).sum
        = ∑ h ∈ Finset.Ioc k ((k :: hs).getLast (by simp)), issuance h
  | _, [], _ => by simp [creditsFrom]
  | k, h :: hs, hc => by
      have hc' := List.IsChain.of_cons hc
      have ih := sum_creditsFrom_some issuance h hs hc'
      have hle := le_getLast_of_isChain h hs hc'
      rw [List.getLast_cons_cons, creditsFrom, List.sum_cons, ih]
      rcases List.IsChain.rel hc with rfl | rfl
      · simp [credit]
      · rw [← Finset.sum_Ioc_consecutive issuance (Nat.le_succ k) hle]
        simp [credit]

/-- **Each block's issuance is credited once.** For heights that step by zero or one, the
credits sum to the issuance of the blocks from the first height to the last. -/
theorem sum_creditsFrom_none (issuance : ℕ → ℕ) (h : ℕ) (hs : List ℕ)
    (hc : (h :: hs).IsChain fun a b => b = a ∨ b = a+1)
  : (creditsFrom issuance none (h :: hs)).sum
      = ∑ x ∈ Finset.Icc h ((h :: hs).getLast (by simp)), issuance x := by
  rw [creditsFrom, List.sum_cons, sum_creditsFrom_some issuance h hs hc,
    ← Finset.sum_Ioc_add_eq_sum_Icc (le_getLast_of_isChain h hs hc)]
  simp [credit, add_comm]

section Value

variable (value : N → ℕ)

/-- The net value that a bundle adds to a shielded pool, in annotated values. -/
def Bundle.shieldedDelta (b : Bundle N NF) (p : ShieldedPool) : ℤ :=
  (((b.createdNotes p).map value).sum : ℤ) - ((b.spentNotes p).map value).sum

/-- A bundle conserves value: for each shielded pool, the net value that it takes from the
pool, in annotated values, is the pool balance value that it declares. This is what the
argument for a bundle's statements has to establish. -/
def Bundle.Conserves (b : Bundle N NF) : Prop :=
  ∀ p : ShieldedPool, b.shieldedDelta value p = -b.poolBalance p

/-- A bundle's value pool delta: the net value that it adds to the transparent transaction
value pool, which is the sum of the pool balance values that it declares. -/
def Bundle.valuePoolDelta (b : Bundle N NF) : ℤ := (ShieldedPool.all.map b.poolBalance).sum

/-- The consensus rule that a transaction balances: the net value that it adds to the
transparent pool, and the value that it removes from circulation, sum to its bundles' value
pool deltas. -/
def Tx.Balances (tx : Tx N NF) : Prop :=
  tx.transparentDelta + tx.zip233Amount = (tx.bundles.map Bundle.valuePoolDelta).sum

/-- The net value that a transaction adds to a shielded pool, in annotated values. -/
def Tx.shieldedDelta (tx : Tx N NF) (p : ShieldedPool) : ℤ :=
  (((tx.createdNotes p).map value).sum : ℤ) - ((tx.spentNotes p).map value).sum

/-- A transaction conserves value: what it adds to the shielded pools and to the
transparent pool, and what it removes from circulation, sum to zero. -/
def Tx.Conserves (tx : Tx N NF) : Prop :=
  (ShieldedPool.all.map (tx.shieldedDelta value)).sum + tx.transparentDelta + tx.zip233Amount = 0

/-- What a list of bundles adds to a pool is the sum of what each adds. -/
theorem sum_shieldedDelta (L : List (Bundle N NF)) (p : ShieldedPool)
  : (((L.flatMap fun b => b.createdNotes p).map value).sum : ℤ)
      - ((L.flatMap fun b => b.spentNotes p).map value).sum
    = (L.map fun b => b.shieldedDelta value p).sum := by
  induction L with
  | nil => simp
  | cons b L ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
        List.sum_cons, Bundle.shieldedDelta] at ih ⊢
      push_cast
      linarith

/-- The pool balance values that conserving bundles declare cancel what the bundles add to
the pools. -/
theorem sum_deltas_add_valuePoolDeltas
  : ∀ (L : List (Bundle N NF)), (∀ b ∈ L, b.Conserves value) →
      (ShieldedPool.all.map fun p => (L.map fun b => b.shieldedDelta value p).sum).sum
        + (L.map Bundle.valuePoolDelta).sum = 0
  | [], _ => by simp [ShieldedPool.all]
  | b :: L, h => by
      have ih := sum_deltas_add_valuePoolDeltas L fun b' hb' => h b' (List.mem_cons_of_mem _ hb')
      have hb := h b List.mem_cons_self
      have h₁ := hb .sprout
      have h₂ := hb .sapling
      have h₃ := hb .orchard
      have h₄ := hb .ironwood
      simp only [ShieldedPool.all, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Bundle.valuePoolDelta] at ih ⊢
      linarith

/-- **A transaction conserves value when its bundles do and it balances.** -/
theorem Tx.conserves_of_bundles {tx : Tx N NF} (hb : ∀ b ∈ tx.bundles, b.Conserves value)
    (hbal : tx.Balances)
  : tx.Conserves value := by
  have h := sum_deltas_add_valuePoolDeltas value tx.bundles hb
  have hdelta : tx.shieldedDelta value
      = fun p => (tx.bundles.map fun b => b.shieldedDelta value p).sum :=
    funext fun p => sum_shieldedDelta value tx.bundles p
  rw [Tx.Conserves, add_assoc, hbal, hdelta]
  exact h

/-- The annotated balance of a shielded pool after the first `i` transactions. -/
def shieldedBalance (ledger : TxLedger N NF) (p : ShieldedPool) (i : ℕ) : ℤ :=
  ((ledger.take i).map fun tx => tx.shieldedDelta value p).sum

/-- The issuance credited at the first `i` transactions, where `issuance` gives the value
issued in each block. -/
def issuanceTotal (issuance : ℕ → ℕ) (ledger : TxLedger N NF) (i : ℕ) : ℤ :=
  ((creditsFrom issuance none (heights (ledger.take i))).sum : ℕ)

/-- The value that the first `i` transactions remove from circulation. -/
def removedTotal (ledger : TxLedger N NF) (i : ℕ) : ℤ :=
  (((ledger.take i).map fun tx => tx.zip233Amount).sum : ℕ)

/-- The balance of the transparent pool after the first `i` transactions: the issuance
credited so far, plus what the transactions added. -/
def transparentBalance (issuance : ℕ → ℕ) (ledger : TxLedger N NF) (i : ℕ) : ℤ :=
  issuanceTotal issuance ledger i + ((ledger.take i).map fun tx => tx.transparentDelta).sum

/-- **Multi-pool balance integrity** after the first `i` transactions. -/
structure BalanceIntegrityAt (issuance : ℕ → ℕ) (ledger : TxLedger N NF) (i : ℕ) : Prop where
  /-- Each shielded pool's annotated balance is non-negative. -/
  shielded_nonneg : ∀ p : ShieldedPool, 0 ≤ shieldedBalance value ledger p i
  /-- The transparent pool's balance is non-negative. -/
  transparent_nonneg : 0 ≤ transparentBalance issuance ledger i
  /-- The balances sum to the issuance so far, less the value removed from circulation. -/
  sum_eq : (ShieldedPool.all.map fun p => shieldedBalance value ledger p i).sum
    + transparentBalance issuance ledger i
      = issuanceTotal issuance ledger i - removedTotal ledger i

end Value

/-- The block heights between which a statement is accepted: from `on`, and before `off` if
it is turned off. -/
structure Lifetime where
  on : ℕ
  off : Option ℕ

/-- Whether a block height occurs within a lifetime. -/
def Lifetime.Contains (lifetime : Lifetime) (h : ℕ) : Prop :=
  lifetime.on ≤ h ∧ ∀ k, lifetime.off = some k → h < k

/-- The lifetime of each statement. -/
abbrev Lifetimes := Statement → Lifetime

/-- The consensus rule for the lifetimes: each description of a transaction is an instance of
a statement, and the transaction's height occurs within that statement's lifetime. -/
def LifetimesRespected (lifetimes : Lifetimes) (ledger : TxLedger N NF) : Prop :=
  ∀ tx ∈ ledger, ∀ b ∈ tx.bundles, ∀ d ∈ b.descriptions,
    (lifetimes d.statement).Contains tx.height

/-! ## The sum clause -/

/-- What a list of transactions adds to the pools sums to zero, when each of them conserves
value. -/
theorem sum_deltas_eq_zero (value : N → ℕ)
  : ∀ (L : List (Tx N NF)), (∀ tx ∈ L, tx.Conserves value) →
      (ShieldedPool.all.map fun p => (L.map fun tx => tx.shieldedDelta value p).sum).sum
        + (L.map fun tx => tx.transparentDelta).sum
        + ((L.map fun tx => tx.zip233Amount).sum : ℕ) = 0
  | [], _ => by simp [ShieldedPool.all]
  | tx :: L, h => by
      have ih := sum_deltas_eq_zero value L fun tx' htx' => h tx' (List.mem_cons_of_mem _ htx')
      have htx := h tx List.mem_cons_self
      simp only [Tx.Conserves, ShieldedPool.all, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil] at htx ih ⊢
      push_cast
      linarith

/-- **The balances sum to the issuance, less what is removed.** If every transaction
conserves value, then after every prefix the shielded pools' annotated balances and the
transparent pool's balance sum to the issuance so far, less the value removed from
circulation. -/
theorem sum_balances_eq_issuance (value : N → ℕ) (issuance : ℕ → ℕ) {ledger : TxLedger N NF}
    (h : ∀ tx ∈ ledger, tx.Conserves value) (i : ℕ)
  : (ShieldedPool.all.map fun p => shieldedBalance value ledger p i).sum
      + transparentBalance issuance ledger i
        = issuanceTotal issuance ledger i - removedTotal ledger i := by
  have h₀ := sum_deltas_eq_zero value (ledger.take i) fun tx htx =>
    h tx (List.mem_of_mem_take htx)
  simp only [shieldedBalance, transparentBalance, removedTotal] at h₀ ⊢
  linarith

/-! ## Non-negativity

A pool's balance is non-negative when its spends are *covered*: the notes that the first
`i` transactions spend from the pool, leaving out those of value zero, are among the notes
that the same transactions created in it, counted with multiplicity. This is the Ironwood
formalization's Balance-subset conclusion, for each pool. A note of value zero is left out
because a statement need not tie it to the pool's tree. Multiplicity is counted so that a
double spend is not covered.

A transaction's own notes count for its own spends, because of Sprout. A spend's note is
created in an earlier block. Before NU7, a Sprout JoinSplit may also spend a note that an
earlier JoinSplit of its own transaction created. Its anchor is then an interstitial
treestate: the tree of an earlier block, with the commitments of the transaction's earlier
JoinSplits appended. That tree is not one of the chain's sequence of treestates.

The condition is weaker than what consensus allows, in two ways. It does not order the
descriptions within a transaction. And it lets a spend be covered by a note that an earlier
transaction of the same block created, which no pool allows. A balance after whole
transactions depends on neither restriction. Each is for a statement's argument to
establish, when it pins a spend to a note.

That weakness is safe only in this direction. An argument for Spendability claims that
spends can occur, so its model has to have both restrictions exactly. Otherwise it would
claim chains of spends that consensus rejects.

Covering is where the security arguments are. For each statement, a spend that is not
covered has to compute a break, and of what kind depends on the statement's proof system
and on when it was accepted. Those reductions are not here: this is the conclusion that
they serve. -/

/-- A balance, in terms of the notes created and spent. -/
theorem shieldedBalance_eq (value : N → ℕ) (ledger : TxLedger N NF) (p : ShieldedPool) (i : ℕ)
  : shieldedBalance value ledger p i
      = (((createdNotes (ledger.take i) p).map value).sum : ℤ)
        - ((spentNotes (ledger.take i) p).map value).sum := by
  simp only [shieldedBalance]
  induction ledger.take i with
  | nil => simp [createdNotes, spentNotes]
  | cons tx L ih =>
      simp only [createdNotes, spentNotes, List.flatMap_cons, List.map_append, List.sum_append,
        List.map_cons, List.sum_cons, Tx.shieldedDelta] at ih ⊢
      push_cast
      linarith

/-- Notes of value zero add nothing to a total. -/
theorem sum_filter_value_ne_zero (value : N → ℕ) (l : List N)
  : ((l.filter fun n => value n ≠ 0).map value).sum = (l.map value).sum := by
  induction l with
  | nil => rfl
  | cons n l ih =>
      by_cases h : value n = 0
      · simpa [h] using ih
      · simpa [h] using ih

/-- A multiset that is contained in another, with multiplicity, has no greater a total. -/
theorem sum_map_le_of_le (value : N → ℕ) {l₁ l₂ : List N}
    (h : (↑l₁ : Multiset N) ≤ ↑l₂)
  : (l₁.map value).sum ≤ (l₂.map value).sum := by
  obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.mp h
  have hsum := congrArg (fun s : Multiset N => (s.map value).sum) hu
  simp only [Multiset.map_coe, Multiset.sum_coe, Multiset.map_add, Multiset.sum_add] at hsum
  omega

/-- **Each pool's balance is non-negative**, when its spends are covered: the notes of
nonzero value that the first `i` transactions spend from the pool are among the notes that
the same transactions created in it, with multiplicity. -/
theorem shieldedBalance_nonneg (value : N → ℕ) (ledger : TxLedger N NF) {p : ShieldedPool}
    (i : ℕ)
    (hsub : (↑((spentNotes (ledger.take i) p).filter fun n => value n ≠ 0) : Multiset N)
      ≤ ↑(createdNotes (ledger.take i) p))
  : 0 ≤ shieldedBalance value ledger p i := by
  have h₁ := sum_map_le_of_le value hsub
  rw [sum_filter_value_ne_zero] at h₁
  rw [shieldedBalance_eq]
  have h : (((spentNotes (ledger.take i) p).map value).sum : ℤ)
      ≤ ((createdNotes (ledger.take i) p).map value).sum := by
    exact_mod_cast h₁
  linarith

/-- **Multi-pool balance integrity from its two halves**: after the first `i` transactions
it holds when every transaction conserves value, every pool's spends are covered, and
consensus keeps the transparent balance non-negative. -/
theorem balanceIntegrityAt_of_covered (value : N → ℕ) (issuance : ℕ → ℕ)
    {ledger : TxLedger N NF}
    (hcons : ∀ tx ∈ ledger, tx.Conserves value) (i : ℕ)
    (hsub : ∀ p : ShieldedPool,
      (↑((spentNotes (ledger.take i) p).filter fun n => value n ≠ 0) : Multiset N)
        ≤ ↑(createdNotes (ledger.take i) p))
    (htrans : 0 ≤ transparentBalance issuance ledger i)
  : BalanceIntegrityAt value issuance ledger i :=
  ⟨fun p => shieldedBalance_nonneg value ledger i (hsub p), htrans,
    sum_balances_eq_issuance value issuance hcons i⟩

end PQZcash.Ledger.MultiPool
