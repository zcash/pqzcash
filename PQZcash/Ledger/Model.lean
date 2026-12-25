/-
Copyright (c) 2026 Zcash Protocol Developers.
Released under the Apache License, Version 2.0, or the MIT license, at your option,
as described in the files LICENSE-APACHE and LICENSE-MIT.
-/
module

public import Mathlib.Data.List.Chain

/-!
# The witness-annotated ledger

The ledger that the arguments about the interim protocol are stated over: a transparent pool
and four shielded pools, with the transactions in the order of the chain. The layout follows
`Zcash/Security/Ledger/Model.lean` of zcash/ironwood, which has one shielded pool and does not
model blocks.

This file has the ledger's shape, what a statement is, the nullifiers that a ledger reveals,
block heights, and statement lifetimes. The notes that a ledger creates and spends are in
`PQZcash/Ledger/Effects.lean`, and the balances are in `PQZcash/Ledger/Balance.lean`.

## A witness-annotated ledger

A transaction has bundles, and a bundle is a list of descriptions. A description is an instance
of a statement that a verifier accepted, annotated with a witness that satisfies the statement
at that instance. The annotations are not part of the public ledger, and they are not a function
of it: a commitment hides its opening. They are what the knowledge-soundness extractor of the
statement's proof system returns from the prover's run. So a property of this model is stated
for ledgers that already carry their witnesses, and it says nothing by itself about ledgers
that carry only proofs.

Connecting the two is knowledge soundness, and not soundness: the arguments use the witness,
and not only that one exists. An extractor is a computable function from a prover's run to a
witness or to a failure. The arguments about this model are computable reductions too, from a
violation to a break as data. So the connection is made by composing functions, one proof
system at a time, and the probabilities are taken once, at the end. That composition is not
here.

## Statements, proof systems, and statement lifetimes

Each description is an instance of a `Statement`. A statement here is a statement as deployed:
it has one proof system, at most one pool that it spends notes from, at most one that it
creates notes in, and a `Lifetime`, the block heights from which it is accepted and, if
applicable, from which it is turned off. Every statement has a height at which it is turned
on, as in Zcash's history. `LifetimesRespected` is the consensus rule that each description is
an instance of a statement, and the transaction's height occurs within that statement's
lifetime.

Statement lifetimes matter to the arguments. What an extractor's annotation certifies depends
on the proof system, and so does the adversary against which it is certified. A
discrete-logarithm-breaking adversary is assumed to exist only after every statement with a
proof system that it breaks is turned off.

## Bundles

The structure is that of the extensible transaction format of ZIP 248. A bundle is a list of
descriptions, with a balance value for each shielded pool that it involves. Each bundle of the
statements below involves one pool. A bundle of a recovery statement involves the pool that it
spends from: such a statement reveals the value that leaves that pool, and does not create any
note.

The format's other bundles hold no notes, and they are not modelled as bundles. A transaction
has their values, which are public: the net value that it adds to the transparent pool, the
value of its fee bundle, the block subsidy if it is a coinbase transaction, and the value that
it removes from circulation. `PQZcash/Ledger/Balance.lean` says how they balance.

## Block heights

A transaction has the height of its block. From one transaction to the next the height stays
the same or goes up by one (`HeightsStep`), so heights do not decrease
(`heightsMonotone_of_heightsStep`). Every block has a transaction, its coinbase, so no height
is skipped.
-/

@[expose] public section

namespace PQZcash.Ledger.Model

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
  /-- The SproutRecovery statement, which spends notes of the Sprout pool and creates none. -/
  | sproutRecovery
  /-- The SaplingRecovery statement, which spends notes of the Sapling pool and creates none. -/
  | saplingRecovery
  /-- The OrchardRecovery statement, which spends notes of the Orchard pool and creates none. -/
  | orchardRecovery
deriving DecidableEq, Repr

/-- A statement's proof system. -/
def Statement.proofSystem : Statement → ProofSystem
  | .sproutJoinSplitBCTV14 => .bctv14
  | .sproutJoinSplitGroth16 | .saplingSpend | .saplingOutput => .groth16
  | .orchardAction | .ironwoodAction => .halo2
  | .ironwoodJoinSplit | .sproutRecovery | .saplingRecovery | .orchardRecovery => .interim

/-- A statement's input pool: the pool that it spends notes from, if it spends any. Sapling's
Output statement spends none. -/
def Statement.inputPool : Statement → Option ShieldedPool
  | .sproutJoinSplitBCTV14 | .sproutJoinSplitGroth16 | .sproutRecovery => some .sprout
  | .saplingSpend | .saplingRecovery => some .sapling
  | .saplingOutput => none
  | .orchardAction | .orchardRecovery => some .orchard
  | .ironwoodAction | .ironwoodJoinSplit => some .ironwood

/-- A statement's output pool: the pool that it creates notes in, if it creates any. It is
the input pool, except that Sapling's Spend statement and the three recovery statements do not
create any note. -/
def Statement.outputPool : Statement → Option ShieldedPool
  | .sproutJoinSplitBCTV14 | .sproutJoinSplitGroth16 => some .sprout
  | .saplingOutput => some .sapling
  | .saplingSpend | .sproutRecovery | .saplingRecovery | .orchardRecovery => none
  | .orchardAction => some .orchard
  | .ironwoodAction | .ironwoodJoinSplit => some .ironwood

/-- A note at a position of its pool's note commitment tree: a leaf index. -/
structure Positioned (N : Type) where
  /-- The position. -/
  pos : ℕ
  /-- The note. -/
  note : N

/-- A description, annotated: the statement of which it is an accepted instance, the notes
that it spends and the notes that it creates, as the witness that annotates it has them, and
the nullifiers that it reveals, which are public. Each note spent is at the position that
the witness gives for it, which is the position of its path in the tree at the anchor. The
notes spent are in the statement's input pool and the notes created in its output pool. A
statement with no input pool spends none, and one with no output pool creates none.

This is the view of an instance and its witness that the arguments about the ledger
consume. A statement's instance and witness have more in them, and what it means for the
witness to satisfy the statement is specified with each statement. -/
structure Description (N NF : Type) where
  statement : Statement
  spends : List (Positioned N)
  nullifiers : List NF
  outputs : List N

/-- A bundle: a list of descriptions, with the pool balance values that it declares. The
descriptions need not be instances of one statement: a Sapling bundle has Spend descriptions
and Output descriptions. A pool's balance value is the net value that leaves that pool, as
in the protocol specification, and it is zero for a pool that the bundle does not touch. The
balance values are public, and the notes of the descriptions are annotations. -/
structure Bundle (N NF : Type) where
  descriptions : List (Description N NF)
  poolBalance : ShieldedPool → ℤ

/-- A transaction: the height of the block that holds it, its bundles, and the values of the
format's bundles that hold no notes. Those values are public, and they are named as the v7
transaction format of ZIP 248 has them.

A transaction of an earlier format has the same values. Its fee is implicit: the value that
remains in its transparent transaction value pool. -/
structure Tx (N NF : Type) where
  /-- The height of the block that holds the transaction. -/
  height : ℕ
  /-- The bundles that hold descriptions. -/
  bundles : List (Bundle N NF)
  /-- The net value that the transaction adds to the transparent pool: its transparent outputs
  less its transparent inputs. A lockbox is treated as part of the transparent pool, so a
  coinbase transaction's deposit into one counts as an output. -/
  transparentDelta : ℤ
  /-- The value of the fee bundle. For a coinbase transaction it is the fees that the
  transaction collects. For any other transaction it is the negation of the fee that the
  transaction pays. -/
  feeDelta : ℤ
  /-- The block subsidy, if this is a coinbase transaction, and zero otherwise. -/
  subsidy : ℕ
  /-- The value that the transaction removes from circulation. It is ZIP 233's
  `zip233_amount`. For a coinbase transaction it is also the part of the block's fees that
  ZIP 235 removes, and, before ZIP 236, whatever the miner did not claim of the subsidy and
  the fees. -/
  valueRemoved : ℕ

/-- A ledger: a list of transactions. -/
abbrev TxLedger (N NF : Type) := List (Tx N NF)

variable {N NF : Type}

/-! ## Nullifiers -/

/-- The nullifiers that a bundle reveals for a pool. -/
def Bundle.nullifiers (b : Bundle N NF) (p : ShieldedPool) : List NF :=
  b.descriptions.flatMap fun d => if d.statement.inputPool = some p then d.nullifiers else []

/-- The nullifiers that a transaction reveals for a pool. -/
def Tx.nullifiers (tx : Tx N NF) (p : ShieldedPool) : List NF :=
  tx.bundles.flatMap fun b => b.nullifiers p

/-- The nullifiers that a ledger reveals for a pool, in order: the pool's nullifier set. -/
def nullifiers (ledger : TxLedger N NF) (p : ShieldedPool) : List NF :=
  ledger.flatMap fun tx => tx.nullifiers p

/-! ## Block heights -/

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

/-! ## Statement lifetimes -/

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

/-- The consensus rule for statement lifetimes: each description of a transaction is an instance of
a statement, and the transaction's height occurs within that statement's lifetime. -/
def LifetimesRespected (lifetimes : Lifetimes) (ledger : TxLedger N NF) : Prop :=
  ∀ tx ∈ ledger, ∀ b ∈ tx.bundles, ∀ d ∈ b.descriptions,
    (lifetimes d.statement).Contains tx.height

end PQZcash.Ledger.Model
