# Formal Verification

This section holds machine-checked proofs of claims that the rest of this book makes about
the candidate designs. The proofs are written in Lean 4, in the `PQZcash` library whose root
is [`PQZcash.lean`](../../PQZcash.lean), and follow a formalization approach like the one
taken for [Ironwood](https://github.com/zcash/ironwood).

Each chapter that reports a proof states the property that it proves,
the model and assumptions that the proof rests on, and the parameters and specification revision
that it covers, and keeps claims about a scheme apart from claims about code that implements
it.

- [Formalizing the Hinoki Verifier, Recovery Circuits, and Ledger
  Security](formal-verification/verification-plan.md) is a rough plan for a Lean formalization of
  the Hinoki verifier; the recovery circuits from each shielded pool; and the high-level ledger
  security properties: Multi-pool Balance Integrity, Spend Authority, and Spendability.
- [The Hash to the Twist](formal-verification/hash-to-twist.md) proves that the $\text{ρ}$ of an
  output of a ToIronwood statement is not a nullifier of the Ironwood pool. The proof has one
  hypothesis: for each pool, the hash to the field of the pool's identifier alone is not $0$.
