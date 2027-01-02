module

public import PQZcash.Hinoki.ZK.Blake2sOpen
public import PQZcash.Hinoki.ZK.FiatShamirOpenRun

@[expose] public section

/-!
# The format of BLAKE2s with an early opening, for any layout of the transcript

`blake2sFormat₃` fixes how a round asks the transcript oracle: one context, one growing list of
steps, one absorbed message and one sample of 32 bytes for each round. The Rust has five
transcripts under five contexts, and one sample of 16 bytes for each field element
(`transcript/mod.rs:67-83`).

This file separates the retry theorem over BLAKE2s from that choice. A `Layout₃` gives the
queries of the three stages as functions of the two roots, the view and, for the third stage,
the first opening. The format `blake2sLayoutFormat₃` has the trees, the leaves, the openings and
the published proof of `blake2sFormat₃`, and the queries of the layout.

## What is not covered

No layout is given here. `Blake2sChains.lean` has the layout with the five contexts of the Rust and
one round for each sample.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp PQZcash.Fields CompPoly
open MeasureTheory
open scoped ENNReal

/-- A layout of the transcript of a proof with two trees and an early opening: the queries of
the transcript oracle for the rounds of each stage. The first stage reads the first root, the
second both roots, and the third both roots and the first opening. Each query is a context and
the bytes of a transcript. -/
structure Layout₃ (h₁ h₂ : ℕ) where
  /-- The queries of the rounds before the second commitment. -/
  inputs₁ : Digest → Blake2sView₃ h₁ h₂ → List (Context × List UInt8)
  /-- The queries of the rounds between the second commitment and the first opening. -/
  inputs₂ : Digest → Digest → Blake2sView₃ h₁ h₂ → List (Context × List UInt8)
  /-- The queries of the rounds after the first opening. -/
  inputs₃ : Digest → Digest → Merkle.Opening → Blake2sView₃ h₁ h₂ → List (Context × List UInt8)

/-- The format of BLAKE2s with two trees and an early opening, for a layout of the transcript.
The trees, the leaves, the openings and the published proof are those of `blake2sFormat₃`. The
queries of the transcript oracle are those of the layout. -/
def blake2sLayoutFormat₃ {h₁ h₂ : ℕ} (lay : Layout₃ h₁ h₂)
    (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest) :
    FSFormat₃ blake2s .transcript .merkleLeaf Digest (List F128) (Blake2sView₃ h₁ h₂)
      (List (List Digest)) (List (List Digest)) Digest Digest Blake2sProof₃ (2 ^ h₁) (2 ^ h₂)
    where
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
    ⟨treeRoot t₁, v.msgs₁, treeRoot t₂, v.msgs₂, firstOpening paths₁ t₁ v.opened₁ v.rows₁ salts,
      v.msgs₃,
      ⟨openedRowsAt (Fin.natAdd (2 ^ h₁)) v.opened v.rows salts, paths₂ t₂ v.opened⟩⟩
  opened₁ v := v.opened₁
  openedRow₁ v := v.rows₁
  inputs₃ t₁ t₂ σ v :=
    lay.inputs₃ (treeRoot t₁) (treeRoot t₂) (firstOpening paths₁ t₁ v.opened₁ v.rows₁ σ) v
  coins₃ v := v.coins₃

end PQZcash.Hinoki.ZK
