/-
Copyright (c) 2026 Post-Quantum Zcash Contributors.
Released under the Apache License, Version 2.0, or the MIT license, at your option,
as described in the files LICENSE-APACHE and LICENSE-MIT.
-/
module

public import PQZcash.Vocabulary.RehashedTree
import Mathlib.Tactic.Ring

/-!
# A path in a rehashed tree opens a leaf, or computes a collision

`leafOrCollision`: if a path from a leaf at a position has the root of a tree, then that
leaf is the tree's leaf at that position, or the path and the tree compute a collision in
the hash of a node. A collision is two different inputs to that hash, at one level and one
position, with one output. A node with a right child and a node without one are different
inputs, so the case that a path claims a missing sibling where the tree has one is a
collision like any other.

It is a computable function, by recursion from the root down. At each level it compares the
path's node with the tree's, and either they differ, which is a collision, or it descends.
-/

@[expose] public section

namespace PQZcash.Ledger.Merkle
open PQZcash.Vocabulary.RehashedTree

variable {H : Type}

/-- The node above a leaf of a subtree is the subtree's root node: its position is the
subtree's. -/
theorem nodePos_add {d base q : ℕ} (hbase : 2^(d+1) ∣ base) (hq : q < 2^(d+1))
  : nodePos d (base + q) = base := by
  obtain ⟨k, rfl⟩ := hbase
  rw [nodePos, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hq, Nat.add_zero,
    Nat.mul_comm]

/-- A leaf of a subtree is in the right half exactly when its position within the subtree is
at least half the subtree's size. -/
theorem testBit_add {d base q : ℕ} (hbase : 2^(d+1) ∣ base) (hq : q < 2^(d+1))
  : (base + q).testBit d = decide (2^d ≤ q) := by
  obtain ⟨k, rfl⟩ := hbase
  have hpos : 0 < 2^d := Nat.two_pow_pos d
  have hdiv : (2^(d+1) * k + q) / 2^d = 2*k + q / 2^d := by
    rw [show 2^(d+1) * k = 2^d * (2*k) by ring, Nat.mul_add_div hpos]
  have hlt : q / 2^d < 2 := by
    rw [Nat.div_lt_iff_lt_mul hpos]
    calc q < 2^(d+1) := hq
      _ = 2 * 2^d := by ring
  have hle : 2^d ≤ q ↔ 1 ≤ q / 2^d := by
    rw [Nat.le_div_iff_mul_le hpos, Nat.one_mul]
  rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]
  simp only [decide_eq_decide, hle]
  generalize q / 2^d = m at hlt ⊢
  omega

/-- **A path opens a leaf, or computes a collision.** If a path from a leaf at a position of
a subtree has the subtree's root, then that leaf is the subtree's leaf at that position, or
the hash of a node has a collision. -/
def leafOrCollision [DecidableEq H] (node : ℕ → ℕ → H → Option H → H)
  : (d base : ℕ) → (leaves : List H) → (sibling : ℕ → Option H) → (q : ℕ) → (leaf r : H) →
    2^d ∣ base → q < 2^d →
    pathRoot node sibling (base + q) leaf d = some r → treeRoot node d base leaves = some r →
    NodeCollision node ⊕' (leaves[q]? = some leaf)
  | 0, _, leaves, _, q, leaf, r, _, hq, hpath, htree =>
      .inr (by
        have hq0 : q = 0 := by omega
        subst hq0
        simp only [pathRoot, Option.some.injEq] at hpath
        simp only [treeRoot] at htree
        rw [← List.head?_eq_getElem?, htree, hpath])
  | d + 1, base, leaves, sibling, q, leaf, r, hbase, hq, hpath, htree =>
      have hbase' : 2^d ∣ base := Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ d)) hbase
      match hx : pathRoot node sibling (base + q) leaf d,
          hL : treeRoot node d base (leaves.take (2^d)) with
      | none, _ => absurd hpath (by simp [pathRoot, hx])
      | some _, none => absurd htree (by simp [treeRoot, hL])
      | some x, some L =>
          have hr : node d base L (treeRoot node d (base + 2^d) (leaves.drop (2^d))) = r := by
            simpa [treeRoot, hL] using htree
          have hstep : step node (base + q) d (sibling d) x = some r := by
            simpa [pathRoot, hx] using hpath
          if hlt : q < 2^d then
            have hnode : node d base x (sibling d) = r := by
              have hbit : (base + q).testBit d = false := by
                rw [testBit_add hbase hq]; simpa using hlt
              simpa [step, hbit, nodePos_add hbase hq] using hstep
            if hxL : x = L then
              match leafOrCollision node d base (leaves.take (2^d)) sibling q leaf L hbase' hlt
                  (hxL ▸ hx) hL with
              | .inl c => .inl c
              | .inr h => .inr (by rwa [List.getElem?_take_of_lt hlt] at h)
            else
              .inl ⟨d, base, x, sibling d, L, _, .inl hxL, hnode.trans hr.symm⟩
          else
            have hbit : (base + q).testBit d = true := by
              rw [testBit_add hbase hq]; simpa using Nat.le_of_not_lt hlt
            match hs : sibling d with
            | none => absurd hstep (by simp [step, hbit, hs])
            | some l =>
                have hnode : node d base l (some x) = r := by
                  simpa [step, hbit, hs, nodePos_add hbase hq] using hstep
                if hR : treeRoot node d (base + 2^d) (leaves.drop (2^d)) = some x then
                  match leafOrCollision node d (base + 2^d) (leaves.drop (2^d)) sibling
                      (q - 2^d) leaf x (Nat.dvd_add hbase' (Nat.dvd_refl _))
                      (by rw [pow_succ] at hq; omega)
                      (by rw [show base + 2^d + (q - 2^d) = base + q by omega]; exact hx)
                      hR with
                  | .inl c => .inl c
                  | .inr h => .inr (by
                      rw [List.getElem?_drop] at h
                      rwa [show 2^d + (q - 2^d) = q by omega] at h)
                else
                  .inl ⟨d, base, l, some x, L, _, .inr (Ne.symm hR), hnode.trans hr.symm⟩

end PQZcash.Ledger.Merkle
