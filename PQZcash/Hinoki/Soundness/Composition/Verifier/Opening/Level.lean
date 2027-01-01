module

public import PQZcash.Hinoki.Beep.Opening

@[expose] public section

/-!
# The positions of a level's queries

The queries of a level (`Beep.queries`) are a proof of work, the positions, the rows, the
siblings and the salts, and the Merkle check. This file has what the class of the positions
(`Opening/Positions.lean`) takes of them: the sampling of the positions stops when it has enough
(`positions_of_le`, `result_positions_zero`, `result_positions_succ`), and the queries run the
proof of work and then the positions (`afterPositions`, `queries_eq`).
-/

namespace PQZcash.Hinoki.Composition.Opening

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec PQZcash.Fields BF128Ghash
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open Beep (Exchange Security positions insertPosition hashes fields work siblingCount openedRows
  result_lift result_refuseFor)

/-! ## The positions -/

/-- With enough positions found, no more are sampled. -/
theorem positions_of_le {modulus count : ℕ} {found : List ℕ} (h : count ≤ found.length) :
    ∀ attempts : ℕ,
      positions modulus count found attempts = (Pure.pure found : Beep.Step (List ℕ))
  | 0 => by simp only [positions, h, ↓reduceIte]
  | attempts + 1 => by simp only [positions, h, ↓reduceIte]

/-- With too few positions found and no sample left, the positions are refused. -/
theorem result_positions_zero {modulus count : ℕ} {found : List ℕ}
    (h : ¬ count ≤ found.length) (O : blake3.Tables) (s : Exchange) (out : List ℕ)
    (last : Exchange) : (positions modulus count found 0).result O s ≠ .ok (out, last) := by
  simp only [positions, h, ↓reduceIte]
  rw [result_refuseFor]
  simp

/-- With too few positions found, one more is sampled, and the positions go on from the state
after the sample. -/
theorem result_positions_succ {modulus count : ℕ} {found : List ℕ}
    (h : ¬ count ≤ found.length) (attempts : ℕ) (O : blake3.Tables) (s : Exchange) :
    (positions modulus count found (attempts + 1)).result O s
      = (positions modulus count
          (insertPosition (ofListLE ((s.transcript.sample 16).runTables O).1.toList % modulus)
            found) attempts).result O
          { s with transcript := ((s.transcript.sample 16).runTables O).2 } := by
  rw [positions]
  simp only [h, ↓reduceIte]
  rfl

/-! ## The queries -/

/-- **The queries of a level after their positions**: the level is recorded, the rows, the
siblings and the salts are read, and the Merkle check is made and recorded. -/
def afterPositions (security : Security) (root : Digest) (foldPoint : List F128) (claim : F128)
    (rows : List ℕ → Beep.Step (List (List F128))) (indices : List ℕ) :
    Beep.Step Merkle.Opening :=
  modify (fun e =>
    { e with levels := e.levels ++ [{ root := root, foldPoint := foldPoint, claim := claim,
                                      positions := indices }] }) >>= fun _ =>
    rows indices >>= fun opened =>
      hashes (siblingCount security.positions.log2 indices) >>= fun siblings =>
        hashes indices.length >>= fun salts =>
          let opening : Merkle.Opening :=
            { rows := openedRows indices opened salts, siblings := siblings }
          (opening.verify root security.positions.log2 : Blake3Comp Bool) >>= fun authentic =>
            modify (fun e =>
              { e with checks := e.checks ++ [{ root := root,
                                                height := security.positions.log2,
                                                opening := opening,
                                                accepted := authentic }] }) >>= fun _ =>
              if authentic then Pure.pure opening else Beep.refuseFor .merkle

/-- The queries of a level are a proof of work, the positions, and what comes after them. -/
theorem queries_eq (attempts queryWork : ℕ) (security : Security) (root : Digest)
    (foldPoint : List F128) (claim : F128) (rows : List ℕ → Beep.Step (List (List F128))) :
    Beep.queries attempts queryWork security root foldPoint claim rows
      = work queryWork >>= fun _ =>
        positions security.positions security.queries [] attempts
          >>= afterPositions security root foldPoint claim rows := rfl

end PQZcash.Hinoki.Composition.Opening
