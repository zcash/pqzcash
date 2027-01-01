module

public import PQZcash.Hinoki.Beep.Policy

@[expose] public section

/-!
# S1 fold work and out-of-domain sample counts

Integer parameter selection from `pcs/beep/mod.rs`. The agreement can
increase after each fold up to the point where another query is needed.
The DKT26 calculation here determines wire lengths and verifier work.
The soundness analysis states its own list and exceptional-set bounds.
-/

namespace PQZcash.Hinoki.Common

open Beep

def dkt26Count (n dim a : ℕ) : Option ℕ := do
  guard (2 ≤ dim ∧ dim < n ∧ a ≤ n)
  let dn := (dim - 1) * n
  let r := ceilSqrt dn
  guard (r < a)
  let satisfies := fun m : ℕ => decide ((2 * m + 1)^2 * dn ≤ (2 * m * a)^2)
  let start := max 3 (divCeil r (2 * (a - r)))
  let m := (List.range (start - 2)).find? (fun i => satisfies (i + 3))
  let m := (← m) + 3
  let numerator := n^2 * (2 * m + 1)^3
  guard (numerator < 2^128)
  return divCeil numerator (3 * (dim - 1)) + 1

/-- Greatest per-fold raise that costs no extra distinct queries. -/
def lossless (code : Code) (outside bits queries : ℕ) : ℕ :=
  let hi := (outside - 1) / code.lanesLog
  go (hi.log2 + 1) 0 hi
where
  go : ℕ → ℕ → ℕ → ℕ
    | 0, lo, _ => lo
    | fuel + 1, lo, hi =>
      if lo ≥ hi then lo else
      let mid := lo + divCeil (hi - lo) 2
      let a := code.positions - outside + code.lanesLog * mid
      if distinctQueries code.positions a bits = queries then go fuel mid hi
      else go fuel lo (mid - 1)

def foldCost (code : Code) (dim : ℕ) (t : Threshold) (raise : ℕ) : ℕ × ℕ :=
  let n := max 2 (1 + divCeil t.outside (raise + 1))
  let fallback :=
    let m := max 2 (1 + t.outside / (raise + 1))
    (arity (m + 2 * (t.list + 1)), 128 + 3 * (128 + arity (t.list + 1)) - 2 * (m - 1).log2)
  match dkt26Count code.positions dim (code.positions - t.outside) with
  | none => fallback
  | some count =>
    let prod := count * t.list
    if prod ≥ 2 ^ 128 then fallback else
    let bits := fun work : ℕ =>
      let x := 2 ^ work - 2 * t.list + 1
      128 + 3 * arity prod - (x * (x - 1) * (x - n)).log2
    let samples := fun b : ℕ => ((List.range code.lanesLog).map fun i =>
      divCeil b (128 - (code.messageLog - 1 - i))).sum
    let w := arity (n + 2 * t.list)
    if w < 14 ∧ samples (bits (w + 1)) < samples (bits w) then (w + 1, bits (w + 1))
    else (w, bits w)

def levelSecurity (code : Code) (dim : ℕ) (slack : Option ℕ) (work : ℕ) : Security :=
  let base := securityAt code dim slack work
  match slack with
  | none => base
  | some log =>
    let t := johnsonAt code dim log
    let d := lossless code t.outside (129 - work) base.queries
    let cost := foldCost code dim t d
    { base with foldWork := cost.1, foldSampleBits := cost.2 }

theorem levelSecurity_positions (code : Code) (dim : ℕ) (slack : Option ℕ) (work : ℕ) :
    (levelSecurity code dim slack work).positions = code.positions := by
  cases slack <;> rfl

end PQZcash.Hinoki.Common
