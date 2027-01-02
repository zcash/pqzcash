module
public import PQZcash.Hinoki.TraceRefinement.Internal.Fixed

@[expose] public section
namespace PQZcash.Hinoki.TraceRefinement.Internal.Fixed

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp ZK

/-- First publication or exhaustion, and the entire query history up
to that decision. This concerns the existing model's retry loop only.
The Rust entry points in scope make a single attempt. -/
def first {α β : Type} : List (Option α × List β) → Option α × List β
  | [] => (none,[])
  | (some v,log) :: _ => (some v,log)
  | (none,log) :: rest =>
    let tail := first rest
    (tail.1,log ++ tail.2)

theorem exhausted {α β : Type} (xs : List (Option α × List β)) :
    (first xs).1 = none ↔ ∀ x ∈ xs, x.1 = none := by
  induction xs with
  | nil => simp [first]
  | cons x xs ih =>
    obtain ⟨_ | v,log⟩ := x <;> simp [first, ih]

variable {h₁ h₂ : ℕ} {lay : Layout₃ h₁ h₂}
  {paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest}
  {Ω : Type}
  (P : FSProver₃ (blake2sLayoutFormat₃ lay paths₁ paths₂) Ω)
  (S : OpenRules Ω Block) (good : Blake2sView₃ h₁ h₂ → Bool)
  (O : blake2s.Tables)

local notation "F" => blake2sPlainLayoutFormat₃ lay paths₁ paths₂
local notation "Q" => plainLayoutProver P

def one (ω : Ω) (s : Fin (0+2^h₂) → Digest) :=
  honestTry₃ (F).enc Fin.elim0 (plainChoose₁ plainLeafBytes Q S ω)
    (plainChoose₂ Q S ω) (plainChoose₃ Q S good ω) s

def loop (c : ℕ) (states : Fin c → Ω) (salts : Fin c → Fin (0+2^h₂) → Digest) :=
  honestLoop₃ (F).enc c (fun _ => Fin.elim0)
    (fun k => plainChoose₁ plainLeafBytes Q S (states k))
    (fun k => plainChoose₂ Q S (states k))
    (fun k => plainChoose₃ Q S good (states k)) salts

/-- In particular, a failed attempt's queries remain visible and every
attempt consults the very same oracle tables, even at repeated inputs. -/
theorem loop_history (c : ℕ) (states : Fin c → Ω)
    (salts : Fin c → Fin (0+2^h₂) → Digest) :
    let a := loop P S good c states salts
    ((a.runTables O).map (plainOutput F), a.queries O) =
      first (List.ofFn fun k =>
        (attempt P S good O (states k) (salts k),
         (one P S good (states k) (salts k)).queries O)) := by
  induction c with
  | zero => simp [loop,honestLoop₃,runTables,queries,first]
  | succ c ih =>
    have tail := ih (fun k => states k.succ) (fun k => salts k.succ)
    dsimp only [loop, attempt, one] at tail ⊢
    rw [honestLoop₃,runTables_bind,queries_bind,List.ofFn_succ]
    cases h : (honestTry₃ (F).enc Fin.elim0 (plainChoose₁ plainLeafBytes Q S (states 0))
      (plainChoose₂ Q S (states 0)) (plainChoose₃ Q S good (states 0)) (salts 0)).runTables O with
    | none =>
      simp only [Option.map,first]
      simp only [Option.map] at tail
      erw [← tail]
    | some v => simp [runTables,queries,first]

end PQZcash.Hinoki.TraceRefinement.Internal.Fixed
