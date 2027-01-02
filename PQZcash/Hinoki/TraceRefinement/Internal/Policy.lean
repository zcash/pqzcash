module
public import PQZcash.Hinoki.TraceRefinement.Internal.Bundle

/-! # Capacity of the pinned key policies

The admitted field-bit count fixes the layout inputs to the policy for each
profile. This reduces capacity for an accepted key to two concrete checks,
including space for 16 undisclosed words in a closed first-tree row.
-/

@[expose] public section
namespace PQZcash.Hinoki.TraceRefinement.Internal
open Spec

/-- Derives the policy from the profile and the layout of the supplied sections. -/
def keyPolicy (c : Circuit) (s : Sections) : List Nat :=
  let p := profile c
  let l := layoutFor c s
  policy l.active l.packed p.rate p.rate' p.slack 10 p.work

def fixedPolicy : Circuit → List Nat
  | .js2 => policy 30887 16 6 8 14 10 18
  | .ks => policy 3665 13 4 7 12 10 13

set_option maxRecDepth 4096 in
/-- Identifies the derived policy once the field-bit count matches the profile. -/
theorem fixed_policy (c : Circuit) (s : Sections)
    (h : readLE s.fields 0 8 = (profile c).fieldBits) : keyPolicy c s = fixedPolicy c := by
  simp only [keyPolicy, layoutFor, h]
  cases c
  · exact congrArg (fun b => policy 30887 b 6 8 14 10 18)
      (show (layout (profile .js2) 3792238).packed = 16 by decide +kernel)
  · exact congrArg (fun b => policy 3665 b 4 7 12 10 13)
      (show (layout (profile .ks) 357139).packed = 13 by decide +kernel)

/-- Policy::new reserves 16 undisclosed words for a closed first-tree
row. Its size checks run before the prover sees any challenge. -/
def capacity (p : Spec.Profile) (v : List Nat) : Bool :=
  let get := fun i => v.getD i 0
  let log := (get 1).log2
  10 ≤ log && log ≤ 18 && 4 ≤ p.rate && p.rate ≤ 7 &&
    5 ≤ p.rate' && p.rate' ≤ 8 && 8 ≤ p.slack && p.slack ≤ 14 && p.work ≤ 24 &&
    get 10 ≤ 2 && get 7 ≤ get 6 && get 16 ≤ get 15 &&
    fits (get 0) (get 2) (get 1) && get 5 + 16 ≤ get 4

/-- Checks the policy bounds for any key accepted by the preprocessing checker. -/
theorem accepted_capacity (t : KeyTrace) (h : checkKey t = .ok ()) :
    capacity (profile t.circuit) (keyPolicy t.circuit t.sections) = true := by
  rw [fixed_policy _ _ (key_trace_refines t h).1.1.2.1]
  cases t.circuit
  · rw [fixedPolicy, policy_js2]
    decide +kernel
  · rw [fixedPolicy, policy_ks_auth]
    decide +kernel

end PQZcash.Hinoki.TraceRefinement.Internal
