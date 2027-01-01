module

public import PQZcash.Hinoki.Common.Concrete
public import PQZcash.Hinoki.Common.Handoff
import Mathlib.Logic.Equiv.Fintype

@[expose] public section

/-!
# Moving the S1 game to a single byte oracle

Only the verifier's transcript addresses have to be encoded injectively.
The prover may ask arbitrary bytes, including malformed frames. Its finite
decision tree and the verifier's finite continuations use only finitely
many addresses. Extend the encoding there to a permutation and simulate
the prover with the inverse permutation. Each repeated lookup still sees
the same answer, and each first lookup still gets a fresh uniform block.
-/

namespace PQZcash.Hinoki.Common.Wire

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp PQZcash.Hinoki.Composition
open scoped ENNReal NNRat

abbrev Address := Context × List UInt8

def atOracle (f : Address → Address) : (i : Blake3Oracle) → blake3.domain i → blake3.domain i
  | .transcript => f
  | .merkleLeaf | .merkleSaltedLeaf | .merkleNode | .bindingWeights => id

variable {α β : Type} {f g : Address → Address} {q : Blake3Oracle → ℕ}

/-- Change the input of each transcript call, keeping all other oracles. -/
def reindex (f : Address → Address) : Blake3Comp α → Blake3Comp α
  | .pure a => .pure a
  | .query i t k => .query i (atOracle f i t) fun r => reindex f (k r)

theorem reindex_bind (f : Address → Address) (A : Blake3Comp α) (k : α → Blake3Comp β) :
    reindex f (A >>= k) = (reindex f A >>= fun a => reindex f (k a)) := by
  induction A with
  | pure => rfl
  | query i t l ih =>
    change reindex f (.query i t fun r => l r >>= k) = _
    rw [reindex, reindex]
    exact congrArg (MultiOracleComp.query i _) (funext ih)

theorem reindex_bound (f : Address → Address) {A : Blake3Comp α} (h : A.QueryBound q) :
    (reindex f A).QueryBound q := by
  induction h with
  | pure a q => exact .pure a q
  | query _ ih => rw [reindex]; exact .query ih

private theorem address_inj (hf : Function.Injective f) {i j : Blake3Oracle}
    {x : blake3.domain i} {y : blake3.domain j}
    (h : (⟨i, atOracle f i x⟩ : blake3.Query) = ⟨j, atOracle f j y⟩) :
    (⟨i, x⟩ : blake3.Query) = ⟨j, y⟩ := by
  obtain ⟨rfl, he⟩ := Sigma.mk.inj h
  have hi : Function.Injective (atOracle f i) := by
    cases i <;> first | exact hf | exact Function.injective_id
  rw [hi (eq_of_heq he)]

/-- The coupling maintains the lookup invariant across adaptive calls. -/
theorem outcome_reindex (hf : Function.Injective f) (A : Blake3Comp α)
    {left right : blake3.Log}
    (hl : ∀ i x, left.dlookup (⟨i, x⟩ : blake3.Query) =
      right.dlookup (⟨i, atOracle f i x⟩ : blake3.Query)) :
    outcome (reindex f A) right = outcome A left := by
  induction A generalizing left right with
  | pure => rw [reindex, outcome_pure, outcome_pure]
  | query i t k ih =>
    rw [reindex]
    cases ht : left.dlookup (⟨i, t⟩ : blake3.Query) with
    | some r =>
      rw [outcome_query_some ((hl i t).symm.trans ht), outcome_query_some ht]
      exact ih r hl
    | none =>
      rw [outcome_query_none ((hl i t).symm.trans ht), outcome_query_none ht]
      congr 1
      funext r
      refine ih r fun j x => ?_
      by_cases hx : (⟨j, x⟩ : blake3.Query) = ⟨i, t⟩
      · cases hx
        rw [List.dlookup_cons_eq, List.dlookup_cons_eq]
      · rw [List.dlookup_cons_ne _ _ hx,
          List.dlookup_cons_ne _ _ (fun he => hx (address_inj hf he))]
        exact hl j x

theorem reindex_prob_eq (hf : Function.Injective f) (A : Blake3Comp α) (E : Set α) :
    ((reindex f A).runRandom []).toOuterMeasure {y | y.1 ∈ E} =
      (A.runRandom []).toOuterMeasure {y | y.1 ∈ E} := by
  have h := congrArg (fun p : PMF α => p.toOuterMeasure E)
    (outcome_reindex hf A (left := []) (right := []) (fun _ _ => rfl))
  simp only [outcome, PMF.toOuterMeasure_map_apply] at h
  exact h

def addressSet : (i : Blake3Oracle) → blake3.domain i → Finset Address
  | .transcript, a => {a}
  | .merkleLeaf, _ | .merkleSaltedLeaf, _ | .merkleNode, _ | .bindingWeights, _ => ∅

/-- The finite set of addresses anywhere in a decision tree, even on
branches assigning inconsistent answers to repeated queries. -/
noncomputable def addresses : Blake3Comp α → Finset Address
  | .pure _ => ∅
  | .query i x k =>
    addressSet i x ∪ Finset.univ.biUnion fun r => addresses (k r)

theorem reindex_cancel {A : Blake3Comp α}
    (h : ∀ x ∈ addresses A, g (f x) = x) :
    reindex g (reindex f A) = A := by
  induction A with
  | pure => rfl
  | query i t k ih =>
    have first : ∀ x ∈ addressSet i t, g (f x) = x := by
      intro x hx
      apply h
      rw [addresses]
      exact Finset.mem_union_left _ hx
    have ht : atOracle g i (atOracle f i t) = t := by
      cases i
      · exact first t (Finset.mem_singleton_self (t : Address))
      all_goals rfl
    rw [reindex, reindex, ht]
    refine congrArg (MultiOracleComp.query i t) (funext fun r => ih r fun x hx => h x ?_)
    rw [addresses]
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hx⟩)

/-- Only the verifier has to use the chosen encoding. -/
noncomputable def scope (k : α → Blake3Comp β) : Blake3Comp α → Finset Address
  | .pure a => addresses (k a)
  | .query _ _ l => Finset.univ.biUnion fun r => scope k (l r)

theorem reindex_continuation (k : α → Blake3Comp β) {A : Blake3Comp α}
    (h : ∀ x ∈ scope k A, g (f x) = x) :
    reindex g (A >>= fun a => reindex f (k a)) = (reindex g A >>= k) := by
  induction A with
  | pure a => exact reindex_cancel (A := k a) h
  | query i t l ih =>
    change reindex g (.query i t fun r => l r >>= fun a => reindex f (k a)) = _
    rw [reindex, reindex]
    refine congrArg (MultiOracleComp.query i _) (funext fun r => ih r fun x hx => h x ?_)
    rw [scope]
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hx⟩

theorem simulate (A : Blake3Comp α) (k : α → Blake3Comp β)
    (hf : Set.InjOn f (scope k A : Set Address)) :
    ∃ g : Equiv.Perm Address, reindex g (A >>= fun a => reindex f (k a)) =
      (reindex g A >>= k) := by
  let S := scope k A
  obtain ⟨g, hg⟩ := Equiv.Perm.exists_extending_pair (fun x : S => f x) (fun x : S => x.val)
    (fun x y e => Subtype.ext (hf x.property y.property e)) Subtype.val_injective
  exact ⟨g, reindex_continuation k (fun x hx => hg ⟨x, hx⟩)⟩

abbrev Submission := List (List CompElliptic.Fields.Pasta.Fp) × List UInt8

def checkResult (key : Key) (x : Submission) : Blake3Comp Result := do
  return ⟨x.1, x.2, ← decision key x.1 x.2⟩

def byteGame (f : Address → Address) (key : Key) (A : Adversary) : Blake3Comp Result :=
  A >>= fun x => reindex f (checkResult key x)

/-- A raw prover is unrestricted. The encoding must be injective on
the verifier addresses reachable from its possible submissions. -/
theorem byte_soundness_prob_le {key : Key} {bits queries : ℕ} {A : Adversary}
    (hf : Set.InjOn f (scope (checkResult key) A : Set Address))
    (hc : checkKey key bits queries = true) (hq : (byteGame f key A).QueryBound q)
    (budget : (∑ i, q i) ≤ queries) :
    ((byteGame f key A).runRandom []).toOuterMeasure
      {y | y.1.accepted = true ∧ ¬ ∃ msg, Satisfies key y.1.statement msg} ≤
      bound (1 / 2 ^ bits) := by
  obtain ⟨g, hg⟩ := simulate A (checkResult key) hf
  change reindex g (byteGame f key A) = game key (reindex g A) at hg
  have b := reindex_bound g hq
  rw [hg] at b
  have he := reindex_prob_eq g.injective (byteGame f key A)
    {r | r.accepted = true ∧ ¬ ∃ msg, Satisfies key r.statement msg}
  rw [hg] at he
  exact le_trans he.symm.le (soundness_budget_prob_le hc b budget)

def labelled (a : Address) : Address := raw (domainInput (label a.1) a.2)

/-- Domain prefixes incur zero loss, without a promise on the prover
or a change to the budget. The payloads here are still logical. -/
theorem labelled_soundness_prob_le {key : Key} {bits queries : ℕ} {A : Adversary}
    (hc : checkKey key bits queries = true) (hq : (byteGame labelled key A).QueryBound q)
    (budget : (∑ i, q i) ≤ queries) :
    ((byteGame labelled key A).runRandom []).toOuterMeasure
      {y | y.1.accepted = true ∧ ¬ ∃ msg, Satisfies key y.1.statement msg} ≤
      bound (1 / 2 ^ bits) := by
  apply byte_soundness_prob_le _ hc hq budget
  intro x _ y _ eq
  obtain ⟨h, h'⟩ := domainInput_inj (congrArg Prod.snd eq)
  exact Prod.ext h h'

end PQZcash.Hinoki.Common.Wire
