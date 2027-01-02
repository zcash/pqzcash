module

public import PQZcash.Hinoki.ZK.FiatShamirForget

@[expose] public section

/-!
# What a discarded attempt leaves in the cache

`FiatShamirForget.lean` replaces the loop over attempts on views by the loop of a simulator that
does nothing for a failed attempt. `JunkLoop.lean` does the same for any attempt, so that an attempt
with two trees, or with a proof of work, can use it. This file has the parts of that step.

* `stopAttempt J P pass` is an attempt of the first loop: `P` when it passes, and `J`, what a failed
  attempt leaves in the cache, when it fails.
* `Footprint A f`: a run of `A` adds at most `f j` entries for the oracle `j`, all of them fresh
  (`exists_fresh_append_of_run`).
* `junkHit`: a cache holds an input that the run added.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open MeasureTheory
open scoped ENNReal

universe uι ud

section ForgetLoop

variable {ι : Type uι} {spec : OracleSpec.{uι, ud, 0} ι} {O β : Type}

/-- One attempt of the loop on views: the attempt `P` with its proof if it passes, and the
entries `J` of a discarded attempt with no proof if it fails. -/
def stopAttempt (J : ProgComp spec Unit) (P : ProgComp spec O) (pass : Bool) :
    ProgComp spec (Option O) :=
  if pass then P >>= fun z => .pure (some z) else J >>= fun _ => .pure none

variable [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)]

/-- A run of the challenger adds entries in front of the cache, at inputs that the cache did not
hold. -/
theorem exists_fresh_append_of_run {α : Type} {A : ProgComp spec α} {L L' : spec.Log} {a : α}
    (h : some (a, L') ∈ (A.run L).support) :
    ∃ hk : spec.Log, L' = hk ++ L ∧ ∀ x ∈ hk.keys, x ∉ L.keys := by
  induction A generalizing L with
  | pure b =>
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj ((PMF.mem_support_pure_iff _ _).mp h))
    exact ⟨[], rfl, by simp⟩
  | query i t k ih =>
    rw [ProgComp.run] at h
    split at h
    · exact ih _ h
    · rename_i hnone
      obtain ⟨r, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
      obtain ⟨hk, rfl, hfresh⟩ := ih r h
      refine ⟨hk ++ [⟨⟨i, t⟩, r⟩], by simp, fun x hx hmem => ?_⟩
      rw [List.keys_append] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hfresh x hx (by simp [hmem])
      · obtain rfl : x = ⟨i, t⟩ := by simpa using hx
        exact List.dlookup_eq_none.mp hnone hmem
  | draw γ k ih =>
    rw [ProgComp.run] at h
    obtain ⟨x, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
    exact ih x h
  | program i t r k ih =>
    rw [ProgComp.run] at h
    split at h
    · exact absurd ((PMF.mem_support_pure_iff _ _).mp h) (by simp)
    · rename_i hnone
      obtain ⟨hk, rfl, hfresh⟩ := ih h
      refine ⟨hk ++ [⟨⟨i, t⟩, r⟩], by simp, fun x hx hmem => ?_⟩
      rw [List.keys_append] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hfresh x hx (by simp [hmem])
      · obtain rfl : x = ⟨i, t⟩ := by simpa using hx
        exact List.dlookup_eq_none.mp hnone hmem

/-- A computation of the challenger adds at most `foot j` entries of oracle `j`. -/
def Footprint {α : Type} (A : ProgComp spec α) (foot : ι → ℕ) : Prop :=
  ∀ (L L' : spec.Log) (a : α), some (a, L') ∈ (A.run L).support →
    ∀ j, L'.count j ≤ L.count j + foot j

/-- The outcomes of a run from the cache `L` that added an input which the cache `K` holds. -/
def junkHit (L K : spec.Log) : Set (Option (Unit × spec.Log)) :=
  {o | ∃ y ∈ o, ∃ x ∈ y.2.keys, x ∉ L.keys ∧ x ∈ K.keys}

omit [∀ i, Fintype (spec.range i)] [∀ i, Nonempty (spec.range i)] in
/-- A cache that holds one of the entries `hk` which a run added to `l` is a hit of that run. -/
theorem junkHit_of_not_unasked {l hk K : spec.Log} (hfresh : ∀ x ∈ hk.keys, x ∉ l.keys)
    (hK : ¬Unasked hk K) : (some ((), hk ++ l) : Option (Unit × spec.Log)) ∈ junkHit l K := by
  obtain ⟨x, hx, hmem⟩ : ∃ x ∈ hk.keys, x ∈ K.keys := by
    by_contra hne
    exact hK fun x hx hmem => hne ⟨x, hx, hmem⟩
  exact ⟨((), hk ++ l), rfl, x, by simp [hx], hfresh x hx, hmem⟩

end ForgetLoop

end PQZcash.Hinoki.ZK
