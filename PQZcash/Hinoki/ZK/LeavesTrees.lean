module

public import PQZcash.Hinoki.ZK.LeavesRetry
public import PQZcash.Hinoki.ZK.HiddenRun

@[expose] public section

/-!
# The leaves of two commitments

An attempt of the prover commits twice: to `m₁` salted columns, and, after some rounds, to `m₂` more
salted columns that depend on those rounds. This file has the salted columns of both commitments as
one family of `m₁ + m₂` columns, and the type of the two stages of an attempt. `LeavesOpen.lean`
proves the hiding of the leaves for such attempts with an early opening.

* `bothList`: the pairs of the inputs and digests of both commitments. `leafInputs_append` splits
  their inputs.
* `not_good_append`: two equal salted columns among the `m₁ + m₂` are two equal ones in a commitment
  or a column of the second that is equal to one of the first. `second_fresh` is the freshness of
  the second commitment.
* `Choose₁`, `Choose₂`: the stages of an attempt. A stage may stop the attempt.
* `tryMid₂`, `tryPost₂`: the second stage and the last phase after one attempt.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open MeasureTheory
open scoped ENNReal

universe uι ud

/-! ## The positions of two commitments -/

section Positions

variable {m₁ m₂ : ℕ}

/-- The positions of both commitments, in the order in which the honest prover's leaf entries
sit in the cache: the second commitment first. -/
def bothList (m₁ m₂ : ℕ) : List (Fin (m₁ + m₂)) :=
  (List.finRange m₂).reverse.map (Fin.natAdd m₁) ++
    (List.finRange m₁).reverse.map (Fin.castAdd m₂)

/-- Every position is listed. -/
theorem mem_bothList (j : Fin (m₁ + m₂)) : j ∈ bothList m₁ m₂ := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [bothList]

/-- No position is listed twice. -/
theorem nodup_bothList : (bothList m₁ m₂).Nodup := by
  rw [bothList, List.nodup_append]
  refine ⟨(List.nodup_reverse.mpr (List.nodup_finRange m₂)).map (Fin.natAdd_injective m₂ m₁),
    (List.nodup_reverse.mpr (List.nodup_finRange m₁)).map (Fin.castAdd_injective m₁ m₂), ?_⟩
  intro a ha b hb hab
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hb
  have := congrArg Fin.val hab
  simp at this
  omega

variable {ι : Type uι} {spec : OracleSpec.{uι, ud, 0} ι}

/-- The entries at the positions of both commitments are those of the second commitment, then
those of the first. -/
theorem entriesAt_bothList (i : ι) (x₁ : Fin m₁ → spec.domain i) (x₂ : Fin m₂ → spec.domain i)
    (d₁ : Fin m₁ → spec.range i) (d₂ : Fin m₂ → spec.range i) :
    entriesAt i (bothList m₁ m₂) (Fin.append x₁ x₂) (Fin.append d₁ d₂) =
      entriesAt i (List.finRange m₂).reverse x₂ d₂ ++
        entriesAt i (List.finRange m₁).reverse x₁ d₁ := by
  have key : ∀ (t t' : spec.domain i) (r r' : spec.range i), t = t' → r = r' →
      (⟨⟨i, t⟩, r⟩ : Σ x : spec.Query, spec.range x.1) = ⟨⟨i, t'⟩, r'⟩ := by
    rintro _ _ _ _ rfl rfl
    rfl
  rw [bothList, entriesAt, entriesAt, entriesAt, List.map_append, List.map_map, List.map_map]
  congr 1
  · exact List.map_congr_left fun j _ =>
      key _ _ _ _ (Fin.append_right x₁ x₂ j) (Fin.append_right d₁ d₂ j)
  · exact List.map_congr_left fun j _ =>
      key _ _ _ _ (Fin.append_left x₁ x₂ j) (Fin.append_left d₁ d₂ j)

end Positions

section Two

variable {ι : Type uι} {spec : OracleSpec.{uι, ud, 0} ι} {ℓ : ι} {Salt Row : Type} {m₁ m₂ : ℕ}
  [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)] [Fintype Salt] [Nonempty Salt]
  (enc : Salt → Row → spec.domain ℓ) {Aux₁ Aux' β : Type}

omit [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)] [Fintype Salt] [Nonempty Salt] in
/-- The leaf inputs of both commitments are those of the first, then those of the second. -/
theorem leafInputs_append (rows₁ : Fin m₁ → Row) (rows₂ : Fin m₂ → Row)
    (s : Fin (m₁ + m₂) → Salt) :
    leafInputs enc (Fin.append rows₁ rows₂) s =
      Fin.append (leafInputs enc rows₁ fun j => s (Fin.castAdd m₂ j))
        (leafInputs enc rows₂ fun j => s (Fin.natAdd m₁ j)) := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [leafInputs]

variable {mid₁ : (Fin m₁ → spec.range ℓ) → MultiOracleComp spec ((Fin m₂ → Row) × Option Aux₁)}
  {mid₂ : (Fin m₁ → spec.range ℓ) → (Fin m₂ → spec.range ℓ) → Aux₁ →
    MultiOracleComp spec (Finset (Fin (m₁ + m₂)) × Aux')}
  {post : (Fin (m₁ + m₂) → Option Salt) → Aux' → MultiOracleComp spec β}

omit [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)] [Fintype Salt] [Nonempty Salt] in
/-- The leaf input of a position of the first commitment. -/
theorem leafInputs_append_left (rows₁ : Fin m₁ → Row) (rows₂ : Fin m₂ → Row)
    (s : Fin (m₁ + m₂) → Salt) (j : Fin m₁) :
    leafInputs enc (Fin.append rows₁ rows₂) s (Fin.castAdd m₂ j) =
      leafInputs enc rows₁ (fun j => s (Fin.castAdd m₂ j)) j := by
  simp [leafInputs]

omit [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)] [Fintype Salt] [Nonempty Salt] in
/-- The leaf input of a position of the second commitment. -/
theorem leafInputs_append_right (rows₁ : Fin m₁ → Row) (rows₂ : Fin m₂ → Row)
    (s : Fin (m₁ + m₂) → Salt) (j : Fin m₂) :
    leafInputs enc (Fin.append rows₁ rows₂) s (Fin.natAdd m₁ j) =
      leafInputs enc rows₂ (fun j => s (Fin.natAdd m₁ j)) j := by
  simp [leafInputs]

omit [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)] [Fintype Salt] [Nonempty Salt] in
/-- If the leaf inputs of the first commitment are not distinct and fresh, those of both
commitments are not distinct and fresh on any later cache. -/
theorem not_good_append {rows₁ : Fin m₁ → Row} {s : Fin (m₁ + m₂) → Salt} {l₁ : spec.Log}
    (hbad : ¬(Function.Injective (leafInputs enc rows₁ fun j => s (Fin.castAdd m₂ j)) ∧
      ∀ j, (⟨ℓ, leafInputs enc rows₁ (fun j => s (Fin.castAdd m₂ j)) j⟩ : spec.Query) ∉
        l₁.keys))
    (rows₂ : Fin m₂ → Row) (new : spec.Log) :
    ¬(Function.Injective (leafInputs enc (Fin.append rows₁ rows₂) s) ∧
      ∀ j, (⟨ℓ, leafInputs enc (Fin.append rows₁ rows₂) s j⟩ : spec.Query) ∉
        (new ++ l₁).keys) := by
  rintro ⟨hinj, hfresh⟩
  refine hbad ⟨fun i j hij => ?_, fun j hj => ?_⟩
  · refine Fin.castAdd_injective _ _ (hinj ?_)
    rw [leafInputs_append_left, leafInputs_append_left]
    exact hij
  · refine hfresh (Fin.castAdd m₂ j) ?_
    rw [leafInputs_append_left, List.keys_append, List.mem_append]
    exact Or.inr hj

omit [∀ i, Fintype (spec.range i)] [∀ i, Nonempty (spec.range i)] [Fintype Salt]
  [Nonempty Salt] in
/-- If the leaf inputs of both commitments are distinct and fresh in the cache `r₂` of the
delayed attempt, those of the second commitment are distinct and fresh in the honest cache
`l₂`, which has the entries of the first leaves in addition. -/
theorem second_fresh {rows₁ : Fin m₁ → Row} {rows₂ : Fin m₂ → Row} {s : Fin (m₁ + m₂) → Salt}
    {d₁ : Fin m₁ → spec.range ℓ} {l₂ r₂ : spec.Log}
    (hinj : Function.Injective (leafInputs enc (Fin.append rows₁ rows₂) s))
    (hfresh : ∀ j, (⟨ℓ, leafInputs enc (Fin.append rows₁ rows₂) s j⟩ : spec.Query) ∉ r₂.keys)
    (hrel : HiddenIn (entriesAt ℓ (List.finRange m₁).reverse
      (leafInputs enc rows₁ fun j => s (Fin.castAdd m₂ j)) d₁) l₂ r₂) :
    Function.Injective (leafInputs enc rows₂ fun j => s (Fin.natAdd m₁ j)) ∧
      ∀ j, l₂.dlookup
        (⟨ℓ, leafInputs enc rows₂ (fun j => s (Fin.natAdd m₁ j)) j⟩ : spec.Query) = none := by
  refine ⟨fun i j hij => ?_, fun j => ?_⟩
  · refine Fin.natAdd_injective _ _ (hinj ?_)
    rw [leafInputs_append_right, leafInputs_append_right]
    exact hij
  · rw [hrel, Option.or_eq_none_iff]
    refine ⟨List.dlookup_eq_none.mpr fun hmem => ?_, List.dlookup_eq_none.mpr ?_⟩
    · obtain ⟨i, -, heq⟩ := mem_keys_entriesAt.mp hmem
      have h := hinj (a₁ := Fin.castAdd m₂ i) (a₂ := Fin.natAdd m₁ j) (by
        rw [leafInputs_append_left, leafInputs_append_right]
        exact eq_of_heq (Sigma.mk.inj heq).2)
      have := congrArg Fin.val h
      simp at this
      omega
    · have := hfresh (Fin.natAdd m₁ j)
      rwa [leafInputs_append_right] at this

end Two

section Loop

variable {ι : Type uι} {spec : OracleSpec.{uι, ud, 0} ι} {ℓ : ι} {Salt Row Mid Msg : Type}
  {m₁ m₂ : ℕ}

/-- The first stage of an attempt after its first leaves are hashed. It returns the columns of the
second commitment, and a state for the second stage or `none`. `none` is a public failure
before the second commitment: the second columns are not hashed and nothing is opened. -/
abbrev Choose₁ (spec : OracleSpec.{uι, ud, 0} ι) (ℓ : ι) (Row Mid : Type) (m₁ m₂ : ℕ) : Type _ :=
  (Fin m₁ → spec.range ℓ) → MultiOracleComp spec ((Fin m₂ → Row) × Option Mid)

/-- The second stage of an attempt, after its second leaves are hashed. It returns the opened
positions of both commitments with a message, or `none` for a public failure. -/
abbrev Choose₂ (spec : OracleSpec.{uι, ud, 0} ι) (ℓ : ι) (Mid Msg : Type) (m₁ m₂ : ℕ) : Type _ :=
  (Fin m₂ → spec.range ℓ) → Mid → MultiOracleComp spec (Option (Finset (Fin (m₁ + m₂)) × Msg))

variable (enc : Salt → Row → spec.domain ℓ)

variable [Fintype Salt] [Nonempty Salt] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)]

variable [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] {β : Type}

/-- The second stage of one attempt: run `ch₂₀`, open the positions of a success and nothing after a
failure, and keep the digests with the result. -/
def tryMid₂ (ch₂₀ : Choose₂ spec ℓ Mid Msg m₁ m₂) (d₁ : Fin m₁ → spec.range ℓ)
    (d₂ : Fin m₂ → spec.range ℓ) (a : Mid) :
    MultiOracleComp spec (Finset (Fin (m₁ + m₂)) ×
      Option ((Fin (m₁ + m₂) → spec.range ℓ) × Finset (Fin (m₁ + m₂)) × Msg)) :=
  ch₂₀ d₂ a >>= fun r =>
    .pure ((r.map Prod.fst).getD ∅, r.map fun Im => (Fin.append d₁ d₂, Im.1, Im.2))

/-- The last phase after one attempt: `post` on the proof of a success, and `rest` after a
failure in either stage. `rest` is the later attempts with the last phase. -/
def tryPost₂ (post : Option (LeafOut spec ℓ Salt Msg (m₁ + m₂)) → MultiOracleComp spec β)
    (rest : MultiOracleComp spec β) (salts : Fin (m₁ + m₂) → Option Salt)
    (a : Option ((Fin (m₁ + m₂) → spec.range ℓ) × Finset (Fin (m₁ + m₂)) × Msg)) :
    MultiOracleComp spec β :=
  match a with
  | some x => post (some (x.1, x.2.1, x.2.2, salts))
  | none => rest

end Loop

end PQZcash.Hinoki.ZK
