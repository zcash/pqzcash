module

public import PQZcash.Hinoki.ZK.FiatShamirOpenRoot
public import PQZcash.Hinoki.ZK.WorkSchedule

@[expose] public section

/-!
# The transcript inputs of a schedule with proofs of work, with an early opening

The retry theorem with an early opening (`FiatShamirOpen.lean`) already runs every stage as a
chain of queries with a stop rule (`OpenRules`), so a search for a nonce is a run of rounds of
a stage: each rejected answer is a block of the tape, a query of the attempt and an entry of
the cache, in published and in discarded attempts. What the theorem takes as input is that
the view of an honest attempt is rarely out of order for a cache (`OpenClean`, with its `σ`).
`WorkSchedule.lean` has the lemmas on one chain. This file proves it from the shape of the
schedule for the three stages of the format with an early opening.

## The shape

`OpenShape` says of every round of a stage that it is a main round or a round of a search, read off
the blocks so far by `seed₁`, `seed₂` and `seed₃`.

* A main round (`none`). Its input holds the first root and is not an input of a search. Two
  main rounds of one run have different inputs, in one stage and in two.
* A round of a search (`some (p, k)`). Its input is `winp (dg x) k`, where `x` is the block at
  position `p` of the stage and `k` holds the nonce. `winp` is injective in the seed and, for
  a fixed seed, in `k`.

## Results

* `viewClean₃_of_shape`: a view of consumed blocks whose seeds are distinct and have no input
  in the cache is `ViewClean₃`.
* `openClean_of_shape`: for a cache with at most `q τ` transcript entries, `OpenClean` holds
  with `σ = N * (q τ * δ + N * δ)`, `N = N₁ + N₂ + N₃`, where `δ` bounds the chance that `dg`
  of a uniform block equals a fixed seed. The first term is the chance that the cache holds an
  input of a search, and the second that two seeds are equal. Every block of the three tapes
  is counted as a possible seed.

`N₁`, `N₂` and `N₃` are the lengths of the tapes: every round of the schedule and, for every search,
its cap. The probability that a search reaches its cap is part of the probability that an attempt
fails, not of this bound.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open MeasureTheory
open scoped ENNReal

universe uι ud

/-! ## Two chains -/

section Chains

variable {T : Type*} {B D Kx : Type}

/-- **No input of one chain is an input of another.** Let every round of two chains be a main
round or a round of a search. If a main round of the first and one of the second have
different inputs, and the seeds of the blocks of the first differ from those of the second,
then no input of the first chain is an input of the second. -/
theorem chainInputs_disjoint {dg : B → D} {winp : D → Kx → T} {next next' : List B → T}
    {seed seed' : List B → Option (ℕ × Kx)} {b b' : List B}
    (hinjd : ∀ d d' k k', winp d k = winp d' k' → d = d')
    (hmain : ∀ i < b.length, seed (b.take i) = none → ∀ d k, next (b.take i) ≠ winp d k)
    (hwork : ∀ i < b.length, ∀ p k, seed (b.take i) = some (p, k) →
      ∃ x, b[p]? = some x ∧ next (b.take i) = winp (dg x) k)
    (hmain' : ∀ j < b'.length, seed' (b'.take j) = none → ∀ d k, next' (b'.take j) ≠ winp d k)
    (hwork' : ∀ j < b'.length, ∀ p k, seed' (b'.take j) = some (p, k) →
      ∃ x, b'[p]? = some x ∧ next' (b'.take j) = winp (dg x) k)
    (hcross : ∀ i < b.length, ∀ j < b'.length, seed (b.take i) = none →
      seed' (b'.take j) = none → next (b.take i) ≠ next' (b'.take j))
    (hdisj : ∀ x ∈ b, ∀ x' ∈ b', dg x ≠ dg x') :
    ∀ t ∈ chainInputs next [] b, t ∉ chainInputs next' [] b' := by
  intro t ht ht'
  obtain ⟨i, hi, rfl⟩ := mem_chainInputs ht
  obtain ⟨j, hj, he⟩ := mem_chainInputs ht'
  simp only [List.nil_append] at he
  cases hs : seed (b.take i) with
  | none =>
    cases hs' : seed' (b'.take j) with
    | none => exact hcross i hi j hj hs hs' he
    | some pk =>
      obtain ⟨x, -, hx⟩ := hwork' j hj pk.1 pk.2 hs'
      exact hmain i hi hs _ _ (he.trans hx)
  | some pk =>
    obtain ⟨x, hp, hx⟩ := hwork i hi pk.1 pk.2 hs
    cases hs' : seed' (b'.take j) with
    | none => exact hmain' j hj hs' _ _ (he.symm.trans hx)
    | some pk' =>
      obtain ⟨x', hp', hx'⟩ := hwork' j hj pk'.1 pk'.2 hs'
      exact hdisj x (List.mem_of_getElem? hp) x' (List.mem_of_getElem? hp')
        (hinjd _ _ _ _ (hx.symm.trans (he.trans hx')))

end Chains

/-! ## The shape of a prover with searches -/

section Shape

variable {ι : Type uι} {spec : OracleSpec.{uι, ud, 0} ι} {τ ℓ : ι}
  {Salt Row V Tr₁ Tr₂ R₁ R₂ Out : Type} {m₁ m₂ : ℕ}
  {F : FSFormat₃ spec τ ℓ Salt Row V Tr₁ Tr₂ R₁ R₂ Out m₁ m₂} {Ω D Kx : Type}

/-- The shape of the three stages of a prover with searches and an early opening. `seed₁`,
`seed₂` and `seed₃` read the kind of the next round off the blocks so far: `none` for a main
round, and `some (p, k)` for the round of a search with the index `k` whose seed is `dg` of the
block at position `p` of the stage. The laws are stated for the rounds that run (`Running`).

* `winp_seed`, `winp_index`: the input of a search determines its seed, and for a fixed seed
  its index, among the indices that occur (`kval`).
* `main₁`, `main₂`, `main₃`: the input of a main round holds the first root and is not an input
  of a search.
* `work₁`, `work₂`, `work₃`: the input of a round of a search.
* `sep₁`, `sep₂`, `sep₃`: two main rounds of one stage have different inputs, and a round of a
  search has another `(p, k)` than every later round.
* `cross₁₂`, `cross₁₃`, `cross₂₃`: main rounds of two stages have different inputs. -/
structure OpenShape (P : FSProver₃ F Ω) (S : OpenRules Ω (spec.range τ))
    (rootOf : spec.domain τ → R₁) (dg : spec.range τ → D) (winp : D → Kx → spec.domain τ)
    (kval : Kx → Prop) (seed₁ : Ω → List (spec.range τ) → Option (ℕ × Kx))
    (seed₂ : Ω → List (spec.range τ) → List (spec.range τ) → Option (ℕ × Kx))
    (seed₃ : Ω → List (spec.range τ) → List (spec.range τ) → List (spec.range τ) →
      Option (ℕ × Kx)) : Prop where
  winp_seed : ∀ d d' k k', winp d k = winp d' k' → d = d'
  winp_index : ∀ d k k', kval k → kval k' → winp d k = winp d k' → k = k'
  main₁ : ∀ ω r₁ bs, S.stop₁ ω bs = false → seed₁ ω bs = none →
    rootOf (P.next₁ ω r₁ bs) = r₁ ∧ ∀ d k, P.next₁ ω r₁ bs ≠ winp d k
  work₁ : ∀ ω r₁ bs p k, S.stop₁ ω bs = false → seed₁ ω bs = some (p, k) →
    ∃ x, bs[p]? = some x ∧ kval k ∧ P.next₁ ω r₁ bs = winp (dg x) k
  sep₁ : ∀ ω r₁ b, Running (S.stop₁ ω) b → ∀ i j, i < j → j < b.length →
    (seed₁ ω (b.take i) = none → seed₁ ω (b.take j) = none →
      P.next₁ ω r₁ (b.take i) ≠ P.next₁ ω r₁ (b.take j)) ∧
    (seed₁ ω (b.take i) ≠ none → seed₁ ω (b.take i) ≠ seed₁ ω (b.take j))
  main₂ : ∀ ω r₁ r₂ b₁ bs, S.stop₂ ω b₁ bs = false → seed₂ ω b₁ bs = none →
    rootOf (P.next₂ ω r₁ r₂ b₁ bs) = r₁ ∧ ∀ d k, P.next₂ ω r₁ r₂ b₁ bs ≠ winp d k
  work₂ : ∀ ω r₁ r₂ b₁ bs p k, S.stop₂ ω b₁ bs = false → seed₂ ω b₁ bs = some (p, k) →
    ∃ x, bs[p]? = some x ∧ kval k ∧ P.next₂ ω r₁ r₂ b₁ bs = winp (dg x) k
  sep₂ : ∀ ω r₁ r₂ b₁ b, Running (S.stop₂ ω b₁) b → ∀ i j, i < j → j < b.length →
    (seed₂ ω b₁ (b.take i) = none → seed₂ ω b₁ (b.take j) = none →
      P.next₂ ω r₁ r₂ b₁ (b.take i) ≠ P.next₂ ω r₁ r₂ b₁ (b.take j)) ∧
    (seed₂ ω b₁ (b.take i) ≠ none → seed₂ ω b₁ (b.take i) ≠ seed₂ ω b₁ (b.take j))
  main₃ : ∀ ω t₁ t₂ σ b₁ b₂ bs, S.stop₃ ω b₁ b₂ bs = false → seed₃ ω b₁ b₂ bs = none →
    rootOf (P.next₃ ω t₁ t₂ σ b₁ b₂ bs) = F.root₁ t₁ ∧
      ∀ d k, P.next₃ ω t₁ t₂ σ b₁ b₂ bs ≠ winp d k
  work₃ : ∀ ω t₁ t₂ σ b₁ b₂ bs p k, S.stop₃ ω b₁ b₂ bs = false →
    seed₃ ω b₁ b₂ bs = some (p, k) →
      ∃ x, bs[p]? = some x ∧ kval k ∧ P.next₃ ω t₁ t₂ σ b₁ b₂ bs = winp (dg x) k
  sep₃ : ∀ ω t₁ t₂ σ b₁ b₂ b, Running (S.stop₃ ω b₁ b₂) b → ∀ i j, i < j → j < b.length →
    (seed₃ ω b₁ b₂ (b.take i) = none → seed₃ ω b₁ b₂ (b.take j) = none →
      P.next₃ ω t₁ t₂ σ b₁ b₂ (b.take i) ≠ P.next₃ ω t₁ t₂ σ b₁ b₂ (b.take j)) ∧
    (seed₃ ω b₁ b₂ (b.take i) ≠ none → seed₃ ω b₁ b₂ (b.take i) ≠ seed₃ ω b₁ b₂ (b.take j))
  cross₁₂ : ∀ ω r₁ r₂ b₁ b₂, Running (S.stop₁ ω) b₁ → Running (S.stop₂ ω b₁) b₂ →
    ∀ i < b₁.length, ∀ j < b₂.length, seed₁ ω (b₁.take i) = none →
      seed₂ ω b₁ (b₂.take j) = none →
        P.next₁ ω r₁ (b₁.take i) ≠ P.next₂ ω r₁ r₂ b₁ (b₂.take j)
  cross₁₃ : ∀ ω r₁ t₁ t₂ σ b₁ b₂ b₃, Running (S.stop₁ ω) b₁ → Running (S.stop₃ ω b₁ b₂) b₃ →
    ∀ i < b₁.length, ∀ j < b₃.length, seed₁ ω (b₁.take i) = none →
      seed₃ ω b₁ b₂ (b₃.take j) = none →
        P.next₁ ω r₁ (b₁.take i) ≠ P.next₃ ω t₁ t₂ σ b₁ b₂ (b₃.take j)
  cross₂₃ : ∀ ω r₁ r₂ t₁ t₂ σ b₁ b₂ b₃, Running (S.stop₂ ω b₁) b₂ →
    Running (S.stop₃ ω b₁ b₂) b₃ → ∀ i < b₂.length, ∀ j < b₃.length,
      seed₂ ω b₁ (b₂.take i) = none → seed₃ ω b₁ b₂ (b₃.take j) = none →
        P.next₂ ω r₁ r₂ b₁ (b₂.take i) ≠ P.next₃ ω t₁ t₂ σ b₁ b₂ (b₃.take j)

/-- A view of consumed blocks whose seeds are new is in order for the cache: the seeds of the
blocks of each stage are distinct, those of two stages differ, and the cache holds no input of
a search with one of these seeds. -/
theorem viewClean₃_of_shape {P : FSProver₃ F Ω} {S : OpenRules Ω (spec.range τ)}
    {rootOf : spec.domain τ → R₁} {dg : spec.range τ → D} {winp : D → Kx → spec.domain τ}
    {kval : Kx → Prop} {seed₁ : Ω → List (spec.range τ) → Option (ℕ × Kx)}
    {seed₂ : Ω → List (spec.range τ) → List (spec.range τ) → Option (ℕ × Kx)}
    {seed₃ : Ω → List (spec.range τ) → List (spec.range τ) → List (spec.range τ) →
      Option (ℕ × Kx)}
    (hS : OpenShape P S rootOf dg winp kval seed₁ seed₂ seed₃) (ω : Ω) (K : spec.Log)
    {b₁ b₂ b₃ : List (spec.range τ)} (hr₁ : Running (S.stop₁ ω) b₁)
    (hr₂ : Running (S.stop₂ ω b₁) b₂) (hr₃ : Running (S.stop₃ ω b₁ b₂) b₃)
    (hnd₁ : (b₁.map dg).Nodup) (hnd₂ : (b₂.map dg).Nodup) (hnd₃ : (b₃.map dg).Nodup)
    (hd₁₂ : ∀ x ∈ b₁, ∀ x' ∈ b₂, dg x ≠ dg x') (hd₁₃ : ∀ x ∈ b₁, ∀ x' ∈ b₃, dg x ≠ dg x')
    (hd₂₃ : ∀ x ∈ b₂, ∀ x' ∈ b₃, dg x ≠ dg x')
    (hK₁ : ∀ x ∈ b₁, ∀ k, (⟨τ, winp (dg x) k⟩ : spec.Query) ∉ K.keys)
    (hK₂ : ∀ x ∈ b₂, ∀ k, (⟨τ, winp (dg x) k⟩ : spec.Query) ∉ K.keys)
    (hK₃ : ∀ x ∈ b₃, ∀ k, (⟨τ, winp (dg x) k⟩ : spec.Query) ∉ K.keys) :
    ViewClean₃ F rootOf (P.view ω b₁ b₂ b₃) K := by
  have take : ∀ (b : List (spec.range τ)) (i p : ℕ) (x : spec.range τ),
      (b.take i)[p]? = some x → b[p]? = some x := by
    intro b i p x hp
    rw [List.getElem?_take] at hp
    split_ifs at hp
    exact hp
  -- The rounds of each stage, in the form of `chainInputs_clean` and `chainInputs_disjoint`.
  have m₁ : ∀ r₁, ∀ i < b₁.length, seed₁ ω (b₁.take i) = none →
      rootOf (P.next₁ ω r₁ (b₁.take i)) = r₁ ∧ ∀ d k, P.next₁ ω r₁ (b₁.take i) ≠ winp d k :=
    fun r₁ i hi hs => hS.main₁ ω r₁ _ (hr₁ i hi) hs
  have w₁ : ∀ r₁, ∀ i < b₁.length, ∀ p k, seed₁ ω (b₁.take i) = some (p, k) →
      ∃ x, b₁[p]? = some x ∧ kval k ∧ P.next₁ ω r₁ (b₁.take i) = winp (dg x) k :=
    fun r₁ i hi p k hs => by
      obtain ⟨x, hp, hx⟩ := hS.work₁ ω r₁ _ p k (hr₁ i hi) hs
      exact ⟨x, take _ i p x hp, hx⟩
  have m₂ : ∀ r₁ r₂, ∀ i < b₂.length, seed₂ ω b₁ (b₂.take i) = none →
      rootOf (P.next₂ ω r₁ r₂ b₁ (b₂.take i)) = r₁ ∧
        ∀ d k, P.next₂ ω r₁ r₂ b₁ (b₂.take i) ≠ winp d k :=
    fun r₁ r₂ i hi hs => hS.main₂ ω r₁ r₂ b₁ _ (hr₂ i hi) hs
  have w₂ : ∀ r₁ r₂, ∀ i < b₂.length, ∀ p k, seed₂ ω b₁ (b₂.take i) = some (p, k) →
      ∃ x, b₂[p]? = some x ∧ kval k ∧ P.next₂ ω r₁ r₂ b₁ (b₂.take i) = winp (dg x) k :=
    fun r₁ r₂ i hi p k hs => by
      obtain ⟨x, hp, hx⟩ := hS.work₂ ω r₁ r₂ b₁ _ p k (hr₂ i hi) hs
      exact ⟨x, take _ i p x hp, hx⟩
  have m₃ : ∀ t₁ t₂ σ, ∀ i < b₃.length, seed₃ ω b₁ b₂ (b₃.take i) = none →
      rootOf (P.next₃ ω t₁ t₂ σ b₁ b₂ (b₃.take i)) = F.root₁ t₁ ∧
        ∀ d k, P.next₃ ω t₁ t₂ σ b₁ b₂ (b₃.take i) ≠ winp d k :=
    fun t₁ t₂ σ i hi hs => hS.main₃ ω t₁ t₂ σ b₁ b₂ _ (hr₃ i hi) hs
  have w₃ : ∀ t₁ t₂ σ, ∀ i < b₃.length, ∀ p k, seed₃ ω b₁ b₂ (b₃.take i) = some (p, k) →
      ∃ x, b₃[p]? = some x ∧ kval k ∧ P.next₃ ω t₁ t₂ σ b₁ b₂ (b₃.take i) = winp (dg x) k :=
    fun t₁ t₂ σ i hi p k hs => by
      obtain ⟨x, hp, hx⟩ := hS.work₃ ω t₁ t₂ σ b₁ b₂ _ p k (hr₃ i hi) hs
      exact ⟨x, take _ i p x hp, hx⟩
  have h₁ : ∀ r₁, (chainInputs (P.next₁ ω r₁) [] b₁).Nodup ∧
      ∀ t ∈ chainInputs (P.next₁ ω r₁) [] b₁, (⟨τ, t⟩ : spec.Query) ∈ K.keys →
        rootOf t = r₁ := fun r₁ =>
    chainInputs_clean (hitK := fun t => (⟨τ, t⟩ : spec.Query) ∈ K.keys) (dg := dg) (b := b₁)
      (seed := seed₁ ω) (next := P.next₁ ω r₁) hS.winp_seed hS.winp_index (m₁ r₁) (w₁ r₁)
      (hS.sep₁ ω r₁ b₁ hr₁) hnd₁ hK₁
  have h₂ : ∀ r₁ r₂, (chainInputs (P.next₂ ω r₁ r₂ b₁) [] b₂).Nodup ∧
      ∀ t ∈ chainInputs (P.next₂ ω r₁ r₂ b₁) [] b₂, (⟨τ, t⟩ : spec.Query) ∈ K.keys →
        rootOf t = r₁ := fun r₁ r₂ =>
    chainInputs_clean (hitK := fun t => (⟨τ, t⟩ : spec.Query) ∈ K.keys) (dg := dg) (b := b₂)
      (seed := seed₂ ω b₁) (next := P.next₂ ω r₁ r₂ b₁) hS.winp_seed hS.winp_index (m₂ r₁ r₂)
      (w₂ r₁ r₂) (hS.sep₂ ω r₁ r₂ b₁ b₂ hr₂) hnd₂ hK₂
  have h₃ : ∀ t₁ t₂ σ, (chainInputs (P.next₃ ω t₁ t₂ σ b₁ b₂) [] b₃).Nodup ∧
      ∀ t ∈ chainInputs (P.next₃ ω t₁ t₂ σ b₁ b₂) [] b₃, (⟨τ, t⟩ : spec.Query) ∈ K.keys →
        rootOf t = F.root₁ t₁ := fun t₁ t₂ σ =>
    chainInputs_clean (hitK := fun t => (⟨τ, t⟩ : spec.Query) ∈ K.keys) (dg := dg) (b := b₃)
      (seed := seed₃ ω b₁ b₂) (next := P.next₃ ω t₁ t₂ σ b₁ b₂) hS.winp_seed hS.winp_index
      (m₃ t₁ t₂ σ) (w₃ t₁ t₂ σ) (hS.sep₃ ω t₁ t₂ σ b₁ b₂ b₃ hr₃) hnd₃ hK₃
  have d₁₂ : ∀ r₁ r₂, ∀ t ∈ chainInputs (P.next₁ ω r₁) [] b₁,
      t ∉ chainInputs (P.next₂ ω r₁ r₂ b₁) [] b₂ := fun r₁ r₂ =>
    chainInputs_disjoint (dg := dg) (seed := seed₁ ω) (seed' := seed₂ ω b₁) hS.winp_seed
      (fun i hi hs => (m₁ r₁ i hi hs).2)
      (fun i hi p k hs => (w₁ r₁ i hi p k hs).imp fun _ h => ⟨h.1, h.2.2⟩)
      (fun i hi hs => (m₂ r₁ r₂ i hi hs).2)
      (fun i hi p k hs => (w₂ r₁ r₂ i hi p k hs).imp fun _ h => ⟨h.1, h.2.2⟩)
      (hS.cross₁₂ ω r₁ r₂ b₁ b₂ hr₁ hr₂) hd₁₂
  have d₁₃ : ∀ r₁ t₁ t₂ σ, ∀ t ∈ chainInputs (P.next₁ ω r₁) [] b₁,
      t ∉ chainInputs (P.next₃ ω t₁ t₂ σ b₁ b₂) [] b₃ := fun r₁ t₁ t₂ σ =>
    chainInputs_disjoint (dg := dg) (seed := seed₁ ω) (seed' := seed₃ ω b₁ b₂) hS.winp_seed
      (fun i hi hs => (m₁ r₁ i hi hs).2)
      (fun i hi p k hs => (w₁ r₁ i hi p k hs).imp fun _ h => ⟨h.1, h.2.2⟩)
      (fun i hi hs => (m₃ t₁ t₂ σ i hi hs).2)
      (fun i hi p k hs => (w₃ t₁ t₂ σ i hi p k hs).imp fun _ h => ⟨h.1, h.2.2⟩)
      (hS.cross₁₃ ω r₁ t₁ t₂ σ b₁ b₂ b₃ hr₁ hr₃) hd₁₃
  have d₂₃ : ∀ r₁ r₂ t₁ t₂ σ, ∀ t ∈ chainInputs (P.next₂ ω r₁ r₂ b₁) [] b₂,
      t ∉ chainInputs (P.next₃ ω t₁ t₂ σ b₁ b₂) [] b₃ := fun r₁ r₂ t₁ t₂ σ =>
    chainInputs_disjoint (dg := dg) (seed := seed₂ ω b₁) (seed' := seed₃ ω b₁ b₂) hS.winp_seed
      (fun i hi hs => (m₂ r₁ r₂ i hi hs).2)
      (fun i hi p k hs => (w₂ r₁ r₂ i hi p k hs).imp fun _ h => ⟨h.1, h.2.2⟩)
      (fun i hi hs => (m₃ t₁ t₂ σ i hi hs).2)
      (fun i hi p k hs => (w₃ t₁ t₂ σ i hi p k hs).imp fun _ h => ⟨h.1, h.2.2⟩)
      (hS.cross₂₃ ω r₁ r₂ t₁ t₂ σ b₁ b₂ b₃ hr₂ hr₃) hd₂₃
  have e₁ := fun r₁ => P.inputs₁_view ω r₁ b₁ b₂ b₃
  have e₂ := fun r₁ r₂ => P.inputs₂_view ω r₁ r₂ b₁ b₂ b₃
  have e₃ := fun t₁ t₂ σ => P.inputs₃_view ω t₁ t₂ σ b₁ b₂ b₃
  refine ⟨⟨fun r₁ => ?_, fun r₁ r₂ => ?_, fun r₁ r₂ t ht ht' => ?_, fun r₁ t ht => ?_,
    fun r₁ r₂ t ht => ?_⟩, fun t₁ t₂ σ => ?_, fun r₁ t₁ t₂ σ t ht ht' => ?_,
    fun r₁ r₂ t₁ t₂ σ t ht ht' => ?_, fun t₁ t₂ σ t ht => ?_⟩
  · exact (e₁ r₁).symm ▸ (h₁ r₁).1
  · exact (e₂ r₁ r₂).symm ▸ (h₂ r₁ r₂).1
  · exact d₁₂ r₁ r₂ t ((e₁ r₁) ▸ ht) ((e₂ r₁ r₂) ▸ ht')
  · exact (h₁ r₁).2 t ((e₁ r₁) ▸ ht)
  · exact (h₂ r₁ r₂).2 t ((e₂ r₁ r₂) ▸ ht)
  · exact (e₃ t₁ t₂ σ).symm ▸ (h₃ t₁ t₂ σ).1
  · exact d₁₃ r₁ t₁ t₂ σ t ((e₁ r₁) ▸ ht) ((e₃ t₁ t₂ σ) ▸ ht')
  · exact d₂₃ r₁ r₂ t₁ t₂ σ t ((e₂ r₁ r₂) ▸ ht) ((e₃ t₁ t₂ σ) ▸ ht')
  · exact (h₃ t₁ t₂ σ).2 t ((e₃ t₁ t₂ σ) ▸ ht)

variable [DecidableEq ι]

/-- A uniform block has a seed with an input of a search in a cache with probability at most
`δ` for each transcript entry of the cache. -/
theorem searchSeed_hit_prob_le [∀ i, Fintype (spec.range i)] [∀ i, Nonempty (spec.range i)]
    {dg : spec.range τ → D} {winp : D → Kx → spec.domain τ}
    (hinjd : ∀ d d' k k', winp d k = winp d' k' → d = d') {δ : ℝ≥0∞}
    (hδ : ∀ d, (uniform (spec.range τ)).toOuterMeasure {b | dg b = d} ≤ δ) (K : spec.Log) :
    (uniform (spec.range τ)).toOuterMeasure
      {b | ∃ k, (⟨τ, winp (dg b) k⟩ : spec.Query) ∈ K.keys} ≤ K.count τ * δ := by
  classical
  let seedOf : spec.domain τ → Option D := fun t =>
    if h : ∃ d k, winp d k = t then some h.choose else none
  have hseed : ∀ d k, seedOf (winp d k) = some d := fun d k => by
    have h : ∃ d' k', winp d' k' = winp d k := ⟨d, k, rfl⟩
    simp only [seedOf, h, ↓reduceDIte]
    obtain ⟨k', hk'⟩ := h.choose_spec
    exact congrArg some (hinjd _ _ _ _ hk')
  refine (measure_mono fun b hb => ?_).trans (prior_hit_prob_le (uniform (spec.range τ))
    (fun b => some (dg b)) τ seedOf δ (fun x => ?_) K)
  · obtain ⟨k, hk⟩ := hb
    exact ⟨_, hk, hseed _ _⟩
  · cases x with
    | none => simp
    | some d => simpa using hδ d

/-- **The view of an honest attempt with an early opening is rarely out of order, in closed
form.** For a prover of the shape `OpenShape`, if `dg` of a uniform block equals a fixed seed
with probability at most `δ`, the view of the consumed blocks of three uniform tapes is out of
order for a cache with at most `q τ` transcript entries with probability at most
`N * (q τ * δ + N * δ)`, `N = N₁ + N₂ + N₃`: the cache holds an input of a search, or two
blocks have the same seed. -/
theorem openClean_of_shape [∀ i, Fintype (spec.range i)] [∀ i, Nonempty (spec.range i)]
    (P : FSProver₃ F Ω) (S : OpenRules Ω (spec.range τ)) {rootOf : spec.domain τ → R₁}
    {dg : spec.range τ → D} {winp : D → Kx → spec.domain τ} {kval : Kx → Prop}
    {seed₁ : Ω → List (spec.range τ) → Option (ℕ × Kx)}
    {seed₂ : Ω → List (spec.range τ) → List (spec.range τ) → Option (ℕ × Kx)}
    {seed₃ : Ω → List (spec.range τ) → List (spec.range τ) → List (spec.range τ) →
      Option (ℕ × Kx)}
    (hS : OpenShape P S rootOf dg winp kval seed₁ seed₂ seed₃) {q : ι → ℕ} {δ : ℝ≥0∞}
    (hδ : ∀ d, (uniform (spec.range τ)).toOuterMeasure {b | dg b = d} ≤ δ) :
    OpenClean P S rootOf q
      ((S.N₁ + S.N₂ + S.N₃ : ℕ) * (q τ * δ + (S.N₁ + S.N₂ + S.N₃ : ℕ) * δ)) := by
  classical
  intro ω K hK
  let hit : D → Prop := fun d => ∃ k, (⟨τ, winp d k⟩ : spec.Query) ∈ K.keys
  have hη : (uniform (spec.range τ)).toOuterMeasure {b | hit (dg b)} ≤ q τ * δ :=
    (searchSeed_hit_prob_le hS.winp_seed hδ K).trans (by gcongr; exact hK τ)
  have hgood : ∀ b : Tapes₃ (spec.range τ) S.N₁ S.N₂ S.N₃,
      SeedsFresh dg hit [] (List.ofFn b.1) →
      SeedsFresh dg hit ((List.ofFn b.1).map dg) (List.ofFn b.2.1) →
      SeedsFresh dg hit ((List.ofFn b.2.1).map dg ++ (List.ofFn b.1).map dg)
        (List.ofFn b.2.2) →
      ViewClean₃ F rootOf (openViewOf P S ω b) K := by
    intro b hf₁ hf₂ hf₃
    obtain ⟨hnd₁, hall₁⟩ := hf₁.spec
    obtain ⟨hnd₂, hall₂⟩ := hf₂.spec
    obtain ⟨hnd₃, hall₃⟩ := hf₃.spec
    have hsub : ∀ (stop : List (spec.range τ) → Bool) (l : List (spec.range τ)),
        (cutTape stop l).Sublist l := fun stop l => List.take_sublist _ _
    refine viewClean₃_of_shape hS ω K (running_cutTape _ _) (running_cutTape _ _)
      (running_cutTape _ _) (hnd₁.sublist ((hsub _ _).map dg))
      (hnd₂.sublist ((hsub _ _).map dg)) (hnd₃.sublist ((hsub _ _).map dg))
      (fun x hx x' hx' he => ?_) (fun x hx x' hx' he => ?_) (fun x hx x' hx' he => ?_)
      (fun x hx k hk => ?_) (fun x hx k hk => ?_) (fun x hx k hk => ?_)
    · exact (hall₂ x' ((hsub _ _).subset hx')).2
        (he ▸ List.mem_map_of_mem ((hsub _ _).subset hx))
    · exact (hall₃ x' ((hsub _ _).subset hx')).2
        (List.mem_append_right _ (he ▸ List.mem_map_of_mem ((hsub _ _).subset hx)))
    · exact (hall₃ x' ((hsub _ _).subset hx')).2
        (List.mem_append_left _ (he ▸ List.mem_map_of_mem ((hsub _ _).subset hx)))
    · exact (hall₁ x ((hsub _ _).subset hx)).1 ⟨k, hk⟩
    · exact (hall₂ x ((hsub _ _).subset hx)).1 ⟨k, hk⟩
    · exact (hall₃ x ((hsub _ _).subset hx)).1 ⟨k, hk⟩
  rw [openTapes, ← expect_indicator, expect_bind]
  simp only [expect_bind, expect_map]
  have hpt : ∀ (b₁ : Fin S.N₁ → spec.range τ) (b₂ : Fin S.N₂ → spec.range τ)
      (b₃ : Fin S.N₃ → spec.range τ),
      ({b | ¬ViewClean₃ F rootOf (openViewOf P S ω b) K} :
        Set (Tapes₃ (spec.range τ) S.N₁ S.N₂ S.N₃)).indicator (fun _ => (1 : ℝ≥0∞))
        (b₁, b₂, b₃) ≤
      ({b | ¬SeedsFresh dg hit [] (List.ofFn b)} : Set (Fin S.N₁ → spec.range τ)).indicator
          (fun _ => 1) b₁ +
        (({b | ¬SeedsFresh dg hit ((List.ofFn b₁).map dg) (List.ofFn b)} :
          Set (Fin S.N₂ → spec.range τ)).indicator (fun _ => 1) b₂ +
        ({b | ¬SeedsFresh dg hit ((List.ofFn b₂).map dg ++ (List.ofFn b₁).map dg)
          (List.ofFn b)} : Set (Fin S.N₃ → spec.range τ)).indicator (fun _ => 1) b₃) := by
    intro b₁ b₂ b₃
    by_cases hf₁ : SeedsFresh dg hit [] (List.ofFn b₁)
    swap
    · rw [Set.indicator_of_mem (show b₁ ∈ {b | ¬SeedsFresh dg hit [] (List.ofFn b)} from hf₁)]
      exact (indicator_one_le_one _ _).trans le_self_add
    refine le_trans ?_ le_add_self
    by_cases hf₂ : SeedsFresh dg hit ((List.ofFn b₁).map dg) (List.ofFn b₂)
    swap
    · rw [Set.indicator_of_mem (show b₂ ∈
        {b | ¬SeedsFresh dg hit ((List.ofFn b₁).map dg) (List.ofFn b)} from hf₂)]
      exact (indicator_one_le_one _ _).trans le_self_add
    refine le_trans ?_ le_add_self
    exact indicator_one_le_indicator_one fun hmem hf₃ => hmem (hgood (b₁, b₂, b₃) hf₁ hf₂ hf₃)
  refine (expect_mono fun b₁ _ => expect_mono fun b₂ _ => expect_mono fun b₃ _ =>
    hpt b₁ b₂ b₃).trans ?_
  simp only [expect_add, expect_const, expect_indicator]
  have hle : ∀ a : ℕ, a ≤ S.N₁ + S.N₂ + S.N₃ → ∀ n : ℝ≥0∞,
      n * (q τ * δ + (a : ℝ≥0∞) * δ) ≤
        n * (q τ * δ + ((S.N₁ + S.N₂ + S.N₃ : ℕ) : ℝ≥0∞) * δ) := fun a ha n => by
    gcongr
  have h₁ : (uniform (Fin S.N₁ → spec.range τ)).toOuterMeasure
      {b | ¬SeedsFresh dg hit [] (List.ofFn b)} ≤
      S.N₁ * (q τ * δ + ((S.N₁ + S.N₂ + S.N₃ : ℕ) : ℝ≥0∞) * δ) := by
    refine (seedsFresh_prob_le dg hit hδ hη S.N₁ []).trans ?_
    rw [List.length_nil, Nat.cast_zero, zero_add]
    exact hle S.N₁ (by omega) _
  have h₂ : ∀ b₁ : Fin S.N₁ → spec.range τ, (uniform (Fin S.N₂ → spec.range τ)).toOuterMeasure
      {b | ¬SeedsFresh dg hit ((List.ofFn b₁).map dg) (List.ofFn b)} ≤
      S.N₂ * (q τ * δ + ((S.N₁ + S.N₂ + S.N₃ : ℕ) : ℝ≥0∞) * δ) := fun b₁ => by
    refine (seedsFresh_prob_le dg hit hδ hη S.N₂ _).trans ?_
    rw [List.length_map, List.length_ofFn, ← Nat.cast_add]
    exact hle _ (by omega) _
  have h₃ : ∀ (b₁ : Fin S.N₁ → spec.range τ) (b₂ : Fin S.N₂ → spec.range τ),
      (uniform (Fin S.N₃ → spec.range τ)).toOuterMeasure
        {b | ¬SeedsFresh dg hit ((List.ofFn b₂).map dg ++ (List.ofFn b₁).map dg)
          (List.ofFn b)} ≤
      S.N₃ * (q τ * δ + ((S.N₁ + S.N₂ + S.N₃ : ℕ) : ℝ≥0∞) * δ) := fun b₁ b₂ => by
    refine (seedsFresh_prob_le dg hit hδ hη S.N₃ _).trans ?_
    rw [List.length_append, List.length_map, List.length_map, List.length_ofFn,
      List.length_ofFn, ← Nat.cast_add]
    exact hle _ (by omega) _
  refine (add_le_add h₁ (add_le_add
    ((expect_mono fun b₁ _ => h₂ b₁).trans_eq (expect_const _ _))
    ((expect_mono fun b₁ _ => (expect_mono fun b₂ _ => h₃ b₁ b₂).trans_eq
      (expect_const _ _)).trans_eq (expect_const _ _)))).trans_eq ?_
  simp only [Nat.cast_add]
  ring

end Shape

end PQZcash.Hinoki.ZK
