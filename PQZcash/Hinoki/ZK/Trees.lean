module

public import PQZcash.Hinoki.ZK.Blake2sMerkle
public import PQZcash.Hinoki.ZK.Game
public import PQZcash.Hinoki.ZK.Program

@[expose] public section

/-!
# Hiding of salted leaves

A prover commits to `m` columns (of type `Row`) by hashing each column with a fresh salt, and later
opens some positions by revealing their columns and salts. This file bounds how far the honest
commitment is from one that never reads the columns that stay closed, when the leaf hash is a random
oracle. The columns are arbitrary data: no protocol is fixed until the last section. The theorems
here are about a game that starts on a fixed cache. `LeavesRetry.lean` joins them to the comparison
of the two games.

## The two games

Both games run on the lazy random oracles of `PQZcash/Oracle/Random.lean`, extended by private
coins and programming in `Program.lean`. The observer has three phases on one shared cache.
`pre` chooses the columns, so the columns may depend on its queries. `mid` gets the leaf digests and
chooses the set `I` of opened positions. `post` gets the salts of the opened positions and
returns the result. The observer may carry any state from a phase to the next, so it knows the
columns it chose.

* **Game R** (`honestCont`) commits honestly: `honestCommit` draws the salts and asks the leaf
  oracle at every salted column.
* **Game S** (`delayedCont`) delays the leaves: `delayedCommit` draws every digest uniformly
  without a column, and `delayedOpen` draws the salts and programs the leaf oracle at the opened
  salted columns only. The argument `opened` of `delayedOpen` has type `(j : Fin m) → j ∈ I → Row`,
  so that it cannot read a column that stays closed. This is a fact of typing and needs no proof.

## The bound

`expect_honestCont_le` and `expect_delayedCont_le`: every event of the result has the same
probability in the two games up to the probability of a bad event of game S.
`delayedTail_bad_prob_le`: from the opening on, the salts make the run bad with probability at
most

  `(m * (c₂ + q₃ ℓ) + C(m, 2)) / |Salt|`,

where `c₂` bounds the entries of the leaf oracle in the cache at the opening, `q₃` bounds the
queries of the last phase and `ℓ` is the leaf oracle. A failed programming in game S is the
result `none`, an event like any other, so the bound covers it. The hypothesis on the encoding
is that the salted column determines the salt.

* `m * q / |Salt|` counts a **guess**: a query of the observer to the leaf oracle whose input is
  the salted column of some position, made while the salt of that position is hidden. Each query of
  each phase is counted against each of the `m` positions. The queries of `pre` count because the
  salts are drawn after them, so a leaf input may be in the cache already. A query of `post` at
  an opened position is not a guess, because `post` has that salt.
* `C(m, 2) / |Salt|` counts a **collision**: two positions with the same salted column. Position `j`
  is counted against the `j` positions before it.

The queries of the challenger itself are not counted, and neither are queries to other oracles.
The bound is about the salts, which are inputs of the oracle, so `hits_prob_le` of `Random.lean`,
which bounds answers, does not give it. See `§ The probability of the bad event`.

## Trees

`merkleLevels` hashes the leaf digests to a Merkle tree, in the random-oracle model of BLAKE2s
(`Blake2s.lean`). The tree needs no new argument. The inner nodes are hashed by
another oracle, and they and every authentication path are functions of the leaf digests.

## What is not here

* The bounds here are a game hop from honest leaves to delayed leaves. The corollary for two
  vectors of columns, that vectors equal at every opened position give close views, is not
  stated.
* `merkleLevels` builds the tree in the layout of `Merkle.Parent.hash`, but no theorem here
  relates the digests of an opening to `Merkle.Opening.verify`.
* The tree has `2 ^ height` leaves, each a salted column. A commitment that pads or caps the tree
  needs its own instance of the general theorem.
* The opened positions are chosen by `mid`.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open Finset MeasureTheory
open scoped ENNReal

universe uι ud

variable {ι : Type uι} {spec : OracleSpec.{uι, ud, 0} ι} {ℓ : ι} {Salt Row : Type} {m : ℕ}

/-! ## The two commitments -/

section Defs

variable (enc : Salt → Row → spec.domain ℓ)

/-- The inputs of the leaf oracle: position `j` hashes its salt with its column. -/
def leafInputs (rows : Fin m → Row) (s : Fin m → Salt) (j : Fin m) : spec.domain ℓ :=
  enc (s j) (rows j)

/-- The salts that an opening of the positions in `I` reveals. -/
def reveal (I : Finset (Fin m)) (s : Fin m → Salt) (j : Fin m) : Option Salt :=
  if j ∈ I then some (s j) else none

variable [Fintype Salt] [Nonempty Salt]

/-- The honest commitment. Draw a salt for each column and hash every salted column. Returns the
salts, which stay private, and the leaf digests. -/
def honestCommit (rows : Fin m → Row) :
    ProgComp spec ((Fin m → Salt) × (Fin m → spec.range ℓ)) :=
  .draw (Fin m → Salt) fun s =>
    ProgComp.lift (askAll ℓ m (leafInputs enc rows s)) >>= fun d => .pure (s, d)

variable [∀ i, Fintype (spec.range i)] [∀ i, Nonempty (spec.range i)]

/-- The delayed commitment. Draw every leaf digest uniformly. It reads no column. -/
def delayedCommit : ProgComp spec (Fin m → spec.range ℓ) :=
  .draw (Fin m → spec.range ℓ) .pure

/-- The cache entries that the delayed opening installs: for each opened position, the salted column
with the digest reserved for it. It reads the columns of opened positions only. -/
def openedEntries (I : Finset (Fin m)) (opened : (j : Fin m) → j ∈ I → Row) (s : Fin m → Salt)
    (d : Fin m → spec.range ℓ) : spec.Log :=
  (List.finRange m).filterMap fun j =>
    if h : j ∈ I then some ⟨⟨ℓ, enc (s j) (opened j h)⟩, d j⟩ else none

/-- The delayed opening. Draw salts, program the leaf oracle at each opened salted column to the
digest reserved for that position, and reveal the opened salts. Its input `opened` has the columns
of the opened positions only. -/
def delayedOpen (d : Fin m → spec.range ℓ) (I : Finset (Fin m))
    (opened : (j : Fin m) → j ∈ I → Row) : ProgComp spec (Fin m → Option Salt) :=
  .draw (Fin m → Salt) fun s =>
    ProgComp.programAll (openedEntries enc I opened s d) (.pure (reveal I s))

end Defs

section Proofs

variable [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)] [Fintype Salt] [Nonempty Salt]
  (enc : Salt → Row → spec.domain ℓ) {Aux Aux' β : Type}

omit [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)] [Fintype Salt] [Nonempty Salt] in
/-- The entries that the delayed opening installs are those of the opened positions. -/
theorem openedEntries_eq (I : Finset (Fin m)) (rows : Fin m → Row) (s : Fin m → Salt)
    (d : Fin m → spec.range ℓ) :
    openedEntries enc I (fun j _ => rows j) s d =
      entriesAt ℓ ((List.finRange m).filter fun j => decide (j ∈ I)) (leafInputs enc rows s) d := by
  rw [openedEntries, entriesAt]
  simp only [dite_eq_ite, leafInputs]
  induction List.finRange m with
  | nil => rfl
  | cons j L ih => by_cases hj : j ∈ I <;> simp [hj, ih]

/-- Game R after the first phase and the draw of the salts: hash the leaves, then run the rest
of the observer. -/
noncomputable def honestCont
    (mid : (Fin m → spec.range ℓ) → Aux → MultiOracleComp spec (Finset (Fin m) × Aux'))
    (post : (Fin m → Option Salt) → Aux' → MultiOracleComp spec β) (rows : Fin m → Row)
    (aux : Aux) (l₁ : spec.Log) (s : Fin m → Salt) : PMF (Option β) :=
  ((askAll ℓ m (leafInputs enc rows s)).runRandom l₁).bind fun z =>
    ((mid z.1 aux).runRandom z.2).bind fun w =>
      ((post (reveal w.1.1 s) w.1.2).runRandom w.2).map fun v => some v.1

/-! ## Entries at a list of positions -/

section Entries

omit [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)]

variable {i : ι} {n : ℕ} {J H O : List (Fin n)} {x : Fin n → spec.domain i}
  {d : Fin n → spec.range i}

/-- The inputs of `entriesAt` are the inputs at the listed positions. -/
theorem keys_entriesAt (i : ι) (J : List (Fin n)) (x : Fin n → spec.domain i)
    (d : Fin n → spec.range i) :
    (entriesAt i J x d).keys = J.map fun j => (⟨i, x j⟩ : spec.Query) := by
  simp [entriesAt, List.keys, Function.comp_def]

/-- An input is among the entries exactly when it is the input at a listed position. -/
theorem mem_keys_entriesAt {y : spec.Query} :
    y ∈ (entriesAt i J x d).keys ↔ ∃ j ∈ J, (⟨i, x j⟩ : spec.Query) = y := by
  rw [keys_entriesAt, List.mem_map]

/-- Distinct inputs at distinct positions give entries with distinct inputs. -/
theorem nodupKeys_entriesAt (hx : Function.Injective x) (hJ : J.Nodup) :
    (entriesAt i J x d).NodupKeys := by
  rw [List.NodupKeys, keys_entriesAt]
  exact hJ.map fun a b hab => hx (eq_of_heq (Sigma.mk.inj hab).2)

/-- The entries are unasked exactly when no input at a listed position is in the cache. -/
theorem unasked_entriesAt {r : spec.Log} :
    Unasked (entriesAt i J x d) r ↔ ∀ j ∈ J, (⟨i, x j⟩ : spec.Query) ∉ r.keys := by
  refine ⟨fun h j hj => h _ (mem_keys_entriesAt.mpr ⟨j, hj, rfl⟩), fun h y hy => ?_⟩
  obtain ⟨j, hj, rfl⟩ := mem_keys_entriesAt.mp hy
  exact h j hj

/-- Installing some of the hidden entries leaves the others unasked. -/
theorem unasked_entriesAt_split (hx : Function.Injective x) (hJ : J.Nodup)
    (hperm : J.Perm (H ++ O)) {r : spec.Log} (hclean : Unasked (entriesAt i J x d) r) :
    Unasked (entriesAt i H x d) (entriesAt i O x d ++ r) := by
  refine unasked_entriesAt.mpr fun j hj hmem => ?_
  rw [List.keys_append, List.mem_append] at hmem
  rcases hmem with hmem | hmem
  · obtain ⟨j', hj', heq⟩ := mem_keys_entriesAt.mp hmem
    obtain rfl : j' = j := hx (eq_of_heq (Sigma.mk.inj heq).2)
    exact List.disjoint_of_nodup_append (hperm.nodup_iff.mp hJ) hj hj'
  · exact unasked_entriesAt.mp hclean j (hperm.mem_iff.mpr (List.mem_append_left _ hj)) hmem

variable [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)]

/-- Installing some of the hidden entries leaves the others hidden. -/
theorem hiddenIn_entriesAt_split (hx : Function.Injective x) (hJ : J.Nodup)
    (hperm : J.Perm (H ++ O)) {l r : spec.Log} (hrel : HiddenIn (entriesAt i J x d) l r) :
    HiddenIn (entriesAt i H x d) l (entriesAt i O x d ++ r) := by
  intro y
  rw [hrel y, List.dlookup_append, ← Option.or_assoc,
    ← List.dlookup_append (entriesAt i H x d) (entriesAt i O x d)]
  congr 1
  have h := List.perm_dlookup y (nodupKeys_entriesAt (d := d) hx hJ)
    (hperm.map fun j => (⟨⟨i, x j⟩, d j⟩ : Σ x : spec.Query, spec.range x.1))
  rw [List.map_append] at h
  exact h

end Entries

/-- The opened positions, in the order in which their entries sit in the cache after the delayed
opening. -/
def openedList (I : Finset (Fin m)) : List (Fin m) :=
  ((List.finRange m).filter fun j => decide (j ∈ I)).reverse

/-- The positions that stay closed. -/
def hiddenList (I : Finset (Fin m)) : List (Fin m) :=
  (List.finRange m).filter fun j => !decide (j ∈ I)

/-- A position is in `openedList` exactly when it is opened. -/
@[simp] theorem mem_openedList {I : Finset (Fin m)} {j : Fin m} : j ∈ openedList I ↔ j ∈ I := by
  simp [openedList]

/-- A position is in `hiddenList` exactly when it is not opened. -/
@[simp] theorem mem_hiddenList {I : Finset (Fin m)} {j : Fin m} : j ∈ hiddenList I ↔ j ∉ I := by
  simp [hiddenList]

/-- Every position is closed or opened, and not both. -/
theorem finRange_perm_hidden_opened (I : Finset (Fin m)) :
    (List.finRange m).reverse.Perm (hiddenList I ++ openedList I) :=
  calc (List.finRange m).reverse
    _ |>.Perm (List.finRange m) := List.reverse_perm _
    _ |>.Perm (((List.finRange m).filter fun j => decide (j ∈ I)) ++ hiddenList I) :=
      (List.filter_append_perm _ _).symm
    _ |>.Perm (hiddenList I ++ (List.finRange m).filter fun j => decide (j ∈ I)) :=
      List.perm_append_comm
    _ |>.Perm (hiddenList I ++ openedList I) := (List.reverse_perm _).symm.append_left _

omit [∀ i, Fintype (spec.range i)] [∀ i, Nonempty (spec.range i)] [Fintype Salt]
  [Nonempty Salt] in
/-- **The delayed opening succeeds while no leaf input has been asked.** It adds the entries of
the opened positions to the cache. -/
theorem installAll_openedEntries {rows : Fin m → Row} {s : Fin m → Salt}
    {d : Fin m → spec.range ℓ} (hinj : Function.Injective (leafInputs enc rows s))
    {r₂ : spec.Log}
    (hclean : Unasked (entriesAt ℓ (List.finRange m).reverse (leafInputs enc rows s) d) r₂)
    (I : Finset (Fin m)) :
    ProgComp.installAll (openedEntries enc I (fun j _ => rows j) s d) r₂ =
      some (entriesAt ℓ (openedList I) (leafInputs enc rows s) d ++ r₂) := by
  rw [openedEntries_eq, ProgComp.installAll_of_fresh
    (nodupKeys_entriesAt hinj ((List.nodup_finRange m).filter _)) fun y hy => ?_]
  · rw [openedList, entriesAt, entriesAt, List.map_reverse]
  · obtain ⟨j, -, rfl⟩ := mem_keys_entriesAt.mp hy
    exact unasked_entriesAt.mp hclean j (by simp)

/-! ## Game S with its trace -/

/-- What a run of game S leaves for the analysis: the columns, the salts, the opened positions, the
cache when the opening starts, and the observer's result with the final cache. The result is
`none` if the opening failed to program an input. -/
structure DelayedTrace (spec : OracleSpec.{uι, ud, 0} ι) (Salt Row : Type) (m : ℕ) (β : Type) where
  /-- The columns that the first phase chose. -/
  rows : Fin m → Row
  /-- The salts, of which the opening reveals those at opened positions. -/
  salts : Fin m → Salt
  /-- The opened positions. -/
  opened : Finset (Fin m)
  /-- The cache when the opening starts. -/
  midLog : spec.Log
  /-- The observer's result and the final cache, or `none` if the opening failed. -/
  result : Option (β × spec.Log)

/-- The end of game S, from the opening on, for given salts: install the opened leaves in the
cache `l₂`, then run the last phase of the observer. -/
noncomputable def delayedTail (post : (Fin m → Option Salt) → Aux' → MultiOracleComp spec β)
    (rows : Fin m → Row) (d : Fin m → spec.range ℓ) (I : Finset (Fin m)) (aux' : Aux')
    (l₂ : spec.Log) (s : Fin m → Salt) : PMF (Option (β × spec.Log)) :=
  match ProgComp.installAll (openedEntries enc I (fun j _ => rows j) s d) l₂ with
  | none => PMF.pure none
  | some l₂' => ((post (reveal I s) aux').runRandom l₂').map some

/-- Game S after the first phase and the draw of the salts: draw the digests, run the middle
phase, open, and run the last phase. -/
noncomputable def delayedCont
    (mid : (Fin m → spec.range ℓ) → Aux → MultiOracleComp spec (Finset (Fin m) × Aux'))
    (post : (Fin m → Option Salt) → Aux' → MultiOracleComp spec β) (rows : Fin m → Row)
    (aux : Aux) (l₁ : spec.Log) (s : Fin m → Salt) : PMF (DelayedTrace spec Salt Row m β) :=
  (uniform (Fin m → spec.range ℓ)).bind fun d => ((mid d aux).runRandom l₁).bind fun w =>
    (delayedTail enc post rows d w.1.1 w.1.2 w.2 s).map fun res => ⟨rows, s, w.1.1, w.2, res⟩

/-! ## The bad event and the coupling -/

/-- The bad event of game S. Two leaf inputs coincide, or a leaf input was in the cache when
the opening started, or the input of a position that stayed closed is in the final cache.
`delayedTail_bad_prob_le` bounds its probability. -/
def DelayedTrace.Bad (enc : Salt → Row → spec.domain ℓ) (tr : DelayedTrace spec Salt Row m β) :
    Prop :=
  ¬Function.Injective (leafInputs enc tr.rows tr.salts) ∨
    (∃ j, (⟨ℓ, leafInputs enc tr.rows tr.salts j⟩ : spec.Query) ∈ tr.midLog.keys) ∨
    ∃ v ∈ tr.result, ∃ j ∉ tr.opened,
      (⟨ℓ, leafInputs enc tr.rows tr.salts j⟩ : spec.Query) ∈ v.2.keys

omit [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)] [Fintype Salt] [Nonempty Salt] in
/-- A run of game S is bad if, before the leaves are committed, two leaf inputs coincide or one
is in the cache. -/
theorem bad_of_start {rows : Fin m → Row} {s : Fin m → Salt} {l₁ : spec.Log}
    (hbad : ¬(Function.Injective (leafInputs enc rows s) ∧
      ∀ j, (⟨ℓ, leafInputs enc rows s j⟩ : spec.Query) ∉ l₁.keys))
    (I : Finset (Fin m)) (new : spec.Log) (res : Option (β × spec.Log)) :
    DelayedTrace.Bad enc (⟨rows, s, I, new ++ l₁, res⟩ : DelayedTrace spec Salt Row m β) := by
  by_cases hinj : Function.Injective (leafInputs enc rows s)
  · obtain ⟨j, hj⟩ := not_forall.mp (not_and.mp hbad hinj)
    exact Or.inr (Or.inl ⟨j, by simp [not_not.mp hj]⟩)
  · exact Or.inl hinj

variable {mid : (Fin m → spec.range ℓ) → Aux → MultiOracleComp spec (Finset (Fin m) × Aux')}
  {post : (Fin m → Option Salt) → Aux' → MultiOracleComp spec β}

omit [Fintype Salt] [Nonempty Salt] in
/-- **Game R is below game S, up to the bad event.** A score `φ ≤ 1` of the result of game R has
expectation at most that of a score `ψ` of the trace of game S, if `ψ` is at least `φ` of the
result in the trace and at least `1` on bad traces. The statement is for fixed columns, cache and
salts after the first phase. -/
theorem expect_honestCont_le {φ : Option β → ℝ≥0∞}
    {ψ : DelayedTrace spec Salt Row m β → ℝ≥0∞} (hφ : ∀ o, φ o ≤ 1)
    (hφψ : ∀ tr : DelayedTrace spec Salt Row m β, φ (tr.result.map Prod.fst) ≤ ψ tr)
    (hψ : ∀ tr : DelayedTrace spec Salt Row m β, tr.Bad enc → 1 ≤ ψ tr)
    (rows : Fin m → Row) (aux : Aux) (l₁ : spec.Log) (s : Fin m → Salt) :
    expect (honestCont enc mid post rows aux l₁ s) φ ≤
      expect (delayedCont enc mid post rows aux l₁ s) ψ := by
  by_cases hgood : Function.Injective (leafInputs enc rows s) ∧
      ∀ j, (⟨ℓ, leafInputs enc rows s j⟩ : spec.Query) ∉ l₁.keys
  · -- The leaf inputs are distinct and fresh: the honest hashes are a uniform tuple `d`.
    obtain ⟨hinj, hfresh⟩ := hgood
    have hnodup : (List.finRange m).reverse.Nodup := List.nodup_reverse.mpr (List.nodup_finRange m)
    rw [honestCont, delayedCont, runRandom_askAll ℓ m _ l₁ hinj fun j =>
      List.dlookup_eq_none.mpr (hfresh j), PMF.bind_map, expect_bind, expect_bind]
    refine expect_mono fun d _ => ?_
    rw [Function.comp_apply, expect_bind, expect_bind]
    -- The middle phase: all leaf entries are hidden from game S.
    refine expect_runRandom_le_of_hidden
      (h := entriesAt ℓ (List.finRange m).reverse (leafInputs enc rows s) d) (fun w => ?_)
      (fun a l₂ r₂ hrel hclean => ?_) (fun a r₂ hr => ?_) (mid d aux) (hiddenIn_append _ _)
      (unasked_entriesAt.mpr fun j _ => hfresh j)
    · rw [expect_map]
      exact expect_le_one fun v _ => hφ _
    · -- The opening succeeds, and the entries of the closed positions stay hidden.
      dsimp only
      rw [expect_map, expect_map, delayedTail, installAll_openedEntries enc hinj hclean]
      dsimp only
      rw [expect_map]
      refine expect_runRandom_le_of_hidden
        (h := entriesAt ℓ (hiddenList a.1) (leafInputs enc rows s) d) (fun v => hφ _)
        (fun b l r _ _ => hφψ ⟨rows, s, a.1, r₂, some (b, r)⟩) (fun b r hr => hψ _ ?_) _
        (hiddenIn_entriesAt_split hinj hnodup (finRange_perm_hidden_opened a.1) hrel)
        (unasked_entriesAt_split hinj hnodup (finRange_perm_hidden_opened a.1) hclean)
      obtain ⟨j, hj, hmem⟩ : ∃ j ∈ hiddenList a.1,
          (⟨ℓ, leafInputs enc rows s j⟩ : spec.Query) ∈ r.keys := by
        simpa [unasked_entriesAt] using hr
      exact Or.inr (Or.inr ⟨(b, r), rfl, j, mem_hiddenList.mp hj, hmem⟩)
    · rw [expect_map]
      refine one_le_expect fun res _ => hψ _ (Or.inr (Or.inl ?_))
      obtain ⟨j, -, hmem⟩ : ∃ j ∈ (List.finRange m).reverse,
          (⟨ℓ, leafInputs enc rows s j⟩ : spec.Query) ∈ r₂.keys := by
        simpa [unasked_entriesAt] using hr
      exact ⟨j, hmem⟩
  · -- A bad start: every trace of game S is bad.
    refine (expect_le_one fun o _ => hφ o).trans ?_
    rw [delayedCont, expect_bind]
    refine one_le_expect fun d _ => ?_
    rw [expect_bind]
    refine one_le_expect fun w hw => ?_
    rw [expect_map]
    obtain ⟨new, hnew⟩ := exists_append_of_mem_support' hw
    rw [hnew]
    exact one_le_expect fun res _ => hψ _ (bad_of_start enc hgood _ new res)

omit [Fintype Salt] [Nonempty Salt] in
/-- **Game S without the bad event is below game R.** A score `ψ` of the trace of game S that
vanishes on bad traces has expectation at most that of a score `φ` of the result of game R, if
`ψ` is at most `φ` of the result in the trace. -/
theorem expect_delayedCont_le {φ : Option β → ℝ≥0∞}
    {ψ : DelayedTrace spec Salt Row m β → ℝ≥0∞}
    (hψφ : ∀ tr : DelayedTrace spec Salt Row m β, ψ tr ≤ φ (tr.result.map Prod.fst))
    (hψ : ∀ tr : DelayedTrace spec Salt Row m β, tr.Bad enc → ψ tr = 0)
    (rows : Fin m → Row) (aux : Aux) (l₁ : spec.Log) (s : Fin m → Salt) :
    expect (delayedCont enc mid post rows aux l₁ s) ψ ≤
      expect (honestCont enc mid post rows aux l₁ s) φ := by
  by_cases hgood : Function.Injective (leafInputs enc rows s) ∧
      ∀ j, (⟨ℓ, leafInputs enc rows s j⟩ : spec.Query) ∉ l₁.keys
  · obtain ⟨hinj, hfresh⟩ := hgood
    have hnodup : (List.finRange m).reverse.Nodup := List.nodup_reverse.mpr (List.nodup_finRange m)
    rw [honestCont, delayedCont, runRandom_askAll ℓ m _ l₁ hinj fun j =>
      List.dlookup_eq_none.mpr (hfresh j), PMF.bind_map, expect_bind, expect_bind]
    refine expect_mono fun d _ => ?_
    rw [Function.comp_apply, expect_bind, expect_bind]
    refine expect_runRandom_ge_of_hidden
      (h := entriesAt ℓ (List.finRange m).reverse (leafInputs enc rows s) d)
      (fun a l₂ r₂ hrel hclean => ?_) (fun a r₂ hr => ?_) (mid d aux) (hiddenIn_append _ _)
      (unasked_entriesAt.mpr fun j _ => hfresh j)
    · dsimp only
      rw [expect_map, expect_map, delayedTail, installAll_openedEntries enc hinj hclean]
      dsimp only
      rw [expect_map]
      refine expect_runRandom_ge_of_hidden
        (h := entriesAt ℓ (hiddenList a.1) (leafInputs enc rows s) d)
        (fun b l r _ _ => hψφ ⟨rows, s, a.1, r₂, some (b, r)⟩) (fun b r hr => hψ _ ?_) _
        (hiddenIn_entriesAt_split hinj hnodup (finRange_perm_hidden_opened a.1) hrel)
        (unasked_entriesAt_split hinj hnodup (finRange_perm_hidden_opened a.1) hclean)
      obtain ⟨j, hj, hmem⟩ : ∃ j ∈ hiddenList a.1,
          (⟨ℓ, leafInputs enc rows s j⟩ : spec.Query) ∈ r.keys := by
        simpa [unasked_entriesAt] using hr
      exact Or.inr (Or.inr ⟨(b, r), rfl, j, mem_hiddenList.mp hj, hmem⟩)
    · rw [expect_map]
      refine expect_eq_zero fun res _ => hψ _ (Or.inr (Or.inl ?_))
      obtain ⟨j, -, hmem⟩ : ∃ j ∈ (List.finRange m).reverse,
          (⟨ℓ, leafInputs enc rows s j⟩ : spec.Query) ∈ r₂.keys := by
        simpa [unasked_entriesAt] using hr
      exact ⟨j, hmem⟩
  · refine le_of_eq_of_le ?_ zero_le
    rw [delayedCont, expect_bind]
    refine expect_eq_zero fun d _ => ?_
    rw [expect_bind]
    refine expect_eq_zero fun w hw => ?_
    rw [expect_map]
    obtain ⟨new, hnew⟩ := exists_append_of_mem_support' hw
    rw [hnew]
    exact expect_eq_zero fun res _ => hψ _ (bad_of_start enc hgood _ new res)

variable {pre : MultiOracleComp spec ((Fin m → Row) × Aux)}

/-! ## The probability of the bad event

The bad event is about the salts, which are inputs of the oracle and not answers. So the bound
does not come from `hits_prob_le`. It comes from averaging over one salt at a time: until a salt
is revealed, the run of game S does not depend on it, and the inputs that would make it bad are
few. -/

/-- An event that does not depend on the outcome has the same probability under any two laws. -/
theorem toOuterMeasure_const_prop {α α' : Type*} (p : PMF α) (p' : PMF α') (P : Prop) :
    p.toOuterMeasure {_a | P} = p'.toOuterMeasure {_a | P} := by
  by_cases hP : P
  · simp only [hP, Set.ofPred_true]
    rw [(p.toOuterMeasure_apply_eq_one_iff _).mpr (Set.subset_univ _),
      (p'.toOuterMeasure_apply_eq_one_iff _).mpr (Set.subset_univ _)]
  · simp only [hP, Set.ofPred_false, measure_empty]

/-- **Averaging over one hidden coordinate.** Draw a uniform tuple `s`, then an outcome `ω` from
`G s`. Let `K s ω` be a set of at most `c` values. Suppose that for each value `a`, the
probability that `a` is in `K s ω` does not depend on the coordinate `s j`. Then `s j` is in
`K s ω` with probability at most `c / |Salt|`. -/
theorem coord_prob_le {Ω : Type*} (j : Fin m) (G : (Fin m → Salt) → PMF Ω)
    (K : (Fin m → Salt) → Ω → Set Salt) (c : ℕ)
    (hinv : ∀ s s' : Fin m → Salt, (∀ i, i ≠ j → s i = s' i) → ∀ a,
      (G s).toOuterMeasure {ω | a ∈ K s ω} = (G s').toOuterMeasure {ω | a ∈ K s' ω})
    (hcard : ∀ s, ∀ ω ∈ (G s).support, (K s ω).ncard ≤ c) :
    ((uniform (Fin m → Salt)).bind fun s => (G s).map (Prod.mk s)).toOuterMeasure
        {y | y.1 j ∈ K y.1 y.2} ≤ c / Fintype.card Salt := by
  classical
  have h1 : ((uniform (Fin m → Salt)).bind fun s => (G s).map (Prod.mk s)).toOuterMeasure
      {y | y.1 j ∈ K y.1 y.2} =
        expect (uniform (Fin m → Salt)) fun s => (G s).toOuterMeasure {ω | s j ∈ K s ω} := by
    rw [← expect_indicator, expect_bind]
    refine congrArg _ (funext fun s => ?_)
    rw [expect_map, ← expect_indicator]
    rfl
  -- Split the tuple into coordinate `j` and the rest.
  let e := Equiv.funSplitAt j Salt
  have h2 : uniform (Fin m → Salt) =
      (uniform (Salt × ({i // i ≠ j} → Salt))).map e.symm := (map_uniform_equiv e.symm).symm
  rw [h1, h2, expect_map, uniform_prod_swap, expect_bind]
  refine (expect_mono fun r _ => ?_).trans_eq (expect_const _ _)
  rw [expect_map]
  obtain ⟨a₀⟩ := ‹Nonempty Salt›
  -- For each value `a` of the coordinate, replace the coordinate by a fixed one.
  have h3 (a : Salt) : (G (e.symm (a, r))).toOuterMeasure
      {ω | e.symm (a, r) j ∈ K (e.symm (a, r)) ω} =
        expect (G (e.symm (a₀, r))) fun ω =>
          (K (e.symm (a₀, r)) ω).indicator (fun _ => 1) a := by
    have hj : e.symm (a, r) j = a := by simp [e, Equiv.funSplitAt, Equiv.piSplitAt]
    rw [hj, hinv (e.symm (a, r)) (e.symm (a₀, r))
      (fun i hi => by simp [e, Equiv.funSplitAt, Equiv.piSplitAt, hi]) a, ← expect_indicator]
    rfl
  simp only [h3]
  rw [expect_comm]
  refine (expect_mono fun ω hω => ?_).trans_eq (expect_const (G (e.symm (a₀, r))) _)
  change expect (uniform Salt) ((K (e.symm (a₀, r)) ω).indicator fun _ => 1) ≤ _
  rw [expect_indicator, uniform_apply_set]
  gcongr
  exact_mod_cast hcard _ ω hω

omit [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)] in
/-- An injective family of inputs meets the cache in at most as many points as the oracle has
entries. -/
theorem ncard_keys_le {σ : Type*} [Finite σ] (L : spec.Log) (i : ι) (e : σ → spec.domain i)
    (he : Function.Injective e) :
    {a | (⟨i, e a⟩ : spec.Query) ∈ L.keys}.ncard ≤ L.count i := by
  induction L with
  | nil => simp [OracleSpec.Log.count]
  | cons hd L ih =>
    obtain ⟨⟨i', t⟩, r⟩ := hd
    have hcons : OracleSpec.Log.count (⟨⟨i', t⟩, r⟩ :: L) i =
        OracleSpec.Log.count L i + if i' = i then 1 else 0 := by
      simp [OracleSpec.Log.count, List.countP_cons]
    rw [hcons]
    by_cases h : ∃ a, (⟨i, e a⟩ : spec.Query) = ⟨i', t⟩
    · obtain ⟨a₀, ha₀⟩ := h
      obtain rfl : i = i' := (Sigma.mk.inj ha₀).1
      have hsub : {a | (⟨i, e a⟩ : spec.Query) ∈ List.keys (⟨⟨i, t⟩, r⟩ :: L)} ⊆
          insert a₀ {a | (⟨i, e a⟩ : spec.Query) ∈ L.keys} := by
        intro a ha
        have ha' : (⟨i, e a⟩ : spec.Query) ∈ (⟨i, t⟩ : spec.Query) :: L.keys := ha
        rcases List.mem_cons.mp ha' with h | h
        · exact Or.inl (he (eq_of_heq (Sigma.mk.inj (h.trans ha₀.symm)).2))
        · exact Or.inr h
      have := (Set.ncard_le_ncard hsub).trans (Set.ncard_insert_le _ _)
      simpa using this.trans (Nat.add_le_add_right ih 1)
    · refine (Set.ncard_le_ncard fun a ha => ?_).trans (ih.trans (Nat.le_add_right _ _))
      have ha' : (⟨i, e a⟩ : spec.Query) ∈ (⟨i', t⟩ : spec.Query) :: L.keys := ha
      rcases List.mem_cons.mp ha' with h' | h'
      · exact absurd ⟨a, h'⟩ h
      · exact h'

/-- The salts that make position `j` bad, for the other salts `s` and the end `res` of the run:
those whose salted column equals an earlier leaf input, or is in the cache when the opening starts,
or, if `j` stays closed, enters the cache after the opening without being an opened leaf. -/
def badSalts (enc : Salt → Row → spec.domain ℓ) (rows : Fin m → Row) (d : Fin m → spec.range ℓ)
    (I : Finset (Fin m)) (l₂ : spec.Log) (j : Fin m) (s : Fin m → Salt)
    (res : Option (β × spec.Log)) : Set Salt :=
  {a | (∃ i, i < j ∧ enc (s i) (rows i) = enc a (rows j)) ∨
    (⟨ℓ, enc a (rows j)⟩ : spec.Query) ∈ l₂.keys ∨
    (j ∉ I ∧ ∃ v ∈ res, (⟨ℓ, enc a (rows j)⟩ : spec.Query) ∈ v.2.keys ∧
      (⟨ℓ, enc a (rows j)⟩ : spec.Query) ∉
        (entriesAt ℓ (openedList I) (leafInputs enc rows s) d).keys ∧
      (⟨ℓ, enc a (rows j)⟩ : spec.Query) ∉ l₂.keys)}

omit [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)] [Fintype Salt] [Nonempty Salt] in
/-- In a bad run, the salt of some position is one of its bad salts. -/
theorem exists_badSalt_of_bad {rows : Fin m → Row} {d : Fin m → spec.range ℓ}
    {I : Finset (Fin m)} {l₂ : spec.Log} {s : Fin m → Salt} {res : Option (β × spec.Log)}
    (h : DelayedTrace.Bad enc (⟨rows, s, I, l₂, res⟩ : DelayedTrace spec Salt Row m β)) :
    ∃ j, s j ∈ badSalts enc rows d I l₂ j s res := by
  have hcoll : ¬Function.Injective (leafInputs enc rows s) →
      ∃ j, s j ∈ badSalts enc rows d I l₂ j s res := by
    intro hinj
    obtain ⟨i, j, hij, hne⟩ : ∃ i j, leafInputs enc rows s i = leafInputs enc rows s j ∧
        i ≠ j := by
      simpa [Function.Injective] using hinj
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨j, Or.inl ⟨i, hlt, hij⟩⟩
    · exact ⟨i, Or.inl ⟨j, hgt, hij.symm⟩⟩
  rcases h with h | ⟨j, hj⟩ | ⟨v, hv, j, hjI, hj⟩
  · exact hcoll h
  · exact ⟨j, Or.inr (Or.inl hj)⟩
  · by_cases h₂ : (⟨ℓ, leafInputs enc rows s j⟩ : spec.Query) ∈ l₂.keys
    · exact ⟨j, Or.inr (Or.inl h₂)⟩
    by_cases hP : (⟨ℓ, leafInputs enc rows s j⟩ : spec.Query) ∈
        (entriesAt ℓ (openedList I) (leafInputs enc rows s) d).keys
    · -- The input of a closed position equals that of an opened one: two inputs coincide.
      obtain ⟨i, hi, heq⟩ := mem_keys_entriesAt.mp hP
      refine hcoll fun hinj => hjI ?_
      have hij : i = j := hinj (eq_of_heq (Sigma.mk.inj heq).2)
      exact hij ▸ mem_openedList.mp hi
    · exact ⟨j, Or.inr (Or.inr ⟨hjI, v, hv, hj, hP, h₂⟩)⟩

variable {mid : (Fin m → spec.range ℓ) → Aux → MultiOracleComp spec (Finset (Fin m) × Aux')}
  {post : (Fin m → Option Salt) → Aux' → MultiOracleComp spec β}

omit [Fintype Salt] [Nonempty Salt] in
/-- The chance that a value is a bad salt of position `j` does not depend on the salt of `j`. If
`j` is opened, the bad salts are fixed before the opening. If `j` stays closed, the end of the
run does not read its salt. -/
theorem toOuterMeasure_badSalts_congr (rows : Fin m → Row) (d : Fin m → spec.range ℓ)
    (I : Finset (Fin m)) (aux' : Aux') (l₂ : spec.Log) (j : Fin m) {s s' : Fin m → Salt}
    (hs : ∀ i, i ≠ j → s i = s' i) (a : Salt) :
    (delayedTail enc post rows d I aux' l₂ s).toOuterMeasure
        {res | a ∈ badSalts enc rows d I l₂ j s res} =
      (delayedTail enc post rows d I aux' l₂ s').toOuterMeasure
        {res | a ∈ badSalts enc rows d I l₂ j s' res} := by
  have hlt : ∀ i, i < j → s i = s' i := fun i hi => hs i hi.ne
  have hfirst : (∃ i, i < j ∧ enc (s i) (rows i) = enc a (rows j)) ↔
      ∃ i, i < j ∧ enc (s' i) (rows i) = enc a (rows j) :=
    exists_congr fun i => and_congr_right fun hi => by rw [hlt i hi]
  by_cases hj : j ∈ I
  · have hset (t : Fin m → Salt) : {res : Option (β × spec.Log) |
        a ∈ badSalts enc rows d I l₂ j t res} =
          {_res | (∃ i, i < j ∧ enc (t i) (rows i) = enc a (rows j)) ∨
            (⟨ℓ, enc a (rows j)⟩ : spec.Query) ∈ l₂.keys} := by
      ext res
      simp [badSalts, hj]
    rw [hset, hset, hfirst]
    exact toOuterMeasure_const_prop _ _ _
  · have hI : ∀ i ∈ I, s i = s' i := fun i hi => hs i fun h => hj (h ▸ hi)
    have hentries (J : List (Fin m)) (hJ : ∀ i ∈ J, i ∈ I) :
        entriesAt ℓ J (leafInputs enc rows s) d = entriesAt ℓ J (leafInputs enc rows s') d :=
      List.map_congr_left fun i hi => by rw [leafInputs, leafInputs, hI i (hJ i hi)]
    have hreveal : reveal I s = reveal I s' := by
      funext i
      by_cases hi : i ∈ I <;> simp [reveal, hi, hI]
    have hG : delayedTail enc post rows d I aux' l₂ s =
        delayedTail enc post rows d I aux' l₂ s' := by
      rw [delayedTail, delayedTail, openedEntries_eq, openedEntries_eq,
        hentries _ fun i hi => by simpa using hi, hreveal]
    have hK (res : Option (β × spec.Log)) :
        a ∈ badSalts enc rows d I l₂ j s res ↔ a ∈ badSalts enc rows d I l₂ j s' res := by
      simp only [badSalts, Set.mem_ofPred_eq, hfirst,
        hentries (openedList I) fun i hi => mem_openedList.mp hi]
    rw [hG]
    simp only [hK]

omit [Nonempty Salt] in
/-- Each position has few bad salts: at most `j` from earlier leaf inputs, one for each entry of
the leaf oracle in the cache when the opening starts, and one for each query of the last phase to
the leaf oracle. -/
theorem ncard_badSalts_le (henc : ∀ row, Function.Injective fun a => enc a row) {q₃ : ι → ℕ}
    (hpost : ∀ salts aux', (post salts aux').QueryBound q₃) (rows : Fin m → Row)
    (d : Fin m → spec.range ℓ) (I : Finset (Fin m)) (aux' : Aux') {l₂ : spec.Log} {c₂ : ℕ}
    (hl₂ : l₂.count ℓ ≤ c₂) (j : Fin m) (s : Fin m → Salt) {res : Option (β × spec.Log)}
    (hres : res ∈ (delayedTail enc post rows d I aux' l₂ s).support) :
    (badSalts enc rows d I l₂ j s res).ncard ≤ j + c₂ + q₃ ℓ := by
  classical
  -- The entries that the last phase adds.
  obtain ⟨newLog, hcount, hnew⟩ : ∃ newLog : spec.Log, newLog.count ℓ ≤ q₃ ℓ ∧
      ∀ a, (∃ v ∈ res, (⟨ℓ, enc a (rows j)⟩ : spec.Query) ∈ v.2.keys ∧
        (⟨ℓ, enc a (rows j)⟩ : spec.Query) ∉
          (entriesAt ℓ (openedList I) (leafInputs enc rows s) d).keys ∧
        (⟨ℓ, enc a (rows j)⟩ : spec.Query) ∉ l₂.keys) →
        (⟨ℓ, enc a (rows j)⟩ : spec.Query) ∈ newLog.keys := by
    rw [delayedTail] at hres
    split at hres
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hres
      exact ⟨[], Nat.zero_le _, fun a ⟨v, hv, _⟩ => by cases hv⟩
    · rename_i l₂' hinstall
      obtain ⟨-, -, rfl⟩ := ProgComp.fresh_of_installAll hinstall
      obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hres
      obtain ⟨newLog, hv₂, hcount⟩ := exists_append_of_mem_support (hpost _ _) hv
      refine ⟨newLog, hcount ℓ, ?_⟩
      rintro a ⟨v', hv', hmem, hopened, hl₂'⟩
      obtain rfl : v = v' := Option.some.inj hv'
      rw [hv₂, openedEntries_eq, List.keys_append, List.keys_append, List.mem_append,
        List.mem_append] at hmem
      rcases hmem with hmem | hmem | hmem
      · exact hmem
      · refine absurd ?_ hopened
        rwa [openedList, entriesAt, List.map_reverse]
      · exact absurd hmem hl₂'
  have he := henc (rows j)
  -- Three sets cover the bad salts.
  have hsub : badSalts enc rows d I l₂ j s res ⊆
      {a | ∃ i, i < j ∧ enc (s i) (rows i) = enc a (rows j)} ∪
        ({a | (⟨ℓ, enc a (rows j)⟩ : spec.Query) ∈ l₂.keys} ∪
          {a | (⟨ℓ, enc a (rows j)⟩ : spec.Query) ∈ newLog.keys}) := by
    rintro a (h | h | ⟨-, h⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (hnew a h))
  have h₁ : {a | ∃ i, i < j ∧ enc (s i) (rows i) = enc a (rows j)}.ncard ≤ j := by
    calc _ ≤ ((fun i : Fin m => enc (s i) (rows i)) '' Set.Iio j).ncard :=
          Set.ncard_le_ncard_of_injOn (fun a => enc a (rows j))
            (fun a ha => by obtain ⟨i, hi, h⟩ := ha; exact ⟨i, hi, h⟩) he.injOn
            (Set.toFinite _)
      _ ≤ (Set.Iio j).ncard := Set.ncard_image_le (Set.toFinite _)
      _ = j := by rw [← Finset.coe_Iio, Set.ncard_coe_finset, Fin.card_Iio]
  have h₂ := ncard_keys_le l₂ ℓ (fun a => enc a (rows j)) he
  have h₃ := ncard_keys_le newLog ℓ (fun a => enc a (rows j)) he
  calc _ ≤ _ := Set.ncard_le_ncard hsub
    _ ≤ _ := (Set.ncard_union_le _ _).trans (Nat.add_le_add_left (Set.ncard_union_le _ _) _)
    _ ≤ j + c₂ + q₃ ℓ := by omega

/-- **The bad event from the opening on.** For fixed columns, digests, opened positions and cache
`l₂` with at most `c₂` entries of the leaf oracle, the salts make the run bad with probability at
most `(m * (c₂ + q₃ ℓ) + C(m, 2)) / |Salt|`. -/
theorem delayedTail_bad_prob_le (henc : ∀ row, Function.Injective fun a => enc a row)
    {q₃ : ι → ℕ} (hpost : ∀ salts aux', (post salts aux').QueryBound q₃) (rows : Fin m → Row)
    (d : Fin m → spec.range ℓ) (I : Finset (Fin m)) (aux' : Aux') {l₂ : spec.Log} {c₂ : ℕ}
    (hl₂ : l₂.count ℓ ≤ c₂) :
    ((uniform (Fin m → Salt)).bind fun s =>
      (delayedTail enc post rows d I aux' l₂ s).map fun res =>
        (⟨rows, s, I, l₂, res⟩ : DelayedTrace spec Salt Row m β)).toOuterMeasure
        {tr | tr.Bad enc} ≤
      ((m * (c₂ + q₃ ℓ) + m.choose 2 : ℕ) : ℝ≥0∞) / Fintype.card Salt := by
  have hmap : ((uniform (Fin m → Salt)).bind fun s =>
      (delayedTail enc post rows d I aux' l₂ s).map fun res =>
        (⟨rows, s, I, l₂, res⟩ : DelayedTrace spec Salt Row m β)) =
      ((uniform (Fin m → Salt)).bind fun s =>
        (delayedTail enc post rows d I aux' l₂ s).map (Prod.mk s)).map
          fun y => ⟨rows, y.1, I, l₂, y.2⟩ := by
    rw [PMF.map_bind]
    simp only [PMF.map_comp]
    rfl
  have hsum : ∑ j : Fin m, ((j : ℕ) + c₂ + q₃ ℓ) = m * (c₂ + q₃ ℓ) + m.choose 2 := by
    simp only [add_assoc, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    rw [Fin.sum_univ_eq_sum_range (fun i => i) m, Finset.sum_range_id, Nat.choose_two_right,
      add_comm, mul_add]
  rw [hmap, PMF.toOuterMeasure_map_apply]
  calc _ ≤ ((uniform (Fin m → Salt)).bind fun s =>
        (delayedTail enc post rows d I aux' l₂ s).map (Prod.mk s)).toOuterMeasure
          (⋃ j ∈ (Finset.univ : Finset (Fin m)),
            {y | y.1 j ∈ badSalts enc rows d I l₂ j y.1 y.2}) := by
        refine PMF.toOuterMeasure_mono _ ?_
        rintro y ⟨hy, -⟩
        obtain ⟨j, hj⟩ := exists_badSalt_of_bad enc (d := d) hy
        exact Set.mem_biUnion (Finset.mem_univ j) hj
    _ ≤ ∑ j : Fin m, ((uniform (Fin m → Salt)).bind fun s =>
        (delayedTail enc post rows d I aux' l₂ s).map (Prod.mk s)).toOuterMeasure
          {y | y.1 j ∈ badSalts enc rows d I l₂ j y.1 y.2} := measure_biUnion_finset_le _ _
    _ ≤ ∑ j : Fin m, (((j : ℕ) + c₂ + q₃ ℓ : ℕ) : ℝ≥0∞) / Fintype.card Salt :=
        Finset.sum_le_sum fun j _ => coord_prob_le j _ _ _
          (fun s s' hs a => toOuterMeasure_badSalts_congr enc rows d I aux' l₂ j hs a)
          (fun s res hres => ncard_badSalts_le enc henc hpost rows d I aux' hl₂ j s hres)
    _ = _ := by
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul, ← Nat.cast_sum, hsum]

end Proofs

/-! ## Hinoki's salted leaves and trees

The general theorem, for the leaf oracle of `Blake2s.lean` with salted leaves and 32-byte salts.
A leaf input is the salt followed by the encoded column, as in `Merkle.OpenedRow.bytes`. The inner
nodes are hashed by `merkleLevels` on the shared cache, in both games alike, and the observer
gets the root in place of the leaf digests. The section also has the leaf input without a salt,
`plainLeafBytes`, that the tree of level 0 hashes, and shows that it is never a salted input. -/

section Blake2s

open PQZcash.Fields CompPoly

/-- What `hash_leaf(row, Some(salt))` hashes (`pcs/commitment.rs:957-971` at zakura-core
`18b3a519`; `hash_salted_leaf` at earlier revisions): the salt, then each field element of the
column in 16 bytes, under the personalization of a salted leaf. -/
def saltedLeafBytes (salt : Digest) (row : List F128) : blake2s.domain .merkleLeaf :=
  (.salted, salt.toList ++ ByteCodec.encodeList row)

/-- The salted column determines the salt, because a salt has a fixed length. -/
theorem saltedLeafBytes_injective (row : List F128) :
    Function.Injective fun salt => saltedLeafBytes salt row :=
  fun _ _ h => Vector.toList_inj.mp (List.append_inj (Prod.mk.inj h).2 (by simp)).1

/-- What `hash_leaf(row, None)` hashes for a leaf without a salt (`LEAF_PERSONAL`,
`pcs/commitment.rs:957-971` at zakura-core `18b3a519`): each field element of the column in 16
bytes, under the personalization of a plain leaf. The tree of level 0 has these leaves; a column of
16 elements is 256 bytes. -/
def plainLeafBytes (row : List F128) : blake2s.domain .merkleLeaf :=
  (.plain, ByteCodec.encodeList row)

/-- A plain leaf input determines the column: columns of different lengths have encodings of
different lengths, and one length decodes back. Two equal columns have one input, which is why the
hiding of a tree without salts needs the columns to differ. -/
theorem plainLeafBytes_injective : Function.Injective plainLeafBytes := by
  intro row row' h
  have h' := (Prod.mk.inj h).2
  have hlen : row.length = row'.length := by
    have := congrArg List.length h'
    rw [ByteCodec.length_encodeList, ByteCodec.length_encodeList] at this
    exact Nat.eq_of_mul_eq_mul_right (by simp) this
  have hdecode := ByteCodec.decodeList_encodeList row
  rw [h', hlen, ByteCodec.decodeList_encodeList] at hdecode
  exact (Option.some.inj hdecode).symm

/-- A plain leaf input is never a salted one: the kinds, which are the personalizations,
differ. So the leaves of the two trees never share an input. -/
theorem plainLeafBytes_ne_saltedLeafBytes (row row' : List F128) (salt : Digest) :
    plainLeafBytes row ≠ saltedLeafBytes salt row' := fun h => by
  cases (Prod.mk.inj h).1

/-- The number of salts. -/
theorem card_digest : (Fintype.card Digest : ℝ≥0∞) = 2 ^ 256 := by
  rw [Bytes.card_vector_uint8]
  norm_num

/-- The levels of the Merkle tree over `2 ^ height` leaf digests, leaves first and the root last.
Each node is the hash of its two children, as in `Merkle.Parent.hash`. -/
def merkleLevels : (height : ℕ) → (Fin (2 ^ height) → Digest) → Blake2sComp (List (List Digest))
  | 0, d => .pure [List.ofFn d]
  | height + 1, d =>
    askAll (spec := blake2s) .merkleNode (2 ^ height) (fun j =>
      (d ⟨2 * j, by have := j.isLt; omega⟩).toList ++
        (d ⟨2 * j + 1, by have := j.isLt; omega⟩).toList) >>= fun up =>
      merkleLevels height up >>= fun rest => .pure (List.ofFn d :: rest)

/-- Building the tree asks the node oracle `2 ^ height - 1` times, and no other oracle. -/
theorem merkleLevels_queryBound (height : ℕ) (d : Fin (2 ^ height) → Digest) :
    (merkleLevels height d).QueryBound
      (Function.update (fun _ => 0) Blake2sOracle.merkleNode (2 ^ height - 1)) := by
  induction height with
  | zero => exact .pure _ _
  | succ height ih =>
    refine ((askAll_queryBound (spec := blake2s) .merkleNode (2 ^ height) _).bind fun up =>
      (ih up).bind fun rest => .pure _ fun _ => 0).mono fun j => ?_
    rcases eq_or_ne j Blake2sOracle.merkleNode with rfl | hj
    · simp only [Function.update_self]
      have := Nat.one_le_two_pow (n := height)
      omega
    · simp [Function.update_of_ne hj]

end Blake2s

end PQZcash.Hinoki.ZK
