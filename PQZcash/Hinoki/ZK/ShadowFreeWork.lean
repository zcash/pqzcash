module

public import PQZcash.Hinoki.ZK.ShadowFreeRust
public import PQZcash.Hinoki.ZK.RecoveryRomFullWork
public import PQZcash.Hinoki.ZK.RecoveryRomFirstWork

@[expose] public section

/-!
# The hashed prover with searches does not read the shadow blocks

`Recovery.workProver₃` (`RecoveryRomWork.lean`) is the hashed prover of the Recovery proof
with proofs of work. Its state is that of the prover without searches: the tape of the model,
the pads, and the shadow blocks, which no hash call answers. `ShadowFreeRust.lean` proves that
the prover without searches has the same runs whatever the shadow blocks are. This file
carries that to the prover with searches, by a lemma that does not name a decoder.

## The shadow blocks and the blocks of the searches

The state of `workProver₃` has no block of a search and no lead block. In the real game
every block of a stage is an answer of the transcript oracle: the block of a `coin` round,
the lead blocks of a step (the digest and the root of a squeeze), the seed of a search, and
each rejected or accepted answer of a search. The numbers `K₁`, `K₂`, `K₃` of `weaveRules`
bound the rounds of a stage that are not `coin` rounds: a stage has at most `S.N + K` rounds.
They are lengths of tapes only in the interactive statement and in the simulator, which draws
these blocks (`Tapes₃ Block K₁ K₂ K₃`).

The shadow blocks are indexed by the `coin` rounds. The prover with searches reads its state
at the blocks `coinsOf` of the `coin` rounds: a wide shadow completes a round of squeezes, and
a shadow tape completes the squeezes of a loop of the positions that stopped
(`completeTape t (coinsOf st b)`). A block that is not of a `coin` round is never completed
and never replaced by a shadow block.

## Results

* `unstopped_coinsOf`, `end_coinsOf`: the blocks of the `coin` rounds of a stage with searches
  that runs have no stopped proper prefix, and those of a stage that ended in order
  (`stageOk`) end the stage without searches.
* `weaveRules_reach₁`, `weaveRules_reach₂`, `weaveRules_end₃`: a run of `weaveRules` over `S`
  is, on the blocks of the `coin` rounds, a run of `S`.
* `sameRuns_weaveProver₃`: if the parts of a prover agree in two states (`SameParts`), then
  `weaveProver₃` over these parts with the rules `weaveRules` has the same runs in them, for
  every test that fails unless the third stage ended in order.
* `Recovery.workProver₃_sameRuns_rust`: `workProver₃` of the decoder of the Rust has the same
  runs whatever its shadow blocks are, for such a test. `workGood` is one
  (`workGood_stageOk₃`).

## Any due rounds and any codes

Each result is proved for a prover that sends at any rounds `due` with the laws `DueLaws`
(`unstopped_coinsOfAt`, `end_coinsOfAt`, `weaveRulesAt_reach₁`, `weaveRulesAt_reach₂`,
`weaveRulesAt_end₃`, `sameRuns_weaveProverAt₃`), and the statement of the Recovery prover for
`RustDecoder.codedDecoder` at any codes (`Recovery.workProverAt₃_sameRuns_coded_chk`). The
statements above are the cases of the gates (`gateAt`) and of `rustDecoder`.

## The condition on the test

`SameRuns` asks that two views at the end of a run pass the test together, and are equal if
they pass. A third stage with searches can end where the stage without searches has not: at a
cap of a search, or out of blocks that are not of `coin` rounds. There the loop of the
positions of level 1 has not stopped, and `SameParts` says nothing of the positions of the
last opening. So the
statement is for a test that fails there. It is not proved, and not claimed, for every test.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp PQZcash.Fields

/-! ## The blocks of the `coin` rounds of a stage that runs -/

section Stop

variable {B : Type} {steps : List (WStep B)} {n K : ℕ} {stop₀ : List B → Bool}

/-- The blocks of a stage with searches that has not stopped before, for a prover that sends
at the rounds `due`. No proper prefix of the blocks of its `coin` rounds is a stop of `stop₀`,
there are at most `n` of them, and at most `K` blocks are not blocks of `coin` rounds. With a
message pending the stop rule `stop₀` does not hold of the blocks of the `coin` rounds and
fewer than `n` were read: both were so at the due round that sent the message. -/
theorem unstopped_coinsOfAt {due : List B → Bool} (hD : DueLaws steps due) {bs : List B}
    (h : Unstopped (stopWithAt due steps n K stop₀) bs) :
    Unstopped stop₀ (coinsOf steps bs) ∧ (coinsOf steps bs).length ≤ n ∧
      bs.length ≤ K + (coinsOf steps bs).length ∧
      (pendOf due steps bs = true →
        stop₀ (coinsOf steps bs) = false ∧ (coinsOf steps bs).length < n) := by
  induction bs using List.reverseRecOn with
  | nil =>
    exact ⟨unstopped_nil _, Nat.zero_le _, Nat.zero_le _, fun h => by
      rw [pendOf_nil] at h
      cases h⟩
  | append_singleton bs b ih =>
    have hbs : Unstopped (stopWithAt due steps n K stop₀) bs := fun i hi => by
      have := h i (by rw [List.length_append]; omega)
      rwa [List.take_append_of_le_length hi.le] at this
    have hs : stopWithAt due steps n K stop₀ bs = false := by
      have := h bs.length (by rw [List.length_append, List.length_singleton]; omega)
      rwa [List.take_left' rfl] at this
    obtain ⟨u, hn, hK, hin⟩ := ih hbs
    rw [coinsOf_snoc, pendOf_snoc]
    simp only [stopWithAt, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le] at hs
    obtain ⟨⟨hs₁, hs₂⟩, hs₃⟩ := hs
    -- At a due round the stop rule of the `coin` rounds does not hold and a block is left.
    have hdue : due bs = true →
        stop₀ (coinsOf steps bs) = false ∧ (coinsOf steps bs).length < n := fun hg => by
      simpa [hg] using hs₂
    by_cases hc : coinDue (wrun steps bs) = true
    · simp only [hc, ↓reduceIte, decide_eq_false_iff_not, not_le] at hs₁ ⊢
      simp only [List.length_append, List.length_singleton]
      have hst : stop₀ (coinsOf steps bs) = false := by
        rcases hD.before_coin bs hc with hg | hi
        · exact (hdue hg).1
        · exact (hin hi).1
      exact ⟨u.snoc hst b, by omega, by omega, fun hi => absurd hi Bool.false_ne_true⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_false_iff,
        decide_eq_false_iff_not, not_le, List.append_nil, Bool.or_eq_true] at hs₁ ⊢
      simp only [List.length_append, List.length_singleton]
      refine ⟨u, hn, by omega, fun hi => ?_⟩
      rcases hi with hi' | hg
      · exact hin hi'
      · exact hdue hg

/-- **The `coin` rounds of a stage with searches that ended in order have ended**, for a
prover that sends at the rounds `due`. If the blocks of the stage end at its first stop, or
after all its rounds, and `stageOkAt` holds of them, the blocks of its `coin` rounds end at
the first stop of `stop₀`, or are `n`. -/
theorem end_coinsOfAt {due : List B → Bool} (hD : DueLaws steps due) {bs : List B}
    (h : Unstopped (stopWithAt due steps n K stop₀) bs)
    (he : stopWithAt due steps n K stop₀ bs = true ∨ bs.length = n + K)
    (hok : stageOkAt due steps n K bs = true) :
    Unstopped stop₀ (coinsOf steps bs) ∧
      (stop₀ (coinsOf steps bs) = true ∨ (coinsOf steps bs).length = n) := by
  obtain ⟨u, hn, hK, -⟩ := unstopped_coinsOfAt hD h
  refine ⟨u, ?_⟩
  have hs : stopWithAt due steps n K stop₀ bs = true := by
    rcases he with he | he
    · exact he
    · simp [stopWithAt, he]
  simp only [stageOkAt, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
  rcases hok.2 with hc | hc
  · obtain ⟨hg, hc⟩ := hc
    have hst := hD.running bs hg
    simp only [stopWithAt, hg, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq] at hs
    rcases hs with (hs | hs) | hs
    · by_cases hcd : coinDue (wrun steps bs) = true
      · simp only [hcd, ↓reduceIte, decide_eq_true_eq] at hs
        exact Or.inr (by omega)
      · simp only [hcd, Bool.false_eq_true, ↓reduceIte, hst, Bool.false_or,
          decide_eq_true_eq] at hs
        rcases hc with hc | hc
        · exact absurd hc hcd
        · omega
    · exact hs.imp id fun h' => by omega
    · exact Or.inr (by omega)
  · exact Or.inr hc.2

/-- The blocks of a stage with searches that has not stopped before. No proper prefix of the
blocks of its `coin` rounds is a stop of `stop₀`, there are at most `n` of them, and at most
`K` blocks are not blocks of `coin` rounds. Inside a `coin` step the stop rule `stop₀` does
not hold of the blocks of the `coin` rounds and fewer than `n` were read: both were so at the
gate of the step. -/
theorem unstopped_coinsOf {bs : List B} (h : Unstopped (stopWith steps n K stop₀) bs) :
    Unstopped stop₀ (coinsOf steps bs) ∧ (coinsOf steps bs).length ≤ n ∧
      bs.length ≤ K + (coinsOf steps bs).length ∧
      (inCoin (wrun steps bs) = true →
        stop₀ (coinsOf steps bs) = false ∧ (coinsOf steps bs).length < n) := by
  have key := unstopped_coinsOfAt (due := gateAt steps) (gateAt_laws steps) h
  rwa [pendOf_gateAt] at key

/-- **The `coin` rounds of a stage with searches that ended in order have ended.** If the
blocks of the stage end at its first stop, or after all its rounds, and `stageOk` holds of
them, the blocks of its `coin` rounds end at the first stop of `stop₀`, or are `n`. -/
theorem end_coinsOf {bs : List B} (h : Unstopped (stopWith steps n K stop₀) bs)
    (he : stopWith steps n K stop₀ bs = true ∨ bs.length = n + K)
    (hok : stageOk steps n K bs = true) :
    Unstopped stop₀ (coinsOf steps bs) ∧
      (stop₀ (coinsOf steps bs) = true ∨ (coinsOf steps bs).length = n) :=
  end_coinsOfAt (due := gateAt steps) (gateAt_laws steps) h he
    (by rwa [stageOkAt_gateAt])

end Stop

/-! ## The runs of the rules with searches -/

section Rules

variable {Ω : Type} {st₁ st₂ st₃ : List (WStep Block)} {S : OpenRules Ω Block} {K₁ K₂ K₃ : ℕ}
  {ω : Ω} {b₁ b₂ b₃ : List Block}

/-- A run with searches that goes on after its first stage, for a prover that sends at any
due rounds: the blocks of the `coin` rounds are a run of the rules without searches that goes
on. -/
theorem weaveRulesAt_reach₁ {due₁ due₂ due₃ : List Block → Bool} (hD₁ : DueLaws st₁ due₁)
    (h : (weaveRulesAt due₁ due₂ due₃ st₁ st₂ st₃ S K₁ K₂ K₃).Reach₁ ω b₁) :
    S.Reach₁ ω (coinsOf st₁ b₁) := by
  obtain ⟨⟨hu, he⟩, hgo⟩ := h
  change (stageOkAt due₁ st₁ S.N₁ K₁ b₁ && S.go₁ ω (coinsOf st₁ b₁)) = true at hgo
  rw [Bool.and_eq_true] at hgo
  exact ⟨end_coinsOfAt hD₁ hu he hgo.1, hgo.2⟩

/-- A run with searches that reaches the first opening, for a prover that sends at any due
rounds: the blocks of the `coin` rounds are a run of the rules without searches that reaches
it, and the second stage ended in order. -/
theorem weaveRulesAt_reach₂ {due₁ due₂ due₃ : List Block → Bool} (hD₁ : DueLaws st₁ due₁)
    (hD₂ : DueLaws st₂ due₂)
    (h : (weaveRulesAt due₁ due₂ due₃ st₁ st₂ st₃ S K₁ K₂ K₃).Reach₂ ω b₁ b₂) :
    S.Reach₂ ω (coinsOf st₁ b₁) (coinsOf st₂ b₂) ∧ stageOkAt due₂ st₂ S.N₂ K₂ b₂ = true := by
  obtain ⟨h₁, ⟨hu, he⟩, hgo⟩ := h
  change (stageOkAt due₂ st₂ S.N₂ K₂ b₂ && S.go₂ ω (coinsOf st₁ b₁) (coinsOf st₂ b₂)) = true
    at hgo
  rw [Bool.and_eq_true] at hgo
  exact ⟨⟨weaveRulesAt_reach₁ hD₁ h₁, end_coinsOfAt hD₂ hu he hgo.1, hgo.2⟩, hgo.1⟩

/-- After a second stage that ended in order, the stop rule of the third stage with searches
is `stopWithAt` over the stop rule without searches, for any due rounds. -/
theorem weaveRulesAt_stop₃ {due₁ due₂ due₃ : List Block → Bool}
    (hok : stageOkAt due₂ st₂ S.N₂ K₂ b₂ = true) :
    (weaveRulesAt due₁ due₂ due₃ st₁ st₂ st₃ S K₁ K₂ K₃).stop₃ ω b₁ b₂ =
      stopWithAt due₃ st₃ S.N₃ K₃ (S.stop₃ ω (coinsOf st₁ b₁) (coinsOf st₂ b₂)) := by
  funext bs
  change ((wrun st₂ b₂).dead || (wrun st₂ b₂).search.isSome ||
    stopWithAt due₃ st₃ S.N₃ K₃ (S.stop₃ ω (coinsOf st₁ b₁) (coinsOf st₂ b₂)) bs) = _
  rw [dead_of_stageOkAt hok, search_of_stageOkAt hok]
  rfl

/-- The third stage of a run with searches that ended in order, for a prover that sends at
any due rounds: the blocks of its `coin` rounds end the third chain of the rules without
searches. -/
theorem weaveRulesAt_end₃ {due₁ due₂ due₃ : List Block → Bool} (hD₁ : DueLaws st₁ due₁)
    (hD₂ : DueLaws st₂ due₂) (hD₃ : DueLaws st₃ due₃)
    (hr : (weaveRulesAt due₁ due₂ due₃ st₁ st₂ st₃ S K₁ K₂ K₃).Reach₂ ω b₁ b₂)
    (he : (weaveRulesAt due₁ due₂ due₃ st₁ st₂ st₃ S K₁ K₂ K₃).End₃ ω b₁ b₂ b₃)
    (hok : stageOkAt due₃ st₃ S.N₃ K₃ b₃ = true) :
    S.End₃ ω (coinsOf st₁ b₁) (coinsOf st₂ b₂) (coinsOf st₃ b₃) := by
  unfold OpenRules.End₃ at he
  rw [weaveRulesAt_stop₃ (weaveRulesAt_reach₂ hD₁ hD₂ hr).2] at he
  exact end_coinsOfAt hD₃ he.1 he.2 hok

/-- A run with searches that goes on after its first stage: the blocks of the `coin` rounds
are a run of the rules without searches that goes on. -/
theorem weaveRules_reach₁ (h : (weaveRules st₁ st₂ st₃ S K₁ K₂ K₃).Reach₁ ω b₁) :
    S.Reach₁ ω (coinsOf st₁ b₁) := by
  rw [← weaveRulesAt_gateAt] at h
  exact weaveRulesAt_reach₁ (gateAt_laws st₁) h

/-- A run with searches that reaches the first opening: the blocks of the `coin` rounds are a
run of the rules without searches that reaches it, and the second stage ended in order. -/
theorem weaveRules_reach₂ (h : (weaveRules st₁ st₂ st₃ S K₁ K₂ K₃).Reach₂ ω b₁ b₂) :
    S.Reach₂ ω (coinsOf st₁ b₁) (coinsOf st₂ b₂) ∧ stageOk st₂ S.N₂ K₂ b₂ = true := by
  rw [← weaveRulesAt_gateAt] at h
  have key := weaveRulesAt_reach₂ (gateAt_laws st₁) (gateAt_laws st₂) h
  rwa [stageOkAt_gateAt] at key

/-- After a second stage that ended in order, the stop rule of the third stage with searches
is `stopWith` over the stop rule without searches. -/
theorem weaveRules_stop₃ (hok : stageOk st₂ S.N₂ K₂ b₂ = true) :
    (weaveRules st₁ st₂ st₃ S K₁ K₂ K₃).stop₃ ω b₁ b₂ =
      stopWith st₃ S.N₃ K₃ (S.stop₃ ω (coinsOf st₁ b₁) (coinsOf st₂ b₂)) := by
  rw [← stageOkAt_gateAt] at hok
  rw [← weaveRulesAt_gateAt, weaveRulesAt_stop₃ hok, stopWithAt_gateAt]

/-- The third stage of a run with searches that ended in order: the blocks of its `coin`
rounds end the third chain of the rules without searches. -/
theorem weaveRules_end₃ (hr : (weaveRules st₁ st₂ st₃ S K₁ K₂ K₃).Reach₂ ω b₁ b₂)
    (he : (weaveRules st₁ st₂ st₃ S K₁ K₂ K₃).End₃ ω b₁ b₂ b₃)
    (hok : stageOk st₃ S.N₃ K₃ b₃ = true) :
    S.End₃ ω (coinsOf st₁ b₁) (coinsOf st₂ b₂) (coinsOf st₃ b₃) := by
  rw [← weaveRulesAt_gateAt] at hr he
  rw [← stageOkAt_gateAt] at hok
  exact weaveRulesAt_end₃ (gateAt_laws st₁) (gateAt_laws st₂) (gateAt_laws st₃) hr he hok

end Rules

/-! ## The prover with searches -/

section Weave

variable {Ω : Type} {h₁ h₂ : ℕ} {S : OpenRules Ω Block} {rows₁ : Ω → Fin (2 ^ h₁) → List F128}
  {rows₂ : Ω → List Block → Fin (2 ^ h₂) → List F128} {msg₁ : Ω → List Block → List UInt8}
  {msg₂ : Ω → List Block → List Block → List UInt8}
  {msg₃ : Ω → List Block → List Block → List Block → List UInt8}
  {opened₁ : Ω → List Block → List Block → Finset (Fin (2 ^ h₁ + 2 ^ h₂))}
  {opened : Ω → List Block → List Block → List Block → Finset (Fin (2 ^ h₁ + 2 ^ h₂))}
  {ω ω' : Ω}

/-- **A prover `rulesProver₃` whose parts agree in two states has the same runs in them, for a test
that fails where the positions of the last opening may differ.** There is a gate `ok` on the blocks
of the third chain: the positions of the last opening need agree only where `ok` holds, and the test
`good` fails where it does not. -/
theorem sameRuns_rulesProver₃_of_gate (R : Rules₃)
    (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
    (ok : List Block → Bool)
    (h : SameParts S rows₁ rows₂ msg₁ msg₂ msg₃ opened₁
      (fun ω b₁ b₂ b₃ => if ok b₃ then opened ω b₁ b₂ b₃ else ∅) ω ω')
    (good : Blake2sView₃ h₁ h₂ → Bool) (hgood : ∀ v, good v = true → ok v.coins₃ = true) :
    SameRuns (rulesProver₃ R h₁ h₂ paths₁ paths₂ rows₁ rows₂ msg₁ msg₂ msg₃ opened₁ opened) S
      (rulesProver₃ R h₁ h₂ paths₁ paths₂ rows₁ rows₂ msg₁ msg₂ msg₃ opened₁ opened) S good
      ω ω' where
  N₁ := rfl
  N₂ := rfl
  N₃ := rfl
  rows₁ := h.rows₁
  next₁ r₁ bs _ _ := by
    change R.q₁ r₁ (msgsFrom (msg₁ ω) [] bs ++ [msg₁ ω bs]) bs =
      R.q₁ r₁ (msgsFrom (msg₁ ω') [] bs ++ [msg₁ ω' bs]) bs
    rw [h.msg₁]
  stop₁ bs _ := congrFun h.stop₁ bs
  rows₂ b₁ _ := congrFun h.rows₂ b₁
  go₁ b₁ _ := congrFun h.go₁ b₁
  next₂ b₁ _ r₁ r₂ bs _ _ := by
    change R.q₂ r₁ r₂ (msgsFrom (msg₁ ω) [] b₁) b₁
        (msgsFrom (msg₂ ω b₁) [] bs ++ [msg₂ ω b₁ bs]) bs =
      R.q₂ r₁ r₂ (msgsFrom (msg₁ ω') [] b₁) b₁
        (msgsFrom (msg₂ ω' b₁) [] bs ++ [msg₂ ω' b₁ bs]) bs
    rw [h.msg₁, h.msg₂]
  stop₂ b₁ _ bs _ := congrFun (congrFun h.stop₂ b₁) bs
  go₂ b₁ b₂ _ _ := congrFun (congrFun h.go₂ b₁) b₂
  opened₁ b₁ b₂ hr := h.opened₁ b₁ b₂ hr
  next₃ b₁ b₂ hr t₁ t₂ σ bs _ _ := by
    change R.q₃ (treeRoot t₁) (treeRoot t₂)
        (firstOpening paths₁ t₁ (opened₁ ω b₁ b₂)
          (fun j _ => Fin.append (rows₁ ω) (rows₂ ω b₁) j) σ)
        (msgsFrom (msg₁ ω) [] b₁) b₁ (msgsFrom (msg₂ ω b₁) [] b₂) b₂
        (msgsFrom (msg₃ ω b₁ b₂) [] bs ++ [msg₃ ω b₁ b₂ bs]) bs =
      R.q₃ (treeRoot t₁) (treeRoot t₂)
        (firstOpening paths₁ t₁ (opened₁ ω' b₁ b₂)
          (fun j _ => Fin.append (rows₁ ω') (rows₂ ω' b₁) j) σ)
        (msgsFrom (msg₁ ω') [] b₁) b₁ (msgsFrom (msg₂ ω' b₁) [] b₂) b₂
        (msgsFrom (msg₃ ω' b₁ b₂) [] bs ++ [msg₃ ω' b₁ b₂ bs]) bs
    rw [h.msg₁, h.msg₂, h.rows₁, h.rows₂, h.msg₃ b₁ b₂ hr, h.opened₁ b₁ b₂ hr]
  stop₃ b₁ b₂ hr bs _ := congrFun (h.stop₃ b₁ b₂ hr) bs
  view b₁ b₂ b₃ hr he := by
    by_cases hok : ok b₃ = true
    · have ho := h.opened b₁ b₂ b₃ hr he
      simp only [hok, ↓reduceIte] at ho
      have hv : (rulesProver₃ R h₁ h₂ paths₁ paths₂ rows₁ rows₂ msg₁ msg₂ msg₃ opened₁
          opened).view ω b₁ b₂ b₃ =
          (rulesProver₃ R h₁ h₂ paths₁ paths₂ rows₁ rows₂ msg₁ msg₂ msg₃ opened₁
            opened).view ω' b₁ b₂ b₃ := by
        change ({ msgs₁ := msgsFrom (msg₁ ω) [] b₁,
                  coins₁ := b₁,
                  msgs₂ := msgsFrom (msg₂ ω b₁) [] b₂,
                  coins₂ := b₂,
                  opened := opened ω b₁ b₂ b₃,
                  rows := fun j _ => Fin.append (rows₁ ω) (rows₂ ω b₁) j,
                  opened₁ := opened₁ ω b₁ b₂,
                  rows₁ := fun j _ => Fin.append (rows₁ ω) (rows₂ ω b₁) j,
                  msgs₃ := msgsFrom (msg₃ ω b₁ b₂) [] b₃,
                  coins₃ := b₃ } : Blake2sView₃ h₁ h₂) =
          { msgs₁ := msgsFrom (msg₁ ω') [] b₁,
            coins₁ := b₁,
            msgs₂ := msgsFrom (msg₂ ω' b₁) [] b₂,
            coins₂ := b₂,
            opened := opened ω' b₁ b₂ b₃,
            rows := fun j _ => Fin.append (rows₁ ω') (rows₂ ω' b₁) j,
            opened₁ := opened₁ ω' b₁ b₂,
            rows₁ := fun j _ => Fin.append (rows₁ ω') (rows₂ ω' b₁) j,
            msgs₃ := msgsFrom (msg₃ ω' b₁ b₂) [] b₃,
            coins₃ := b₃ }
        rw [h.msg₁, h.msg₂, h.rows₁, h.rows₂, h.msg₃ b₁ b₂ hr, h.opened₁ b₁ b₂ hr, ho]
      exact ⟨congrArg good hv, fun _ => hv⟩
    · have hf : ∀ ω₀, good ((rulesProver₃ R h₁ h₂ paths₁ paths₂ rows₁ rows₂ msg₁ msg₂ msg₃
          opened₁ opened).view ω₀ b₁ b₂ b₃) = false := fun ω₀ => by
        by_contra hg
        exact hok (hgood _ (by simpa using hg))
      rw [hf ω, hf ω']
      exact ⟨rfl, fun hc => absurd hc Bool.false_ne_true⟩

variable (st₁ st₂ st₃ : List (WStep Block))

/-- **The prover with searches that sends at any due rounds has the same runs in two states
in which the parts of the prover without searches agree.** If the seven parts of a prover and
its stop rules `S` agree
in the states `ω` and `ω'` (`SameParts`), then `weaveProverAt₃` over these parts, which sends
at any rounds with the laws `DueLaws`, with the rules `weaveRulesAt` over `S`, has the same
runs in them (`SameRuns`), for every test `good` that fails unless the third stage ended in
order (`stageOkAt`). The numbers `K₁`, `K₂`, `K₃` of
blocks that are not of `coin` rounds and the schedules are any.

The test is restricted because a third stage that ends at a cap of a search, or out of such
blocks, ends before the `coin` rounds of the prover without searches end, and
`SameParts` says nothing of the positions of the last opening there. -/
theorem sameRuns_weaveProverAt₃ (due₁ due₂ due₃ : List Block → Bool) (hD₁ : DueLaws st₁ due₁)
    (hD₂ : DueLaws st₂ due₂) (hD₃ : DueLaws st₃ due₃) (R : Rules₃)
    (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
    (K₁ K₂ K₃ : ℕ) (h : SameParts S rows₁ rows₂ msg₁ msg₂ msg₃ opened₁ opened ω ω')
    (good : Blake2sView₃ h₁ h₂ → Bool)
    (hgood : ∀ v, good v = true → stageOkAt due₃ st₃ S.N₃ K₃ v.coins₃ = true) :
    SameRuns
      (weaveProverAt₃ due₁ due₂ due₃ st₁ st₂ st₃ R paths₁ paths₂ rows₁ rows₂ msg₁ msg₂ msg₃
        opened₁ opened)
      (weaveRulesAt due₁ due₂ due₃ st₁ st₂ st₃ S K₁ K₂ K₃)
      (weaveProverAt₃ due₁ due₂ due₃ st₁ st₂ st₃ R paths₁ paths₂ rows₁ rows₂ msg₁ msg₂ msg₃
        opened₁ opened)
      (weaveRulesAt due₁ due₂ due₃ st₁ st₂ st₃ S K₁ K₂ K₃) good ω ω' := by
  refine sameRuns_rulesProver₃_of_gate R paths₁ paths₂ (stageOkAt due₃ st₃ S.N₃ K₃) ?_ good hgood
  refine
    { rows₁ := h.rows₁
      rows₂ := funext fun b₁ => congrFun h.rows₂ _
      msg₁ := congrArg (workMsgAt due₁ st₁) h.msg₁
      msg₂ := funext fun b₁ => congrArg (workMsgAt due₂ st₂) (congrFun h.msg₂ _)
      stop₁ := ?_
      go₁ := ?_
      stop₂ := ?_
      go₂ := ?_
      opened₁ := fun b₁ b₂ hr => h.opened₁ _ _ (weaveRulesAt_reach₂ hD₁ hD₂ hr).1
      msg₃ := fun b₁ b₂ hr =>
        congrArg (workMsgAt due₃ st₃) (h.msg₃ _ _ (weaveRulesAt_reach₂ hD₁ hD₂ hr).1)
      stop₃ := fun b₁ b₂ hr => ?_
      opened := fun b₁ b₂ b₃ hr he => ?_ }
  · funext bs
    change stopWithAt due₁ st₁ S.N₁ K₁ (S.stop₁ ω) bs = stopWithAt due₁ st₁ S.N₁ K₁ (S.stop₁ ω') bs
    rw [h.stop₁]
  · funext b₁
    change (stageOkAt due₁ st₁ S.N₁ K₁ b₁ && S.go₁ ω (coinsOf st₁ b₁)) =
      (stageOkAt due₁ st₁ S.N₁ K₁ b₁ && S.go₁ ω' (coinsOf st₁ b₁))
    rw [h.go₁]
  · funext b₁ bs
    change stopWithAt due₂ st₂ S.N₂ K₂ (S.stop₂ ω (coinsOf st₁ b₁)) bs =
      stopWithAt due₂ st₂ S.N₂ K₂ (S.stop₂ ω' (coinsOf st₁ b₁)) bs
    rw [h.stop₂]
  · funext b₁ b₂
    change (stageOkAt due₂ st₂ S.N₂ K₂ b₂ && S.go₂ ω (coinsOf st₁ b₁) (coinsOf st₂ b₂)) =
      (stageOkAt due₂ st₂ S.N₂ K₂ b₂ && S.go₂ ω' (coinsOf st₁ b₁) (coinsOf st₂ b₂))
    rw [h.go₂]
  · funext bs
    change ((wrun st₂ b₂).dead || (wrun st₂ b₂).search.isSome ||
        stopWithAt due₃ st₃ S.N₃ K₃ (S.stop₃ ω (coinsOf st₁ b₁) (coinsOf st₂ b₂)) bs) =
      ((wrun st₂ b₂).dead || (wrun st₂ b₂).search.isSome ||
        stopWithAt due₃ st₃ S.N₃ K₃ (S.stop₃ ω' (coinsOf st₁ b₁) (coinsOf st₂ b₂)) bs)
    rw [h.stop₃ _ _ (weaveRulesAt_reach₂ hD₁ hD₂ hr).1]
  · split_ifs with hok
    · exact h.opened _ _ _ (weaveRulesAt_reach₂ hD₁ hD₂ hr).1
        (weaveRulesAt_end₃ hD₁ hD₂ hD₃ hr he hok)
    · rfl

/-- **The prover with searches has the same runs in two states in which the parts of the
prover without searches agree.** If the seven parts of a prover and its stop rules `S` agree
in the states `ω` and `ω'` (`SameParts`), then `weaveProver₃` over these parts, with the rules
`weaveRules` over `S`, has the same runs in them (`SameRuns`), for every test `good` that
fails unless the third stage ended in order (`stageOk`). The numbers `K₁`, `K₂`, `K₃` of
blocks that are not of `coin` rounds and the schedules are any.

The test is restricted because a third stage that ends at a cap of a search, or out of such
blocks, ends before the `coin` rounds of the prover without searches end, and
`SameParts` says nothing of the positions of the last opening there. -/
theorem sameRuns_weaveProver₃ (R : Rules₃)
    (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
    (K₁ K₂ K₃ : ℕ) (h : SameParts S rows₁ rows₂ msg₁ msg₂ msg₃ opened₁ opened ω ω')
    (good : Blake2sView₃ h₁ h₂ → Bool)
    (hgood : ∀ v, good v = true → stageOk st₃ S.N₃ K₃ v.coins₃ = true) :
    SameRuns
      (weaveProver₃ st₁ st₂ st₃ R paths₁ paths₂ rows₁ rows₂ msg₁ msg₂ msg₃ opened₁ opened)
      (weaveRules st₁ st₂ st₃ S K₁ K₂ K₃)
      (weaveProver₃ st₁ st₂ st₃ R paths₁ paths₂ rows₁ rows₂ msg₁ msg₂ msg₃ opened₁ opened)
      (weaveRules st₁ st₂ st₃ S K₁ K₂ K₃) good ω ω' := by
  have key := sameRuns_weaveProverAt₃ st₁ st₂ st₃ (gateAt st₁) (gateAt st₂) (gateAt st₃)
    (gateAt_laws st₁) (gateAt_laws st₂) (gateAt_laws st₃) R paths₁ paths₂ K₁ K₂ K₃ h good
    (fun v hv => by rw [stageOkAt_gateAt]; exact hgood v hv)
  rwa [weaveProverAt₃_gateAt, weaveRulesAt_gateAt] at key

/-- A view that passes `workGoodAt` has a third stage that ended in order. -/
theorem workGoodAt_stageOk₃ {due₁ due₂ due₃ : List Block → Bool} {n₁ n₂ n₃ K₁ K₂ K₃ : ℕ}
    {g : Blake2sView₃ h₁ h₂ → Bool} {v : Blake2sView₃ h₁ h₂}
    (h : workGoodAt due₁ due₂ due₃ st₁ st₂ st₃ n₁ n₂ n₃ K₁ K₂ K₃ g v = true) :
    stageOkAt due₃ st₃ n₃ K₃ v.coins₃ = true := by
  simp only [workGoodAt, Bool.and_eq_true] at h
  exact h.1.2

/-- A view that passes `workGood` has a third stage that ended in order. -/
theorem workGood_stageOk₃ {n₁ n₂ n₃ K₁ K₂ K₃ : ℕ} {g : Blake2sView₃ h₁ h₂ → Bool}
    {v : Blake2sView₃ h₁ h₂} (h : workGood st₁ st₂ st₃ n₁ n₂ n₃ K₁ K₂ K₃ g v = true) :
    stageOk st₃ n₃ K₃ v.coins₃ = true := by
  simp only [workGood, Bool.and_eq_true] at h
  exact h.1.2

end Weave

namespace Recovery

open Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder

section CodedRuns

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd : Type} {p : Profile} {G : Geometry} {S : Placement G}
  {header : Stmt → HC → Hd} (R : HeaderReading Stmt HC Hd header G) (fq2 : Block → Fq2)
  (β : ℕ → F128) (k : ℕ) [NeZero k] (h₁ h₂ K₀ K₁ : ℕ) (hq₀ : G.queries₀ ≤ 2 ^ h₁)
  (hq₁ : G.queries₁ ≤ 2 ^ h₂) (Why : Type)
  {P : Compiled p Fp Fq2 Stmt Hd (Fin G.pins → F128)}
  (D : LayoutS.DataLayout S (DataIdx p P.witnessWords)) (piv : Fin G.pins → S.PadIdx)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
  (ser serO : RoundMsg (Fin G.pins → F128) (Chunk (sorts Fp Fq2)) F128 → List UInt8)
  (Src : Source p Fp Fq2 Stmt Hd (Fin G.pins → F128)) (cnt : CoinCode → ℕ)
  (dec : (c : CoinCode) → (Fin (cnt c) → Block) → (sorts Fp Fq2).Coin c)

local notation "ℰ" => codedDecoder (Fp := Fp) R β k h₁ h₂ K₀ K₁ hq₀ hq₁ cnt dec p

local notation "𝒦" => rustCode (Hd := Hd) (G := G) β k h₁ h₂ K₀ K₁ hq₀ hq₁

set_option quotPrecheck false in
local notation "𝒲" => stage₁ G K₀ K₁ (R.nh + (ℰ).np) ++ stage₂ G K₀ ++ stage₃ G K₀ K₁

section AnyWidths

variable {ws₁ : List ℕ}

set_option quotPrecheck false in
/-- The widths of the three stages, for any widths `ws₁` of the first. -/
local notation "𝒱" => ws₁ ++ stage₂ G K₀ ++ stage₃ G K₀ K₁

variable [chk : PublicCheck S] in
/-- **The hashed prover of `codedDecoder` with searches has the same runs whatever its shadow
blocks are, for any codes, any due rounds and the check of any `PublicCheck`.** For
`codedDecoder cnt dec`, `rustCode`, the widths `stage₁`, `stage₂`, `stage₃`, the stop rules
`stop₂`, `stop₃`, any rules `Rl` of a layout, any schedules, any rounds `due₁`, `due₂`, `due₃`
with the laws `DueLaws` and any numbers `J₁`, `J₂`, `J₃` of blocks for the searches: the
prover `workProverChkAt₃` in the state `((ω, a), t₂, t₃)` and in the state
`((ω, a'), s₂, s₃)` has the same runs (`SameRuns`) with the rules `weaveRulesAt` over
`sqRulesChk₃`. `workProver₃_sameRuns_rust_chk` is the case of `rustDecoder` and the gates.

`hgood`: the test fails unless the third stage ended in order, as `workGoodAt` does. `hk`: no
group squeezes more than `k` blocks. `hq`: an opening of level 1 has a position.

Here the first stage has any widths `ws₁`, with one round for each round of the header and of
the step list and for each group (`hl₁`), each round squeezing at least what the decoder reads
of it (`hW₁`). `workProverAt₃_sameRuns_coded_chk` is the case `stage₁`. -/
theorem workProverAt₃_sameRuns_coded_chk_of (Rl : Rules₃) (st₁ st₂ st₃ : List (WStep Block))
    (due₁ due₂ due₃ : List Block → Bool) (hD₁ : DueLaws st₁ due₁) (hD₂ : DueLaws st₂ due₂)
    (hD₃ : DueLaws st₃ due₃)
    (J₁ J₂ J₃ : ℕ) (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin G.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop) (hq : 0 < G.queries₁)
    (hk : ∀ g, groupWidth G K₀ K₁ g ≤ k)
    (hl₁ : ws₁.length = R.nh + (ℰ).np + (G.lanes₀ + 1))
    (hW₁ : WideGe G K₀ K₁ (R.nh + (ℰ).np) 0 ws₁) (x : Stmt) (w : Wit)
    (good : Blake2sView₃ h₁ h₂ → Bool)
    (hgood : ∀ v, good v = true →
      stageOkAt due₃ st₃ (stage₃ G K₀ K₁).sum J₃ v.coins₃ = true)
    (ω : ProverTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128))
    (a a' : Fin (𝒱).length → Fin k → Block) (t₂ s₂ : Fin (stage₂ G K₀).sum → Block)
    (t₃ s₃ : Fin (stage₃ G K₀ K₁).sum → Block) :
    SameRuns
      (workProverChkAt₃ (P := P) ℰ Why D piv Src Cm M₀ Sat Rl paths₁ paths₂ ser serO 𝒦
        (ws₁) (stage₂ G K₀) (stage₃ G K₀ K₁) st₁ st₂ st₃ due₁ due₂
        due₃ x w)
      (weaveRulesAt due₁ due₂ due₃ st₁ st₂ st₃
        (sqRulesChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (ws₁)
          (stage₂ G K₀) (stage₃ G K₀ K₁) x w (stop₂ G h₁) (stop₃ G K₀ K₁ h₂)) J₁ J₂ J₃)
      (workProverChkAt₃ (P := P) ℰ Why D piv Src Cm M₀ Sat Rl paths₁ paths₂ ser serO 𝒦
        (ws₁) (stage₂ G K₀) (stage₃ G K₀ K₁) st₁ st₂ st₃ due₁ due₂
        due₃ x w)
      (weaveRulesAt due₁ due₂ due₃ st₁ st₂ st₃
        (sqRulesChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (ws₁)
          (stage₂ G K₀) (stage₃ G K₀ K₁) x w (stop₂ G h₁) (stop₃ G K₀ K₁ h₂)) J₁ J₂ J₃)
      good ((ω, a), t₂, t₃) ((ω, a'), s₂, s₃) :=
  sameRuns_weaveProverAt₃ st₁ st₂ st₃ due₁ due₂ due₃ hD₁ hD₂ hD₃ Rl paths₁ paths₂ J₁ J₂ J₃
    (sq_loopParts_coded_chk_of R β k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv ser serO Src cnt dec Cm M₀ Sat
      hq hk hl₁ hW₁ x w ω a a' t₂ s₂ t₃ s₃) good hgood

end AnyWidths

variable [chk : PublicCheck S] in
/-- **The hashed prover of `codedDecoder` with searches has the same runs whatever its shadow
blocks are, for any codes, any due rounds and the check of any `PublicCheck`.** For
`codedDecoder cnt dec`, `rustCode`, the widths `stage₁`, `stage₂`, `stage₃`, the stop rules
`stop₂`, `stop₃`, any rules `Rl` of a layout, any schedules, any rounds `due₁`, `due₂`, `due₃`
with the laws `DueLaws` and any numbers `J₁`, `J₂`, `J₃` of blocks for the searches: the
prover `workProverChkAt₃` in the state `((ω, a), t₂, t₃)` and in the state
`((ω, a'), s₂, s₃)` has the same runs (`SameRuns`) with the rules `weaveRulesAt` over
`sqRulesChk₃`. `workProver₃_sameRuns_rust_chk` is the case of `rustDecoder` and the gates.

`hgood`: the test fails unless the third stage ended in order, as `workGoodAt` does. `hk`: no
group squeezes more than `k` blocks. `hq`: an opening of level 1 has a position. -/
theorem workProverAt₃_sameRuns_coded_chk (Rl : Rules₃) (st₁ st₂ st₃ : List (WStep Block))
    (due₁ due₂ due₃ : List Block → Bool) (hD₁ : DueLaws st₁ due₁) (hD₂ : DueLaws st₂ due₂)
    (hD₃ : DueLaws st₃ due₃)
    (J₁ J₂ J₃ : ℕ) (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin G.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop) (hq : 0 < G.queries₁)
    (hk : ∀ g, groupWidth G K₀ K₁ g ≤ k) (x : Stmt) (w : Wit)
    (good : Blake2sView₃ h₁ h₂ → Bool)
    (hgood : ∀ v, good v = true →
      stageOkAt due₃ st₃ (stage₃ G K₀ K₁).sum J₃ v.coins₃ = true)
    (ω : ProverTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128))
    (a a' : Fin (𝒲).length → Fin k → Block) (t₂ s₂ : Fin (stage₂ G K₀).sum → Block)
    (t₃ s₃ : Fin (stage₃ G K₀ K₁).sum → Block) :
    SameRuns
      (workProverChkAt₃ (P := P) ℰ Why D piv Src Cm M₀ Sat Rl paths₁ paths₂ ser serO 𝒦
        (stage₁ G K₀ K₁ (R.nh + (ℰ).np)) (stage₂ G K₀) (stage₃ G K₀ K₁) st₁ st₂ st₃ due₁ due₂
        due₃ x w)
      (weaveRulesAt due₁ due₂ due₃ st₁ st₂ st₃
        (sqRulesChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (stage₁ G K₀ K₁ (R.nh + (ℰ).np))
          (stage₂ G K₀) (stage₃ G K₀ K₁) x w (stop₂ G h₁) (stop₃ G K₀ K₁ h₂)) J₁ J₂ J₃)
      (workProverChkAt₃ (P := P) ℰ Why D piv Src Cm M₀ Sat Rl paths₁ paths₂ ser serO 𝒦
        (stage₁ G K₀ K₁ (R.nh + (ℰ).np)) (stage₂ G K₀) (stage₃ G K₀ K₁) st₁ st₂ st₃ due₁ due₂
        due₃ x w)
      (weaveRulesAt due₁ due₂ due₃ st₁ st₂ st₃
        (sqRulesChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (stage₁ G K₀ K₁ (R.nh + (ℰ).np))
          (stage₂ G K₀) (stage₃ G K₀ K₁) x w (stop₂ G h₁) (stop₃ G K₀ K₁ h₂)) J₁ J₂ J₃)
      good ((ω, a), t₂, t₃) ((ω, a'), s₂, s₃) :=
  sameRuns_weaveProverAt₃ st₁ st₂ st₃ due₁ due₂ due₃ hD₁ hD₂ hD₃ Rl paths₁ paths₂ J₁ J₂ J₃
    (sq_loopParts_coded_chk R β k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv ser serO Src cnt dec Cm M₀ Sat hq
      hk x w ω a a' t₂ s₂ t₃ s₃) good hgood

end CodedRuns

section SameRuns

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd : Type} {p : Profile} {G : Geometry} {S : Placement G}
  {header : Stmt → HC → Hd} (R : HeaderReading Stmt HC Hd header G) (fq2 : Block → Fq2)
  (β : ℕ → F128) (k : ℕ) [NeZero k] (h₁ h₂ K₀ K₁ : ℕ) (hq₀ : G.queries₀ ≤ 2 ^ h₁)
  (hq₁ : G.queries₁ ≤ 2 ^ h₂) (Why : Type)
  {P : Compiled p Fp Fq2 Stmt Hd (Fin G.pins → F128)}
  (D : LayoutS.DataLayout S (DataIdx p P.witnessWords)) (piv : Fin G.pins → S.PadIdx)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
  (ser serO : RoundMsg (Fin G.pins → F128) (Chunk (sorts Fp Fq2)) F128 → List UInt8)
  (Src : Source p Fp Fq2 Stmt Hd (Fin G.pins → F128))

local notation "ℰ" => rustDecoder (Fp := Fp) R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ p

local notation "𝒦" => rustCode (Hd := Hd) (G := G) β k h₁ h₂ K₀ K₁ hq₀ hq₁

set_option quotPrecheck false in
local notation "𝒲" => stage₁ G K₀ K₁ (R.nh + (ℰ).np) ++ stage₂ G K₀ ++ stage₃ G K₀ K₁

variable [chk : PublicCheck S] in
/-- `workProver₃_sameRuns_rust` for the check of a `PublicCheck`: the same statement with
`Decoder.goodChk` in place of `Decoder.good`. `workProver₃_sameRuns_rust` is the case
`PublicCheck.pruned`. -/
theorem workProver₃_sameRuns_rust_chk (Rl : Rules₃) (st₁ st₂ st₃ : List (WStep Block))
    (J₁ J₂ J₃ : ℕ) (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin G.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop) (hq : 0 < G.queries₁)
    (hk : ∀ g, groupWidth G K₀ K₁ g ≤ k) (x : Stmt) (w : Wit)
    (good : Blake2sView₃ h₁ h₂ → Bool)
    (hgood : ∀ v, good v = true → stageOk st₃ (stage₃ G K₀ K₁).sum J₃ v.coins₃ = true)
    (ω : ProverTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128))
    (a a' : Fin (𝒲).length → Fin k → Block) (t₂ s₂ : Fin (stage₂ G K₀).sum → Block)
    (t₃ s₃ : Fin (stage₃ G K₀ K₁).sum → Block) :
    SameRuns
      (workProverChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat Rl paths₁ paths₂ ser serO 𝒦
        (stage₁ G K₀ K₁ (R.nh + (ℰ).np)) (stage₂ G K₀) (stage₃ G K₀ K₁) st₁ st₂ st₃ x w)
      (weaveRules st₁ st₂ st₃
        (sqRulesChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (stage₁ G K₀ K₁ (R.nh + (ℰ).np))
          (stage₂ G K₀) (stage₃ G K₀ K₁) x w (stop₂ G h₁) (stop₃ G K₀ K₁ h₂)) J₁ J₂ J₃)
      (workProverChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat Rl paths₁ paths₂ ser serO 𝒦
        (stage₁ G K₀ K₁ (R.nh + (ℰ).np)) (stage₂ G K₀) (stage₃ G K₀ K₁) st₁ st₂ st₃ x w)
      (weaveRules st₁ st₂ st₃
        (sqRulesChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (stage₁ G K₀ K₁ (R.nh + (ℰ).np))
          (stage₂ G K₀) (stage₃ G K₀ K₁) x w (stop₂ G h₁) (stop₃ G K₀ K₁ h₂)) J₁ J₂ J₃)
      good ((ω, a), t₂, t₃) ((ω, a'), s₂, s₃) := by
    have key := workProverAt₃_sameRuns_coded_chk R β k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂
      ser serO Src rustCnt (rustDec fq2) Rl st₁ st₂ st₃ (gateAt st₁) (gateAt st₂) (gateAt st₃)
      (gateAt_laws st₁) (gateAt_laws st₂) (gateAt_laws st₃) J₁ J₂ J₃ Cm M₀ Sat hq hk x w good
      (fun v hv => by rw [stageOkAt_gateAt]; exact hgood v hv) ω a a' t₂ s₂ t₃ s₃
    rw [workProverChkAt₃_gateAt, weaveRulesAt_gateAt] at key
    exact key

/-- **The hashed prover `workProver₃` of the decoder of the Rust, with searches, has the same
runs whatever its shadow blocks are.** For `rustDecoder`, `rustCode`, the widths `stage₁`,
`stage₂`, `stage₃`, the stop rules `stop₂`, `stop₃`, any rules `Rl` of a layout, any schedules
`st₁`, `st₂`, `st₃` and any numbers `J₁`, `J₂`, `J₃` of blocks for the searches: the prover in
the state `((ω, a), t₂, t₃)` and in the state `((ω, a'), s₂, s₃)` has the same runs
(`SameRuns`) with the rules `weaveRules` over `sqRules₃`. This is the hypothesis of
`fsOpenSeededGame_shadow_free`.

`hgood`: the test fails unless the third stage ended in order, as `workGood` does. `hk`: no
group squeezes more than `k` blocks. `hq`: an opening of level 1 has a position. -/
theorem workProver₃_sameRuns_rust (Rl : Rules₃) (st₁ st₂ st₃ : List (WStep Block))
    (J₁ J₂ J₃ : ℕ) (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin G.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop) (hq : 0 < G.queries₁)
    (hk : ∀ g, groupWidth G K₀ K₁ g ≤ k) (x : Stmt) (w : Wit)
    (good : Blake2sView₃ h₁ h₂ → Bool)
    (hgood : ∀ v, good v = true → stageOk st₃ (stage₃ G K₀ K₁).sum J₃ v.coins₃ = true)
    (ω : ProverTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128))
    (a a' : Fin (𝒲).length → Fin k → Block) (t₂ s₂ : Fin (stage₂ G K₀).sum → Block)
    (t₃ s₃ : Fin (stage₃ G K₀ K₁).sum → Block) :
    SameRuns
      (workProver₃ (P := P) ℰ Why D piv Src Cm M₀ Sat Rl paths₁ paths₂ ser serO 𝒦
        (stage₁ G K₀ K₁ (R.nh + (ℰ).np)) (stage₂ G K₀) (stage₃ G K₀ K₁) st₁ st₂ st₃ x w)
      (weaveRules st₁ st₂ st₃
        (sqRules₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (stage₁ G K₀ K₁ (R.nh + (ℰ).np))
          (stage₂ G K₀) (stage₃ G K₀ K₁) x w (stop₂ G h₁) (stop₃ G K₀ K₁ h₂)) J₁ J₂ J₃)
      (workProver₃ (P := P) ℰ Why D piv Src Cm M₀ Sat Rl paths₁ paths₂ ser serO 𝒦
        (stage₁ G K₀ K₁ (R.nh + (ℰ).np)) (stage₂ G K₀) (stage₃ G K₀ K₁) st₁ st₂ st₃ x w)
      (weaveRules st₁ st₂ st₃
        (sqRules₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (stage₁ G K₀ K₁ (R.nh + (ℰ).np))
          (stage₂ G K₀) (stage₃ G K₀ K₁) x w (stop₂ G h₁) (stop₃ G K₀ K₁ h₂)) J₁ J₂ J₃)
      good ((ω, a), t₂, t₃) ((ω, a'), s₂, s₃) :=
  workProver₃_sameRuns_rust_chk (chk := PublicCheck.pruned S) R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D
    piv paths₁ paths₂ ser serO Src Rl st₁ st₂ st₃ J₁ J₂ J₃ Cm M₀ Sat hq hk x w good hgood ω a a' t₂
    s₂ t₃ s₃

end SameRuns

end Recovery

end PQZcash.Hinoki.ZK
