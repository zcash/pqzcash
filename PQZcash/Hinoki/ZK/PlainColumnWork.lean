module

public import PQZcash.Hinoki.ZK.PlainGuessView
public import PQZcash.Hinoki.ZK.RecoveryRomWork
public import PQZcash.Hinoki.ZK.RecoveryRomFirstWork

@[expose] public section

/-!
# The view of the hashed prover with searches, read from its view in rounds

`PlainColumnGuess` at a key is about the view of `Recovery.workProver₃`, the hashed prover with
searches, on the tapes of the transcript oracle. The bounds of a closed column of level 0 are about
the view of the prover in rounds, for fixed challenges. The simulator of the interactive run
ties the two by laws (`hint_weave`, `openView_loop_forget_eq`, `fullProver₃_forget_close`); this
file ties them on each value of the randomness, which is what conditioning on the view needs.

## The tapes

An attempt reads three uniform tapes of `n + K` blocks. `mergeTapes₃` writes them as the merge of
three tapes of `n` blocks for the `coin` rounds and three of `K` blocks for the other rounds of
the searches, by the rule of each schedule (`coinPick`). `expect_openTapes_mergeTapes₃`: the
uniform tapes and the merged ones have the same law (`openTapes_merge_map`).

## Results

* `workLoopProver₃_forget_view`: for every state of the prover with a loop and searches, its
  shadow tapes, and tapes `t`, `u`: what `forgetView` keeps of its view on the merged tapes is
  `weaveView u` of `compressView` of what it keeps of `blake2sStageView` of the rounds of the
  prover without searches on the coins `t`, with the loop tapes completed by the shadow tapes
  after their stops. Conditional on `hgw`, `hgood`, `htrim` and `hrow`, the conditions of the
  three layers.
* `Recovery.sqRows_of_good`: `hrow` for the game of the squeezes of `wideLayout`; it is the step
  of `fullProver₃_forget_close` that reads the opened columns from the response.
* `Recovery.workProver₃_forget_view`: the above at `workProver₃`, with the view of the squeezes
  read from the view of the groups (`Rounds.Prover.squeeze_view`). The result reads the pads only
  through the view of the prover in rounds `(wideLayout …).prover`, at the challenges
  `workChallenges … t`, a function of `t` and the shadows.
* `Recovery.workProver₃_opened₁`: on a passing view, the positions of the first opening are
  those of level 0 at these challenges.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp PQZcash.Fields CompPoly
open MeasureTheory
open scoped ENNReal

/-! ## Merged tapes -/

section Merge

variable {B : Type} [Inhabited B]

omit [Inhabited B] in
/-- A merge of two tapes has the blocks of both, so it fills a tape of `n + K` blocks
(`ofFn_mergeOf`). -/
theorem length_mergeTapes (pick : List B → Bool) :
    ∀ (n : ℕ) (pre a b : List B), a.length + b.length = n →
      (mergeTapes pick pre a b).length = n
  | n, pre, [], b, h => by rw [mergeTapes_nil_left]; simpa using h
  | n, pre, x :: a, [], h => by rw [mergeTapes_nil_right]; simpa using h
  | 0, _, _ :: _, _ :: _, h => by simp at h
  | n + 1, pre, x :: a, y :: b, h => by
    cases hp : pick pre with
    | true =>
      rw [mergeTapes_cons_left hp, List.length_cons,
        length_mergeTapes pick n _ a (y :: b) (by simp only [List.length_cons] at h ⊢; omega)]
    | false =>
      rw [mergeTapes_cons_right hp, List.length_cons,
        length_mergeTapes pick n _ (x :: a) b (by simp only [List.length_cons] at h ⊢; omega)]

/-- The tape of `n + K` blocks merged from a tape of `n` blocks and a tape of `K` blocks. -/
def mergeOf (pick : List B → Bool) {n K : ℕ} (t : Fin n → B) (u : Fin K → B) :
    Fin (n + K) → B :=
  fun i => (mergeTapes pick [] (List.ofFn t) (List.ofFn u)).getD i default

/-- The blocks of a merged tape are the merge of the blocks. It turns the cuts of the merged
tapes into cuts of `mergeTapes` in `workLoopProver₃_forget_view`. -/
theorem ofFn_mergeOf (pick : List B → Bool) {n K : ℕ} (t : Fin n → B) (u : Fin K → B) :
    List.ofFn (mergeOf pick t u) = mergeTapes pick [] (List.ofFn t) (List.ofFn u) := by
  have hl := length_mergeTapes pick (n + K) [] (List.ofFn t) (List.ofFn u)
    (by rw [List.length_ofFn, List.length_ofFn])
  refine List.ext_getElem (by rw [List.length_ofFn, hl]) fun i h₁ h₂ => ?_
  rw [List.getElem_ofFn]
  unfold mergeOf
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂, Option.getD_some]

/-- The three tapes of an attempt with searches, merged from tapes `t` for the `coin` rounds and
`u` for the other rounds, by the rules of the three schedules. -/
def mergeTapes₃ (st₁ st₂ st₃ : List (WStep B)) {n₁ n₂ n₃ K₁ K₂ K₃ : ℕ}
    (t : Tapes₃ B n₁ n₂ n₃) (u : Tapes₃ B K₁ K₂ K₃) : Tapes₃ B (n₁ + K₁) (n₂ + K₂) (n₃ + K₃) :=
  (mergeOf (coinPick st₁) t.1 u.1, mergeOf (coinPick st₂) t.2.1 u.2.1,
    mergeOf (coinPick st₃) t.2.2 u.2.2)

variable [Fintype B] [Nonempty B]

/-- **Uniform tapes are merged uniform tapes.** An expectation over three uniform tapes of
`n + K` blocks is the expectation over uniform tapes `t` of `n` blocks and `u` of `K` blocks of
the merged tapes. It is `openTapes_merge_map` for a function of the tapes. -/
theorem expect_openTapes_mergeTapes₃ (st₁ st₂ st₃ : List (WStep B)) (n₁ n₂ n₃ K₁ K₂ K₃ : ℕ)
    (f : Tapes₃ B (n₁ + K₁) (n₂ + K₂) (n₃ + K₃) → ℝ≥0∞) :
    expect (openTapes B (n₁ + K₁) (n₂ + K₂) (n₃ + K₃)) f =
      expect (openTapes B n₁ n₂ n₃) fun t => expect (openTapes B K₁ K₂ K₃) fun u =>
        f (mergeTapes₃ st₁ st₂ st₃ t u) := by
  have hfin : ∀ {m : ℕ} (b : Fin m → B), (fun i : Fin m => (List.ofFn b).getD i default) = b :=
    fun b => funext fun i => by rw [getD_ofFn b default i.isLt]
  have h := openTapes_merge_map (coinPick st₁) (coinPick st₂) (coinPick st₃) n₁ n₂ n₃ K₁ K₂ K₃
    fun l₁ l₂ l₃ : List B => ((fun i => l₁.getD i default, fun i => l₂.getD i default,
      fun i => l₃.getD i default) : Tapes₃ B (n₁ + K₁) (n₂ + K₂) (n₃ + K₃))
  simp only [hfin, Prod.mk.eta] at h
  rw [show (fun b : Tapes₃ B (n₁ + K₁) (n₂ + K₂) (n₃ + K₃) => b) = id from rfl,
    PMF.map_id] at h
  rw [h, expect_bind]
  simp only [expect_map]
  rfl

end Merge

/-! ## The view of an attempt at the gates -/

/-- **At the gates, the view of an attempt with the rules `weaveRulesAt` is the view with the
rules `weaveRules`**, for any prover of a format of the transcript oracle. It is
`weaveRulesAt_gateAt` under `openViewOf`, whose tapes have the lengths of the rules: a rewrite
of the rules alone does not typecheck there. -/
theorem openViewOf_weaveRulesAt_gateAt {ℓ : Blake2sOracle} {Salt Row V Tr₁ Tr₂ R₁ R₂ Out Ω : Type}
    {m₁ m₂ : ℕ} {F : FSFormat₃ blake2s .transcript ℓ Salt Row V Tr₁ Tr₂ R₁ R₂ Out m₁ m₂}
    (P : FSProver₃ F Ω) (st₁ st₂ st₃ : List (WStep Block)) (S : OpenRules Ω Block)
    (K₁ K₂ K₃ : ℕ) (ω : Ω) (b : Tapes₃ Block (S.N₁ + K₁) (S.N₂ + K₂) (S.N₃ + K₃)) :
    openViewOf P (weaveRulesAt (gateAt st₁) (gateAt st₂) (gateAt st₃) st₁ st₂ st₃ S K₁ K₂ K₃) ω
        b =
      openViewOf P (weaveRules st₁ st₂ st₃ S K₁ K₂ K₃) ω b := by
  have e₁ : (weaveRulesAt (gateAt st₁) (gateAt st₂) (gateAt st₃) st₁ st₂ st₃ S K₁ K₂ K₃).stop₁ =
      (weaveRules st₁ st₂ st₃ S K₁ K₂ K₃).stop₁ := by rw [weaveRulesAt_gateAt]
  have e₂ : (weaveRulesAt (gateAt st₁) (gateAt st₂) (gateAt st₃) st₁ st₂ st₃ S K₁ K₂ K₃).stop₂ =
      (weaveRules st₁ st₂ st₃ S K₁ K₂ K₃).stop₂ := by rw [weaveRulesAt_gateAt]
  have e₃ : (weaveRulesAt (gateAt st₁) (gateAt st₂) (gateAt st₃) st₁ st₂ st₃ S K₁ K₂ K₃).stop₃ =
      (weaveRules st₁ st₂ st₃ S K₁ K₂ K₃).stop₃ := by rw [weaveRulesAt_gateAt]
  unfold openViewOf OpenRules.cut₁ OpenRules.cut₂ OpenRules.cut₃
  rw [e₁, e₂, e₃]
  rfl

/-! ## The three layers on one value of the randomness -/

section Layers

variable {M Z Ω : Type} {h₁ h₂ : ℕ} (R : Rules₃)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
  (ser serO : M → List UInt8)
  (opened₁R : List (M × Block) → List (M × Block) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)))
  (openedR : List (M × Block) → List (M × Block) → List (M × Block) → Z →
    Finset (Fin (2 ^ h₁ + 2 ^ h₂)))
  (rowR : List (M × Block) → List (M × Block) → List (M × Block) → Z →
    Fin (2 ^ h₁ + 2 ^ h₂) → List F128)
  (G : Rounds.Prover Ω Block M Z) (rows₁ : Ω → Fin (2 ^ h₁) → List F128)
  (rows₂ : Ω → List Block → Fin (2 ^ h₂) → List F128) (n₁ n₂ n₃ : ℕ)
  (st₁ st₂ st₃ : List (WStep Block))

/-- **The view of the prover with a loop and searches that sends at any due rounds, on one
value of the randomness.** `workLoopProver₃_forget_view` for `workLoopProverAt₃`, the rules
`weaveRulesAt` and the simulator `weaveViewAt`, at rounds with the laws `DueLaws`. For a
state `ω`, shadow tapes `s₂`, `s₃` of the two loops, tapes `t` of the `coin` rounds and `u` of
the other rounds of the searches: what `forgetView` keeps of the view of `workLoopProver₃` on
the merged tapes is `weaveViewAt u` of `compressView` of what `forgetView good` keeps of
`blake2sStageView` of the rounds of `G` on the first coin tape and the two others completed by
the shadow tapes after the stops `d₂`, `d₃`. The three layers are `forget_openViewOf_weaveAt`,
`forget_openViewOf_loop` and `blake2sRoundsProver₃_forget_view`, with their conditions `hgw`,
`hgood`, `htrim` and `hrow`. -/
theorem workLoopProverAt₃_forget_view (due₁ due₂ due₃ : List Block → Bool) (hD₁ : DueLaws st₁ due₁)
    (hD₂ : DueLaws st₂ due₂) (hD₃ : DueLaws st₃ due₃)
    (good : Blake2sView₃ h₁ h₂ → Bool)
    (halt : List (M × Block) → Bool) (d₂ d₃ : List Block → Bool) {K₁ K₂ K₃ : ℕ}
    (hgw : ∀ v b₁ b₂ b₃, good (weaveOfAt due₁ due₂ due₃ st₁ st₂ st₃ v b₁ b₂ b₃) = good v)
    (hgood : ∀ ω (b₁ b₂ b₃ : List Block),
      good ((blake2sRoundsProver₃ ser serO opened₁R openedR Context.opening paths₁ paths₂ G
        rows₁ rows₂).view ω b₁ b₂ b₃) = true →
      ∀ i ≤ (b₁ ++ b₂ ++ b₃).length, halt (G.rounds ω [] ((b₁ ++ b₂ ++ b₃).take i)) = false)
    (htrim : ∀ a c v, good (Blake2sView₃.trim a c v) = good v)
    (hrow : ∀ ω (b₁ b₂ b₃ : List Block), b₁.length = n₁ → b₂.length = n₂ → b₃.length = n₃ →
      (good ((blake2sRoundsProver₃ ser serO opened₁R openedR Context.opening paths₁ paths₂ G
          rows₁ rows₂).view ω b₁ b₂ b₃) = true ∨
        good (blake2sStageView ser serO opened₁R openedR rowR (G.rounds ω [] b₁)
          (G.rounds ω b₁ b₂) (G.rounds ω (b₁ ++ b₂) b₃) (G.last ω (b₁ ++ b₂ ++ b₃))) = true) →
      ∀ j, (j ∈ opened₁R (G.rounds ω [] b₁) (G.rounds ω b₁ b₂) ∨
          j ∈ openedR (G.rounds ω [] b₁) (G.rounds ω b₁ b₂) (G.rounds ω (b₁ ++ b₂) b₃)
            (G.last ω (b₁ ++ b₂ ++ b₃))) →
        rowR (G.rounds ω [] b₁) (G.rounds ω b₁ b₂) (G.rounds ω (b₁ ++ b₂) b₃)
          (G.last ω (b₁ ++ b₂ ++ b₃)) j = Fin.append (rows₁ ω) (rows₂ ω b₁) j)
    (ω : Ω) (s₂ : Fin n₂ → Block) (s₃ : Fin n₃ → Block) (t : Tapes₃ Block n₁ n₂ n₃)
    (u : Tapes₃ Block K₁ K₂ K₃) :
    forgetView (workGoodAt due₁ due₂ due₃ st₁ st₂ st₃ n₁ n₂ n₃ K₁ K₂ K₃ good)
        (openViewOf (workLoopProverAt₃ R paths₁ paths₂ ser serO opened₁R openedR G rows₁ rows₂
          n₂ n₃ due₁ due₂ due₃ st₁ st₂ st₃) (weaveRulesAt due₁ due₂ due₃ st₁ st₂ st₃ (loopRules G
              n₁ n₂ n₃ halt d₂ d₃) K₁ K₂ K₃)
          (ω, s₂, s₃) (mergeTapes₃ st₁ st₂ st₃ t u)) =
      ((forgetView good (blake2sStageView ser serO opened₁R openedR rowR
          (G.rounds ω [] (List.ofFn t.1))
          (G.rounds ω (List.ofFn t.1) (List.ofFn (mixAt (cutLen d₂ t.2.1) t.2.1 s₂)))
          (G.rounds ω (List.ofFn t.1 ++ List.ofFn (mixAt (cutLen d₂ t.2.1) t.2.1 s₂))
            (List.ofFn (mixAt (cutLen d₃ t.2.2) t.2.2 s₃)))
          (G.last ω (List.ofFn t.1 ++ List.ofFn (mixAt (cutLen d₂ t.2.1) t.2.1 s₂) ++
            List.ofFn (mixAt (cutLen d₃ t.2.2) t.2.2 s₃))))).map (compressView d₂ d₃)).bind
        (weaveViewAt due₁ due₂ due₃ st₁ st₂ st₃ n₁ n₂ n₃ (List.ofFn u.1, List.ofFn u.2.1, List.ofFn
            u.2.2)) := by
  -- The searches.
  have e₁ := forget_openViewOf_weaveAt R R paths₁ paths₂ (fun ω => rows₁ ω.1)
    (fun ω b₁ => rows₂ ω.1 b₁) (fun ω bs => ser (G.msg ω.1 bs))
    (fun ω (b₁ bs : List Block) => ser (G.msg ω.1 (b₁ ++ bs)))
    (fun ω (b₁ b₂ bs : List Block) => headMsg serO ser G ω.1 (b₁ ++ completeTape ω.2.1 b₂) bs)
    (fun ω (b₁ b₂ : List Block) =>
      opened₁R (G.rounds ω.1 [] b₁) (G.rounds ω.1 b₁ (completeTape ω.2.1 b₂)))
    (fun ω (b₁ b₂ b₃ : List Block) =>
      openedR (G.rounds ω.1 [] b₁) (G.rounds ω.1 b₁ (completeTape ω.2.1 b₂))
        (G.rounds ω.1 (b₁ ++ completeTape ω.2.1 b₂) (completeTape ω.2.2 b₃))
        (G.last ω.1 (b₁ ++ completeTape ω.2.1 b₂ ++ completeTape ω.2.2 b₃)))
    hD₁ hD₂ hD₃ hgw (loopRules G n₁ n₂ n₃ halt d₂ d₃) (ω, s₂, s₃) t u
  -- The loops.
  have e₂ := forget_openViewOf_loop ser serO opened₁R openedR Context.opening paths₁ paths₂ G
    rows₁ rows₂ n₁ n₂ n₃ good halt d₂ d₃ hgood htrim ω s₂ s₃ t
  -- The columns.
  have e₃ := blake2sRoundsProver₃_forget_view ser serO opened₁R openedR rowR Context.opening
    paths₁ paths₂ G rows₁ rows₂ good ω (List.ofFn t.1)
    (List.ofFn (mixAt (cutLen d₂ t.2.1) t.2.1 s₂)) (List.ofFn (mixAt (cutLen d₃ t.2.2) t.2.2 s₃))
    (hrow ω _ _ _ List.length_ofFn List.length_ofFn List.length_ofFn)
  simp only [openViewOf, OpenRules.cut₁, OpenRules.cut₂, OpenRules.cut₃, mergeTapes₃]
  erw [ofFn_mergeOf (B := Block), ofFn_mergeOf (B := Block),
    ofFn_mergeOf (B := Block)]
  exact e₁.trans (congrArg (fun o => Option.bind o _) (e₂.trans (congrArg _ e₃)))

/-- **The view of the prover with a loop and searches, on one value of the randomness.** For a
state `ω`, shadow tapes `s₂`, `s₃` of the two loops, tapes `t` of the `coin` rounds and `u` of
the other rounds of the searches: what `forgetView` keeps of the view of `workLoopProver₃` on
the merged tapes is `weaveView u` of `compressView` of what `forgetView good` keeps of
`blake2sStageView` of the rounds of `G` on the first coin tape and the two others completed by
the shadow tapes after the stops `d₂`, `d₃`. The three layers are `forget_openViewOf_weave`,
`forget_openViewOf_loop` and `blake2sRoundsProver₃_forget_view`, with their conditions `hgw`,
`hgood`, `htrim` and `hrow`. -/
theorem workLoopProver₃_forget_view (good : Blake2sView₃ h₁ h₂ → Bool)
    (halt : List (M × Block) → Bool) (d₂ d₃ : List Block → Bool) {K₁ K₂ K₃ : ℕ}
    (hgw : ∀ v b₁ b₂ b₃, good (weaveOf st₁ st₂ st₃ v b₁ b₂ b₃) = good v)
    (hgood : ∀ ω (b₁ b₂ b₃ : List Block),
      good ((blake2sRoundsProver₃ ser serO opened₁R openedR Context.opening paths₁ paths₂ G
        rows₁ rows₂).view ω b₁ b₂ b₃) = true →
      ∀ i ≤ (b₁ ++ b₂ ++ b₃).length, halt (G.rounds ω [] ((b₁ ++ b₂ ++ b₃).take i)) = false)
    (htrim : ∀ a c v, good (Blake2sView₃.trim a c v) = good v)
    (hrow : ∀ ω (b₁ b₂ b₃ : List Block), b₁.length = n₁ → b₂.length = n₂ → b₃.length = n₃ →
      (good ((blake2sRoundsProver₃ ser serO opened₁R openedR Context.opening paths₁ paths₂ G
          rows₁ rows₂).view ω b₁ b₂ b₃) = true ∨
        good (blake2sStageView ser serO opened₁R openedR rowR (G.rounds ω [] b₁)
          (G.rounds ω b₁ b₂) (G.rounds ω (b₁ ++ b₂) b₃) (G.last ω (b₁ ++ b₂ ++ b₃))) = true) →
      ∀ j, (j ∈ opened₁R (G.rounds ω [] b₁) (G.rounds ω b₁ b₂) ∨
          j ∈ openedR (G.rounds ω [] b₁) (G.rounds ω b₁ b₂) (G.rounds ω (b₁ ++ b₂) b₃)
            (G.last ω (b₁ ++ b₂ ++ b₃))) →
        rowR (G.rounds ω [] b₁) (G.rounds ω b₁ b₂) (G.rounds ω (b₁ ++ b₂) b₃)
          (G.last ω (b₁ ++ b₂ ++ b₃)) j = Fin.append (rows₁ ω) (rows₂ ω b₁) j)
    (ω : Ω) (s₂ : Fin n₂ → Block) (s₃ : Fin n₃ → Block) (t : Tapes₃ Block n₁ n₂ n₃)
    (u : Tapes₃ Block K₁ K₂ K₃) :
    forgetView (workGood st₁ st₂ st₃ n₁ n₂ n₃ K₁ K₂ K₃ good)
        (openViewOf (workLoopProver₃ R paths₁ paths₂ ser serO opened₁R openedR G rows₁ rows₂
          n₂ n₃ st₁ st₂ st₃) (weaveRules st₁ st₂ st₃ (loopRules G n₁ n₂ n₃ halt d₂ d₃) K₁ K₂ K₃)
          (ω, s₂, s₃) (mergeTapes₃ st₁ st₂ st₃ t u)) =
      ((forgetView good (blake2sStageView ser serO opened₁R openedR rowR
          (G.rounds ω [] (List.ofFn t.1))
          (G.rounds ω (List.ofFn t.1) (List.ofFn (mixAt (cutLen d₂ t.2.1) t.2.1 s₂)))
          (G.rounds ω (List.ofFn t.1 ++ List.ofFn (mixAt (cutLen d₂ t.2.1) t.2.1 s₂))
            (List.ofFn (mixAt (cutLen d₃ t.2.2) t.2.2 s₃)))
          (G.last ω (List.ofFn t.1 ++ List.ofFn (mixAt (cutLen d₂ t.2.1) t.2.1 s₂) ++
            List.ofFn (mixAt (cutLen d₃ t.2.2) t.2.2 s₃))))).map (compressView d₂ d₃)).bind
        (weaveView st₁ st₂ st₃ n₁ n₂ n₃ (List.ofFn u.1, List.ofFn u.2.1, List.ofFn u.2.2)) := by
  have key := workLoopProverAt₃_forget_view R paths₁ paths₂ ser serO opened₁R openedR rowR G rows₁
    rows₂ n₁ n₂ n₃ st₁ st₂ st₃ (gateAt st₁) (gateAt st₂) (gateAt st₃) (gateAt_laws st₁)
    (gateAt_laws st₂) (gateAt_laws st₃) good halt d₂ d₃ (K₁ := K₁) (K₂ := K₂) (K₃ := K₃) hgw
    hgood htrim hrow ω s₂ s₃ t u
  rwa [workGoodAt_gateAt, workLoopProverAt₃_gateAt, openViewOf_weaveRulesAt_gateAt,
    weaveViewAt_gateAt] at key

end Layers

namespace Recovery

open Schedule LayoutS Disclosures Interactive CompactS Checks

/-! ## The hashed Recovery prover with searches -/

section Work

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd : Type} {p : Profile} {G : Geometry} {S : Placement G}
  {header : Stmt → HC → Hd} {k : ℕ}
  (E : Decoder p Fp Fq2 Stmt HC Hd header G (Fin k → Block)) (Why : Type)
  {P : Compiled p Fp Fq2 Stmt Hd (Fin G.pins → F128)}
  (D : LayoutS.DataLayout S (DataIdx p P.witnessWords)) (piv : Fin G.pins → S.PadIdx)
  (Src : Source p Fp Fq2 Stmt Hd (Fin G.pins → F128))
  (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
  (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin G.pins → F128)
    (Data p P.witnessWords))
  (Sat : Stmt → Wit → Prop) {h₁ h₂ : ℕ}
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
  (ser serO : RoundMsg (Fin G.pins → F128) (Chunk (sorts Fp Fq2)) F128 → List UInt8)
  {Kc : ColumnCode F128 G Hd (Fin G.groups → Fin k → Block) (2 ^ h₁) (2 ^ h₂)}
  (ws₁ ws₂ ws₃ : List ℕ) (x : Stmt) (w : Wit)

set_option quotPrecheck false in
/-- The game of the squeezes of `wideLayout`. -/
local notation "𝔖" => (((wideLayout E Why D piv Src Cm M₀ Sat).prover x w).squeeze
  ((wideLayout E Why D piv Src Cm M₀ Sat).halt x) (ws₁ ++ ws₂ ++ ws₃))

set_option quotPrecheck false in
/-- The game of the squeezes of `wideLayoutChk`, the check of a `PublicCheck`. -/
local notation "𝔖ₖ" => (((wideLayoutChk E Why D piv Src Cm M₀ Sat).prover x w).squeeze
  ((wideLayoutChk E Why D piv Src Cm M₀ Sat).halt x) (ws₁ ++ ws₂ ++ ws₃))

set_option quotPrecheck false in
/-- The reader of the view of the format from the rounds of the squeezes. -/
local notation "𝔙" hK:max => blake2sStageView (h₁ := h₁) (h₂ := h₂) (optSer ser) (optSer serO)
  (sqOpened₁ E Kc ws₁ ws₂ x) (fun _ _ _ z => lastOpenedOf Kc (firstLeaf h₁ h₂) z)
  (fun _ _ _ z => columnOfView (wideSlices E Why D hK) z)

variable [chk : PublicCheck S] in
/-- `sqRows_of_good` for the check of a `PublicCheck`: the same statement with `Decoder.goodChk` in
place of `Decoder.good`. `sqRows_of_good` is the case `PublicCheck.pruned`. -/
theorem sqRows_of_good_chk (hK : Kc.Reads E.frame) (hpos : Kc.EarlyPos)
    (hsq : SqueezePos E Kc ws₁ ws₂) (hq : 0 < G.queries₁)
    (hws₁ : ws₁.length = E.nh + E.np + (G.lanes₀ + 1)) (hws₂ : ws₂.length = 2)
    (ω : (ProverTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128)) ×
      (Fin (ws₁ ++ ws₂ ++ ws₃).length → Fin k → Block)) (b₁ b₂ b₃ : List Block)
    (hb₁ : b₁.length = ws₁.sum) (hb₂ : b₂.length = ws₂.sum)
    (hg : romGood₃ h₁ h₂ ((blake2sRoundsProver₃ (optSer ser) (optSer serO)
          (sqOpened₁ E Kc ws₁ ws₂ x) (fun _ _ _ z => lastOpenedOf Kc (firstLeaf h₁ h₂) z)
          Context.opening paths₁ paths₂ 𝔖ₖ
          (fun ω => wideRows₁ (header := header) Why D Src Cm M₀ Kc x w ω.1)
          (sqRows₂ E Why D Src Cm M₀ Kc ws₁ ws₂ ws₃ x w)).view ω b₁ b₂ b₃) = true ∨
      romGood₃ h₁ h₂ ((𝔙 hK) ((𝔖ₖ).rounds ω [] b₁) ((𝔖ₖ).rounds ω b₁ b₂)
        ((𝔖ₖ).rounds ω (b₁ ++ b₂) b₃) ((𝔖ₖ).last ω (b₁ ++ b₂ ++ b₃))) = true)
    (j : Fin (2 ^ h₁ + 2 ^ h₂))
    (hj : j ∈ sqOpened₁ E Kc ws₁ ws₂ x ((𝔖ₖ).rounds ω [] b₁) ((𝔖ₖ).rounds ω b₁ b₂) ∨
      j ∈ lastOpenedOf Kc (firstLeaf h₁ h₂) ((𝔖ₖ).last ω (b₁ ++ b₂ ++ b₃))) :
    columnOfView (wideSlices E Why D hK) ((𝔖ₖ).last ω (b₁ ++ b₂ ++ b₃)) j =
      Fin.append (wideRows₁ (header := header) Why D Src Cm M₀ Kc x w ω.1)
        (sqRows₂ E Why D Src Cm M₀ Kc ws₁ ws₂ ws₃ x w ω b₁) j := by
  obtain ⟨ω, sh⟩ := ω
  have h3 := Rounds.regroup_append₃ ws₁ ws₂ ws₃ (List.ofFn sh) b₁ b₂ b₃ List.length_ofFn
    hb₁.symm hb₂.symm
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = Rounds.regroup ws₁ ((List.ofFn sh).take ws₁.length) b₁ :=
    ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c₂, c₂ = Rounds.regroup ws₂
      (((List.ofFn sh).drop ws₁.length).take ws₂.length) b₂ := ⟨_, rfl⟩
  obtain ⟨c₃, hc₃⟩ : ∃ c₃, c₃ = Rounds.regroup ws₃
      (((List.ofFn sh).drop ws₁.length).drop ws₂.length) b₃ := ⟨_, rfl⟩
  rw [← hc₁, ← hc₂, ← hc₃] at h3
  have hs₁ : ((List.ofFn sh).take ws₁.length).length = ws₁.length := by
    rw [List.length_take, List.length_ofFn, List.length_append, List.length_append]
    omega
  have hs₂ : (((List.ofFn sh).drop ws₁.length).take ws₂.length).length = ws₂.length := by
    rw [List.length_take, List.length_drop, List.length_ofFn, List.length_append,
      List.length_append]
    omega
  have hl₁ : c₁.length = E.nh + E.np + (G.lanes₀ + 1) := by
    rw [hc₁, Rounds.length_regroup ws₁ _ b₁ hb₁.symm hs₁, hws₁]
  have hl₂ : c₂.length = 2 := by
    rw [hc₂, Rounds.length_regroup ws₂ _ b₂ hb₂.symm hs₂, hws₂]
  -- The response is a view.
  have hz0 : (lastOpenedOf Kc (firstLeaf h₁ h₂)
      (((wideLayoutChk E Why D piv Src Cm M₀ Sat).prover x w).last ω
        (Rounds.regroup (ws₁ ++ ws₂ ++ ws₃) (List.ofFn sh) (b₁ ++ b₂ ++ b₃)))).Nonempty :=
    hg.elim (fun h => of_decide_eq_true h) fun h => of_decide_eq_true h
  have hz := (nonempty_lastOpenedOf_iff Kc hq _ _).mp hz0
  rw [h3] at hz
  -- The positions of the two openings, at the wide challenges of the prover.
  have hj' : j ∈ wideOpened₁ E Kc x (c₁ ++ c₂) ∨
      j ∈ lastOpenedOf Kc (firstLeaf h₁ h₂)
        (((wideLayoutChk E Why D piv Src Cm M₀ Sat).prover x w).last ω (c₁ ++ c₂ ++ c₃)) := by
    rcases hj with hj | hj
    · left
      have hj1 : j ∈ wideOpened₁ E Kc x (Rounds.regroup (ws₁ ++ ws₂)
          (List.replicate (ws₁ ++ ws₂).length default)
          (((((wideLayoutChk E Why D piv Src Cm M₀ Sat).prover x w).squeeze
              ((wideLayoutChk E Why D piv Src Cm M₀ Sat).halt x) (ws₁ ++ ws₂ ++ ws₃)).rounds
                (ω, sh) [] b₁ ++
            (((wideLayoutChk E Why D piv Src Cm M₀ Sat).prover x w).squeeze
              ((wideLayoutChk E Why D piv Src Cm M₀ Sat).halt x) (ws₁ ++ ws₂ ++ ws₃)).rounds
                (ω, sh) b₁ b₂).map Prod.snd)) := hj
      rw [List.map_append, Rounds.Prover.map_snd_rounds, Rounds.Prover.map_snd_rounds,
        hsq x _ ((List.ofFn sh).take ws₁.length ++
          ((List.ofFn sh).drop ws₁.length).take ws₂.length) (b₁ ++ b₂)
          List.length_replicate (by rw [List.length_append, hs₁, hs₂, List.length_append])
          (by rw [List.sum_append, List.length_append, hb₁, hb₂]),
        Rounds.regroup_append ws₁ ws₂ _ _ b₁ b₂ hb₁.symm hs₁, ← hc₁, ← hc₂] at hj1
      exact hj1
    · right
      have hj2 : j ∈ lastOpenedOf Kc (firstLeaf h₁ h₂)
          (((wideLayoutChk E Why D piv Src Cm M₀ Sat).prover x w).last ω
            (Rounds.regroup (ws₁ ++ ws₂ ++ ws₃) (List.ofFn sh) (b₁ ++ b₂ ++ b₃))) := hj
      rwa [h3] at hj2
  have key := wideLayout_open_rows_chk E Why D piv Src Cm M₀ Sat (wideSlices E Why D hK) hpos x w
    ω c₁ c₂ c₃ hl₁ hl₂ hz j hj'
  rw [← h3, hc₁] at key
  exact key

/-- **On a run of the game of the squeezes that passes, the columns read from the response are the
committed columns.** This is the condition `hrow` of `blake2sRoundsProver₃_forget_view` for the
game of the squeezes of `wideLayout`, with the columns `wideRows₁` and `sqRows₂`; it is the step of
`fullProver₃_forget_close` that reads the opened columns (`wideLayout_open_rows`), stated by itself.
Conditional on `hK`, `hpos`, `hsq`, `hq`, `hws₁` and `hws₂` of that theorem. -/
theorem sqRows_of_good (hK : Kc.Reads E.frame) (hpos : Kc.EarlyPos)
    (hsq : SqueezePos E Kc ws₁ ws₂) (hq : 0 < G.queries₁)
    (hws₁ : ws₁.length = E.nh + E.np + (G.lanes₀ + 1)) (hws₂ : ws₂.length = 2)
    (ω : (ProverTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128)) ×
      (Fin (ws₁ ++ ws₂ ++ ws₃).length → Fin k → Block)) (b₁ b₂ b₃ : List Block)
    (hb₁ : b₁.length = ws₁.sum) (hb₂ : b₂.length = ws₂.sum)
    (hg : romGood₃ h₁ h₂ ((blake2sRoundsProver₃ (optSer ser) (optSer serO)
          (sqOpened₁ E Kc ws₁ ws₂ x) (fun _ _ _ z => lastOpenedOf Kc (firstLeaf h₁ h₂) z)
          Context.opening paths₁ paths₂ 𝔖
          (fun ω => wideRows₁ (header := header) Why D Src Cm M₀ Kc x w ω.1)
          (sqRows₂ E Why D Src Cm M₀ Kc ws₁ ws₂ ws₃ x w)).view ω b₁ b₂ b₃) = true ∨
      romGood₃ h₁ h₂ ((𝔙 hK) ((𝔖).rounds ω [] b₁) ((𝔖).rounds ω b₁ b₂) ((𝔖).rounds ω (b₁ ++ b₂) b₃)
        ((𝔖).last ω (b₁ ++ b₂ ++ b₃))) = true)
    (j : Fin (2 ^ h₁ + 2 ^ h₂))
    (hj : j ∈ sqOpened₁ E Kc ws₁ ws₂ x ((𝔖).rounds ω [] b₁) ((𝔖).rounds ω b₁ b₂) ∨
      j ∈ lastOpenedOf Kc (firstLeaf h₁ h₂) ((𝔖).last ω (b₁ ++ b₂ ++ b₃))) :
    columnOfView (wideSlices E Why D hK) ((𝔖).last ω (b₁ ++ b₂ ++ b₃)) j =
      Fin.append (wideRows₁ (header := header) Why D Src Cm M₀ Kc x w ω.1)
        (sqRows₂ E Why D Src Cm M₀ Kc ws₁ ws₂ ws₃ x w ω b₁) j :=
  sqRows_of_good_chk (chk := PublicCheck.pruned S) E Why D piv Src Cm M₀ Sat paths₁ paths₂ ser serO
    ws₁ ws₂ ws₃ x w hK hpos hsq hq hws₁ hws₂ ω b₁ b₂ b₃ hb₁ hb₂ hg j hj

/-- The challenges of the prover in rounds on the tapes `t` of the `coin` rounds: the wide
challenges of the squeezes of the first coin tape and the two others completed by the shadow
tapes `s₂`, `s₃` after the stops `d₂`, `d₃`, with the shadow `sh` for the blocks that a round
does not squeeze. -/
def workChallenges (d₂ d₃ : List Block → Bool) (sh : Fin (ws₁ ++ ws₂ ++ ws₃).length → Fin k → Block)
    (s₂ : Fin ws₂.sum → Block) (s₃ : Fin ws₃.sum → Block)
    (t : Tapes₃ Block ws₁.sum ws₂.sum ws₃.sum) : List (Fin k → Block) :=
  Rounds.regroup (ws₁ ++ ws₂ ++ ws₃) (List.ofFn sh)
    (List.ofFn t.1 ++ List.ofFn (mixAt (cutLen d₂ t.2.1) t.2.1 s₂) ++
      List.ofFn (mixAt (cutLen d₃ t.2.2) t.2.2 s₃))

variable [chk : PublicCheck S] in
/-- **The view of the hashed Recovery prover with searches that sends at any due rounds, read
from the rounds of its squeezes**, on every value of the randomness, for the check of any
`PublicCheck`: `workProver₃_forget_rounds_chk` for `workProverChkAt₃`, `weaveRulesAt` and
`weaveViewAt`, at rounds with the laws `DueLaws`. -/
theorem workProverAt₃_forget_rounds_chk (R : Rules₃) (st₁ st₂ st₃ : List (WStep Block))
    (due₁ due₂ due₃ : List Block → Bool) (hD₁ : DueLaws st₁ due₁)
    (hD₂ : DueLaws st₂ due₂) (hD₃ : DueLaws st₃ due₃)
    (hK : Kc.Reads E.frame) (hpos : Kc.EarlyPos) (hsq : SqueezePos E Kc ws₁ ws₂)
    (hq : 0 < G.queries₁) (hws₁ : ws₁.length = E.nh + E.np + (G.lanes₀ + 1))
    (hws₂ : ws₂.length = 2) (d₂ d₃ : List Block → Bool) {K₁ K₂ K₃ : ℕ}
    (sp : ProverTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128))
    (sh : Fin (ws₁ ++ ws₂ ++ ws₃).length → Fin k → Block) (s₂ : Fin ws₂.sum → Block)
    (s₃ : Fin ws₃.sum → Block) (t : Tapes₃ Block ws₁.sum ws₂.sum ws₃.sum)
    (u : Tapes₃ Block K₁ K₂ K₃) :
    forgetView (workGoodAt due₁ due₂ due₃ st₁ st₂ st₃ ws₁.sum ws₂.sum ws₃.sum K₁ K₂ K₃ (romGood₃ h₁
        h₂))
        (openViewOf (workProverChkAt₃ E Why D piv Src Cm M₀ Sat R paths₁ paths₂ ser serO Kc ws₁ ws₂
          ws₃ st₁ st₂ st₃ due₁ due₂ due₃ x w)
          (weaveRulesAt due₁ due₂ due₃ st₁ st₂ st₃ (sqRulesChk₃ E Why D piv Src Cm M₀ Sat ws₁ ws₂
              ws₃ x w d₂ d₃)
            K₁ K₂ K₃) ((sp, sh), s₂, s₃) (mergeTapes₃ st₁ st₂ st₃ t u)) =
      ((forgetView (romGood₃ h₁ h₂) ((𝔙 hK)
          ((𝔖ₖ).rounds (sp, sh) [] (List.ofFn t.1))
          ((𝔖ₖ).rounds (sp, sh) (List.ofFn t.1) (List.ofFn (mixAt (cutLen d₂ t.2.1) t.2.1 s₂)))
          ((𝔖ₖ).rounds (sp, sh) (List.ofFn t.1 ++ List.ofFn (mixAt (cutLen d₂ t.2.1) t.2.1 s₂))
            (List.ofFn (mixAt (cutLen d₃ t.2.2) t.2.2 s₃)))
          ((𝔖ₖ).last (sp, sh) (List.ofFn t.1 ++ List.ofFn (mixAt (cutLen d₂ t.2.1) t.2.1 s₂) ++
            List.ofFn (mixAt (cutLen d₃ t.2.2) t.2.2 s₃))))).map (compressView d₂ d₃)).bind
        (weaveViewAt due₁ due₂ due₃ st₁ st₂ st₃ ws₁.sum ws₂.sum ws₃.sum
          (List.ofFn u.1, List.ofFn u.2.1, List.ofFn u.2.2)) :=
  workLoopProverAt₃_forget_view R paths₁ paths₂ (optSer ser) (optSer serO)
    (sqOpened₁ E Kc ws₁ ws₂ x) (fun _ _ _ z => lastOpenedOf Kc (firstLeaf h₁ h₂) z)
    (fun _ _ _ z => columnOfView (wideSlices E Why D hK) z) 𝔖ₖ
    (fun ω => wideRows₁ (header := header) Why D Src Cm M₀ Kc x w ω.1)
    (sqRows₂ E Why D Src Cm M₀ Kc ws₁ ws₂ ws₃ x w) ws₁.sum ws₂.sum ws₃.sum st₁ st₂ st₃
    due₁ due₂ due₃ hD₁ hD₂ hD₃ (romGood₃ h₁ h₂) Rounds.flagStop d₂ d₃ (fun _ _ _ _ => rfl)
    (fun ω b₁ b₂ b₃ hg i hi => Rounds.Prover.squeeze_flagStop_eq_false _ _ (ws₁ ++ ws₂ ++ ws₃) ω
      (b₁ ++ b₂ ++ b₃) (fun i hi => romLayout_halt_eq_false_chk E x w ω.1 _
        ((nonempty_lastOpenedOf_iff Kc hq _ _).mp (of_decide_eq_true hg)) i hi) i hi)
    (fun _ _ _ => rfl)
    (fun ω b₁ b₂ b₃ hb₁ hb₂ _ hg j hj => sqRows_of_good_chk E Why D piv Src Cm M₀ Sat paths₁ paths₂
      ser serO ws₁ ws₂ ws₃ x w hK hpos hsq hq hws₁ hws₂ ω b₁ b₂ b₃ hb₁ hb₂ hg j hj)
    (sp, sh) s₂ s₃ t u

variable [chk : PublicCheck S] in
/-- `workProver₃_forget_rounds` for the check of a `PublicCheck`: the same statement with
`Decoder.goodChk` in place of `Decoder.good`. `workProver₃_forget_rounds` is the case
`PublicCheck.pruned`. -/
theorem workProver₃_forget_rounds_chk (R : Rules₃) (st₁ st₂ st₃ : List (WStep Block))
    (hK : Kc.Reads E.frame) (hpos : Kc.EarlyPos) (hsq : SqueezePos E Kc ws₁ ws₂)
    (hq : 0 < G.queries₁) (hws₁ : ws₁.length = E.nh + E.np + (G.lanes₀ + 1))
    (hws₂ : ws₂.length = 2) (d₂ d₃ : List Block → Bool) {K₁ K₂ K₃ : ℕ}
    (sp : ProverTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128))
    (sh : Fin (ws₁ ++ ws₂ ++ ws₃).length → Fin k → Block) (s₂ : Fin ws₂.sum → Block)
    (s₃ : Fin ws₃.sum → Block) (t : Tapes₃ Block ws₁.sum ws₂.sum ws₃.sum)
    (u : Tapes₃ Block K₁ K₂ K₃) :
    forgetView (workGood st₁ st₂ st₃ ws₁.sum ws₂.sum ws₃.sum K₁ K₂ K₃ (romGood₃ h₁ h₂))
        (openViewOf (workProverChk₃ E Why D piv Src Cm M₀ Sat R paths₁ paths₂ ser serO Kc ws₁ ws₂
          ws₃ st₁ st₂ st₃ x w)
          (weaveRules st₁ st₂ st₃ (sqRulesChk₃ E Why D piv Src Cm M₀ Sat ws₁ ws₂ ws₃ x w d₂ d₃)
            K₁ K₂ K₃) ((sp, sh), s₂, s₃) (mergeTapes₃ st₁ st₂ st₃ t u)) =
      ((forgetView (romGood₃ h₁ h₂) ((𝔙 hK)
          ((𝔖ₖ).rounds (sp, sh) [] (List.ofFn t.1))
          ((𝔖ₖ).rounds (sp, sh) (List.ofFn t.1) (List.ofFn (mixAt (cutLen d₂ t.2.1) t.2.1 s₂)))
          ((𝔖ₖ).rounds (sp, sh) (List.ofFn t.1 ++ List.ofFn (mixAt (cutLen d₂ t.2.1) t.2.1 s₂))
            (List.ofFn (mixAt (cutLen d₃ t.2.2) t.2.2 s₃)))
          ((𝔖ₖ).last (sp, sh) (List.ofFn t.1 ++ List.ofFn (mixAt (cutLen d₂ t.2.1) t.2.1 s₂) ++
            List.ofFn (mixAt (cutLen d₃ t.2.2) t.2.2 s₃))))).map (compressView d₂ d₃)).bind
        (weaveView st₁ st₂ st₃ ws₁.sum ws₂.sum ws₃.sum
          (List.ofFn u.1, List.ofFn u.2.1, List.ofFn u.2.2)) := by
  have key := workProverAt₃_forget_rounds_chk E Why D piv Src Cm M₀ Sat paths₁ paths₂ ser serO ws₁
    ws₂ ws₃ x w R st₁ st₂ st₃ (gateAt st₁) (gateAt st₂) (gateAt st₃) (gateAt_laws st₁)
    (gateAt_laws st₂) (gateAt_laws st₃) hK hpos hsq hq hws₁ hws₂ d₂ d₃ (K₁ := K₁) (K₂ := K₂)
    (K₃ := K₃) sp sh s₂ s₃ t u
  rwa [workGoodAt_gateAt, workProverChkAt₃_gateAt, openViewOf_weaveRulesAt_gateAt,
    weaveViewAt_gateAt] at key

/-- **The view of the hashed Recovery prover with searches, read from the rounds of its
squeezes**, on every value of the randomness. It is `workLoopProver₃_forget_view` for the game
of the squeezes `𝔖` of `wideLayout`, with the conditions of its three layers proved here:
`hgood` from `romLayout_halt_eq_false` (a passing response has no flag), `hrow` from
`sqRows_of_good`. Conditional on `hK`, `hpos`, `hsq`, `hq`, `hws₁` and `hws₂` of
`fullProver₃_forget_close`. -/
theorem workProver₃_forget_rounds (R : Rules₃) (st₁ st₂ st₃ : List (WStep Block))
    (hK : Kc.Reads E.frame) (hpos : Kc.EarlyPos) (hsq : SqueezePos E Kc ws₁ ws₂)
    (hq : 0 < G.queries₁) (hws₁ : ws₁.length = E.nh + E.np + (G.lanes₀ + 1))
    (hws₂ : ws₂.length = 2) (d₂ d₃ : List Block → Bool) {K₁ K₂ K₃ : ℕ}
    (sp : ProverTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128))
    (sh : Fin (ws₁ ++ ws₂ ++ ws₃).length → Fin k → Block) (s₂ : Fin ws₂.sum → Block)
    (s₃ : Fin ws₃.sum → Block) (t : Tapes₃ Block ws₁.sum ws₂.sum ws₃.sum)
    (u : Tapes₃ Block K₁ K₂ K₃) :
    forgetView (workGood st₁ st₂ st₃ ws₁.sum ws₂.sum ws₃.sum K₁ K₂ K₃ (romGood₃ h₁ h₂))
        (openViewOf (workProver₃ E Why D piv Src Cm M₀ Sat R paths₁ paths₂ ser serO Kc ws₁ ws₂
          ws₃ st₁ st₂ st₃ x w)
          (weaveRules st₁ st₂ st₃ (sqRules₃ E Why D piv Src Cm M₀ Sat ws₁ ws₂ ws₃ x w d₂ d₃)
            K₁ K₂ K₃) ((sp, sh), s₂, s₃) (mergeTapes₃ st₁ st₂ st₃ t u)) =
      ((forgetView (romGood₃ h₁ h₂) ((𝔙 hK)
          ((𝔖).rounds (sp, sh) [] (List.ofFn t.1))
          ((𝔖).rounds (sp, sh) (List.ofFn t.1) (List.ofFn (mixAt (cutLen d₂ t.2.1) t.2.1 s₂)))
          ((𝔖).rounds (sp, sh) (List.ofFn t.1 ++ List.ofFn (mixAt (cutLen d₂ t.2.1) t.2.1 s₂))
            (List.ofFn (mixAt (cutLen d₃ t.2.2) t.2.2 s₃)))
          ((𝔖).last (sp, sh) (List.ofFn t.1 ++ List.ofFn (mixAt (cutLen d₂ t.2.1) t.2.1 s₂) ++
            List.ofFn (mixAt (cutLen d₃ t.2.2) t.2.2 s₃))))).map (compressView d₂ d₃)).bind
        (weaveView st₁ st₂ st₃ ws₁.sum ws₂.sum ws₃.sum
          (List.ofFn u.1, List.ofFn u.2.1, List.ofFn u.2.2)) :=
  workProver₃_forget_rounds_chk (chk := PublicCheck.pruned S) E Why D piv Src Cm M₀ Sat paths₁
    paths₂ ser serO ws₁ ws₂ ws₃ x w R st₁ st₂ st₃ hK hpos hsq hq hws₁ hws₂ d₂ d₃ sp sh s₂ s₃ t u

variable [chk : PublicCheck S] in
/-- **The view of the hashed Recovery prover with searches that sends at any due rounds is
read from its view in rounds**, on every value of the randomness, for the check of any
`PublicCheck`: `workProver₃_forget_view_chk` for `workProverChkAt₃`, `weaveRulesAt` and
`weaveViewAt`, at rounds with the laws `DueLaws`. -/
theorem workProverAt₃_forget_view_chk (R : Rules₃) (st₁ st₂ st₃ : List (WStep Block))
    (due₁ due₂ due₃ : List Block → Bool) (hD₁ : DueLaws st₁ due₁)
    (hD₂ : DueLaws st₂ due₂) (hD₃ : DueLaws st₃ due₃)
    (hK : Kc.Reads E.frame) (hpos : Kc.EarlyPos) (hsq : SqueezePos E Kc ws₁ ws₂)
    (hq : 0 < G.queries₁) (hk : ∀ w ∈ ws₁ ++ ws₂ ++ ws₃, w ≤ k)
    (hws₁ : ws₁.length = E.nh + E.np + (G.lanes₀ + 1)) (hws₂ : ws₂.length = 2)
    (d₂ d₃ : List Block → Bool) {K₁ K₂ K₃ : ℕ}
    (sp : ProverTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128))
    (sh : Fin (ws₁ ++ ws₂ ++ ws₃).length → Fin k → Block) (s₂ : Fin ws₂.sum → Block)
    (s₃ : Fin ws₃.sum → Block) (t : Tapes₃ Block ws₁.sum ws₂.sum ws₃.sum)
    (u : Tapes₃ Block K₁ K₂ K₃) :
    forgetView (workGoodAt due₁ due₂ due₃ st₁ st₂ st₃ ws₁.sum ws₂.sum ws₃.sum K₁ K₂ K₃ (romGood₃ h₁
        h₂))
        (openViewOf (workProverChkAt₃ E Why D piv Src Cm M₀ Sat R paths₁ paths₂ ser serO Kc ws₁ ws₂
          ws₃ st₁ st₂ st₃ due₁ due₂ due₃ x w)
          (weaveRulesAt due₁ due₂ due₃ st₁ st₂ st₃ (sqRulesChk₃ E Why D piv Src Cm M₀ Sat ws₁ ws₂
              ws₃ x w d₂ d₃)
            K₁ K₂ K₃) ((sp, sh), s₂, s₃) (mergeTapes₃ st₁ st₂ st₃ t u)) =
      ((forgetView (romGood₃ h₁ h₂) (stageView (𝔙 hK) ws₁.sum ws₂.sum
          (Rounds.splitView ((wideLayoutChk E Why D piv Src Cm M₀ Sat).halt x) (ws₁ ++ ws₂ ++ ws₃)
            (((wideLayoutChk E Why D piv Src Cm M₀ Sat).prover x w).view sp
              (workChallenges ws₁ ws₂ ws₃ d₂ d₃ sh s₂ s₃ t))))).map
          (compressView d₂ d₃)).bind
        (weaveViewAt due₁ due₂ due₃ st₁ st₂ st₃ ws₁.sum ws₂.sum ws₃.sum
          (List.ofFn u.1, List.ofFn u.2.1, List.ofFn u.2.2)) := by
  refine (workProverAt₃_forget_rounds_chk E Why D piv Src Cm M₀ Sat paths₁ paths₂ ser serO ws₁ ws₂
    ws₃ x w R st₁ st₂ st₃ due₁ due₂ due₃ hD₁ hD₂ hD₃ hK hpos hsq hq hws₁ hws₂ d₂ d₃ sp sh s₂ s₃ t
        u).trans ?_
  have hlen : (ws₁ ++ ws₂ ++ ws₃).sum = (List.ofFn t.1 ++
      List.ofFn (mixAt (cutLen d₂ t.2.1) t.2.1 s₂) ++
      List.ofFn (mixAt (cutLen d₃ t.2.2) t.2.2 s₃)).length := by
    simp only [List.sum_append, List.length_append, List.length_ofFn]
  rw [← stageView_view_append 𝔖ₖ (𝔙 hK) (sp, sh) (List.ofFn t.1)
    (List.ofFn (mixAt (cutLen d₂ t.2.1) t.2.1 s₂)) (List.ofFn (mixAt (cutLen d₃ t.2.2) t.2.2 s₃)),
    List.length_ofFn, List.length_ofFn,
    Rounds.Prover.squeeze_view _ _ (ws₁ ++ ws₂ ++ ws₃) hk sp sh _ hlen]
  rfl

variable [chk : PublicCheck S] in
/-- `workProver₃_forget_view` for the check of a `PublicCheck`: the same statement with
`Decoder.goodChk` in place of `Decoder.good`. `workProver₃_forget_view` is the case
`PublicCheck.pruned`. -/
theorem workProver₃_forget_view_chk (R : Rules₃) (st₁ st₂ st₃ : List (WStep Block))
    (hK : Kc.Reads E.frame) (hpos : Kc.EarlyPos) (hsq : SqueezePos E Kc ws₁ ws₂)
    (hq : 0 < G.queries₁) (hk : ∀ w ∈ ws₁ ++ ws₂ ++ ws₃, w ≤ k)
    (hws₁ : ws₁.length = E.nh + E.np + (G.lanes₀ + 1)) (hws₂ : ws₂.length = 2)
    (d₂ d₃ : List Block → Bool) {K₁ K₂ K₃ : ℕ}
    (sp : ProverTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128))
    (sh : Fin (ws₁ ++ ws₂ ++ ws₃).length → Fin k → Block) (s₂ : Fin ws₂.sum → Block)
    (s₃ : Fin ws₃.sum → Block) (t : Tapes₃ Block ws₁.sum ws₂.sum ws₃.sum)
    (u : Tapes₃ Block K₁ K₂ K₃) :
    forgetView (workGood st₁ st₂ st₃ ws₁.sum ws₂.sum ws₃.sum K₁ K₂ K₃ (romGood₃ h₁ h₂))
        (openViewOf (workProverChk₃ E Why D piv Src Cm M₀ Sat R paths₁ paths₂ ser serO Kc ws₁ ws₂
          ws₃ st₁ st₂ st₃ x w)
          (weaveRules st₁ st₂ st₃ (sqRulesChk₃ E Why D piv Src Cm M₀ Sat ws₁ ws₂ ws₃ x w d₂ d₃)
            K₁ K₂ K₃) ((sp, sh), s₂, s₃) (mergeTapes₃ st₁ st₂ st₃ t u)) =
      ((forgetView (romGood₃ h₁ h₂) (stageView (𝔙 hK) ws₁.sum ws₂.sum
          (Rounds.splitView ((wideLayoutChk E Why D piv Src Cm M₀ Sat).halt x) (ws₁ ++ ws₂ ++ ws₃)
            (((wideLayoutChk E Why D piv Src Cm M₀ Sat).prover x w).view sp
              (workChallenges ws₁ ws₂ ws₃ d₂ d₃ sh s₂ s₃ t))))).map
          (compressView d₂ d₃)).bind
        (weaveView st₁ st₂ st₃ ws₁.sum ws₂.sum ws₃.sum
          (List.ofFn u.1, List.ofFn u.2.1, List.ofFn u.2.2)) := by
  have key := workProverAt₃_forget_view_chk E Why D piv Src Cm M₀ Sat paths₁ paths₂ ser serO ws₁
    ws₂ ws₃ x w R st₁ st₂ st₃ (gateAt st₁) (gateAt st₂) (gateAt st₃) (gateAt_laws st₁)
    (gateAt_laws st₂) (gateAt_laws st₃) hK hpos hsq hq hk hws₁ hws₂ d₂ d₃ (K₁ := K₁) (K₂ := K₂)
    (K₃ := K₃) sp sh s₂ s₃ t u
  rwa [workGoodAt_gateAt, workProverChkAt₃_gateAt, openViewOf_weaveRulesAt_gateAt,
    weaveViewAt_gateAt] at key

/-- **The view of the hashed Recovery prover with searches is read from its view in rounds**, on
every value of the randomness. For the prover's tape and pads `sp`, the shadows `sh`, `s₂`,
`s₃`, the tapes `t` of the `coin` rounds and `u` of the other rounds of the searches: what
`forgetView` keeps of the view of `workProver₃` on the merged tapes is a function of the view of
the prover in rounds `(wideLayout …).prover` at the challenges `workChallenges … t`. The function
reads `u`, the stops and the shadows, and no pad. It is `workProver₃_forget_rounds` with the
view of the squeezes read from the view of the groups (`Rounds.Prover.squeeze_view`). Conditional on
`hK`, `hpos`, `hsq`, `hq`, `hk`, `hws₁` and `hws₂` of `fullProver₃_forget_close`. -/
theorem workProver₃_forget_view (R : Rules₃) (st₁ st₂ st₃ : List (WStep Block))
    (hK : Kc.Reads E.frame) (hpos : Kc.EarlyPos) (hsq : SqueezePos E Kc ws₁ ws₂)
    (hq : 0 < G.queries₁) (hk : ∀ w ∈ ws₁ ++ ws₂ ++ ws₃, w ≤ k)
    (hws₁ : ws₁.length = E.nh + E.np + (G.lanes₀ + 1)) (hws₂ : ws₂.length = 2)
    (d₂ d₃ : List Block → Bool) {K₁ K₂ K₃ : ℕ}
    (sp : ProverTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128))
    (sh : Fin (ws₁ ++ ws₂ ++ ws₃).length → Fin k → Block) (s₂ : Fin ws₂.sum → Block)
    (s₃ : Fin ws₃.sum → Block) (t : Tapes₃ Block ws₁.sum ws₂.sum ws₃.sum)
    (u : Tapes₃ Block K₁ K₂ K₃) :
    forgetView (workGood st₁ st₂ st₃ ws₁.sum ws₂.sum ws₃.sum K₁ K₂ K₃ (romGood₃ h₁ h₂))
        (openViewOf (workProver₃ E Why D piv Src Cm M₀ Sat R paths₁ paths₂ ser serO Kc ws₁ ws₂
          ws₃ st₁ st₂ st₃ x w)
          (weaveRules st₁ st₂ st₃ (sqRules₃ E Why D piv Src Cm M₀ Sat ws₁ ws₂ ws₃ x w d₂ d₃)
            K₁ K₂ K₃) ((sp, sh), s₂, s₃) (mergeTapes₃ st₁ st₂ st₃ t u)) =
      ((forgetView (romGood₃ h₁ h₂) (stageView (𝔙 hK) ws₁.sum ws₂.sum
          (Rounds.splitView ((wideLayout E Why D piv Src Cm M₀ Sat).halt x) (ws₁ ++ ws₂ ++ ws₃)
            (((wideLayout E Why D piv Src Cm M₀ Sat).prover x w).view sp
              (workChallenges ws₁ ws₂ ws₃ d₂ d₃ sh s₂ s₃ t))))).map
          (compressView d₂ d₃)).bind
        (weaveView st₁ st₂ st₃ ws₁.sum ws₂.sum ws₃.sum
          (List.ofFn u.1, List.ofFn u.2.1, List.ofFn u.2.2)) :=
  workProver₃_forget_view_chk (chk := PublicCheck.pruned S) E Why D piv Src Cm M₀ Sat paths₁ paths₂
    ser serO ws₁ ws₂ ws₃ x w R st₁ st₂ st₃ hK hpos hsq hq hk hws₁ hws₂ d₂ d₃ sp sh s₂ s₃ t u

variable [chk : PublicCheck S] in
/-- **The positions of the first opening of a passing view of the hashed Recovery prover with
searches that sends at any due rounds**, for the check of any `PublicCheck`:
`workProver₃_opened₁_chk` for `workProverChkAt₃`, `weaveRulesAt` and `workGoodAt`, at rounds
with the laws `DueLaws`. -/
theorem workProverAt₃_opened₁_chk (R : Rules₃) (st₁ st₂ st₃ : List (WStep Block))
    (due₁ due₂ due₃ : List Block → Bool) (hD₁ : DueLaws st₁ due₁)
    (hD₂ : DueLaws st₂ due₂) (hD₃ : DueLaws st₃ due₃)
    (hK : Kc.Reads E.frame) (hpos : Kc.EarlyPos) (hsq : SqueezePos E Kc ws₁ ws₂)
    (hq : 0 < G.queries₁) (hws₁ : ws₁.length = E.nh + E.np + (G.lanes₀ + 1))
    (hws₂ : ws₂.length = 2) (d₂ d₃ : List Block → Bool) {K₁ K₂ K₃ : ℕ}
    (sp : ProverTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128))
    (sh : Fin (ws₁ ++ ws₂ ++ ws₃).length → Fin k → Block) (s₂ : Fin ws₂.sum → Block)
    (s₃ : Fin ws₃.sum → Block) (t : Tapes₃ Block ws₁.sum ws₂.sum ws₃.sum)
    (u : Tapes₃ Block K₁ K₂ K₃) (v : Blake2sView₃ h₁ h₂)
    (hv : forgetView (workGoodAt due₁ due₂ due₃ st₁ st₂ st₃ ws₁.sum ws₂.sum ws₃.sum K₁ K₂ K₃
        (romGood₃ h₁ h₂))
        (openViewOf (workProverChkAt₃ E Why D piv Src Cm M₀ Sat R paths₁ paths₂ ser serO Kc ws₁ ws₂
          ws₃ st₁ st₂ st₃ due₁ due₂ due₃ x w)
          (weaveRulesAt due₁ due₂ due₃ st₁ st₂ st₃ (sqRulesChk₃ E Why D piv Src Cm M₀ Sat ws₁ ws₂
              ws₃ x w d₂ d₃)
            K₁ K₂ K₃) ((sp, sh), s₂, s₃) (mergeTapes₃ st₁ st₂ st₃ t u)) = some v) :
    v.opened₁ = wideOpened₁ E Kc x (Rounds.regroup (ws₁ ++ ws₂)
      (List.replicate (ws₁ ++ ws₂).length default)
      (List.ofFn t.1 ++ List.ofFn (mixAt (cutLen d₂ t.2.1) t.2.1 s₂))) := by
  rw [workProverAt₃_forget_rounds_chk E Why D piv Src Cm M₀ Sat paths₁ paths₂ ser serO ws₁ ws₂
    ws₃ x w R st₁ st₂ st₃ due₁ due₂ due₃ hD₁ hD₂ hD₃ hK hpos hsq hq hws₁ hws₂ d₂ d₃ sp sh s₂ s₃ t
        u] at hv
  obtain ⟨v₁, hv₁, hv⟩ := Option.bind_eq_some_iff.mp hv
  obtain ⟨v₀, hv₀, rfl⟩ := Option.map_eq_some_iff.mp hv₁
  unfold forgetView at hv₀
  split_ifs at hv₀
  obtain rfl := Option.some.inj hv₀
  unfold weaveViewAt at hv
  split_ifs at hv
  obtain rfl := Option.some.inj hv
  change sqOpened₁ E Kc ws₁ ws₂ x _ _ = _
  unfold sqOpened₁
  rw [List.map_append, Rounds.Prover.map_snd_rounds, Rounds.Prover.map_snd_rounds]

variable [chk : PublicCheck S] in
/-- `workProver₃_opened₁` for the check of a `PublicCheck`: the same statement with
`Decoder.goodChk` in place of `Decoder.good`. `workProver₃_opened₁` is the case
`PublicCheck.pruned`. -/
theorem workProver₃_opened₁_chk (R : Rules₃) (st₁ st₂ st₃ : List (WStep Block))
    (hK : Kc.Reads E.frame) (hpos : Kc.EarlyPos) (hsq : SqueezePos E Kc ws₁ ws₂)
    (hq : 0 < G.queries₁) (hws₁ : ws₁.length = E.nh + E.np + (G.lanes₀ + 1))
    (hws₂ : ws₂.length = 2) (d₂ d₃ : List Block → Bool) {K₁ K₂ K₃ : ℕ}
    (sp : ProverTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128))
    (sh : Fin (ws₁ ++ ws₂ ++ ws₃).length → Fin k → Block) (s₂ : Fin ws₂.sum → Block)
    (s₃ : Fin ws₃.sum → Block) (t : Tapes₃ Block ws₁.sum ws₂.sum ws₃.sum)
    (u : Tapes₃ Block K₁ K₂ K₃) (v : Blake2sView₃ h₁ h₂)
    (hv : forgetView (workGood st₁ st₂ st₃ ws₁.sum ws₂.sum ws₃.sum K₁ K₂ K₃ (romGood₃ h₁ h₂))
        (openViewOf (workProverChk₃ E Why D piv Src Cm M₀ Sat R paths₁ paths₂ ser serO Kc ws₁ ws₂
          ws₃ st₁ st₂ st₃ x w)
          (weaveRules st₁ st₂ st₃ (sqRulesChk₃ E Why D piv Src Cm M₀ Sat ws₁ ws₂ ws₃ x w d₂ d₃)
            K₁ K₂ K₃) ((sp, sh), s₂, s₃) (mergeTapes₃ st₁ st₂ st₃ t u)) = some v) :
    v.opened₁ = wideOpened₁ E Kc x (Rounds.regroup (ws₁ ++ ws₂)
      (List.replicate (ws₁ ++ ws₂).length default)
      (List.ofFn t.1 ++ List.ofFn (mixAt (cutLen d₂ t.2.1) t.2.1 s₂))) := by
  have key := workProverAt₃_opened₁_chk E Why D piv Src Cm M₀ Sat paths₁ paths₂ ser serO ws₁ ws₂
    ws₃ x w R st₁ st₂ st₃ (gateAt st₁) (gateAt st₂) (gateAt st₃) (gateAt_laws st₁)
    (gateAt_laws st₂) (gateAt_laws st₃) hK hpos hsq hq hws₁ hws₂ d₂ d₃ (K₁ := K₁) (K₂ := K₂)
    (K₃ := K₃) sp sh s₂ s₃ t u v
  rw [workGoodAt_gateAt, workProverChkAt₃_gateAt, openViewOf_weaveRulesAt_gateAt] at key
  exact key hv

/-- **The positions of the first opening of a passing view of the hashed Recovery prover** are
those of level 0 at the wide challenges of the first two stages: `sqOpened₁` of the rounds of
the squeezes, which is `wideOpened₁` at `regroup` of the blocks of the first two stages with
default shadows. The searches, the cut of the loops and the forgetting keep the positions.
Conditional on the hypotheses of `workProver₃_forget_rounds`. -/
theorem workProver₃_opened₁ (R : Rules₃) (st₁ st₂ st₃ : List (WStep Block))
    (hK : Kc.Reads E.frame) (hpos : Kc.EarlyPos) (hsq : SqueezePos E Kc ws₁ ws₂)
    (hq : 0 < G.queries₁) (hws₁ : ws₁.length = E.nh + E.np + (G.lanes₀ + 1))
    (hws₂ : ws₂.length = 2) (d₂ d₃ : List Block → Bool) {K₁ K₂ K₃ : ℕ}
    (sp : ProverTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128))
    (sh : Fin (ws₁ ++ ws₂ ++ ws₃).length → Fin k → Block) (s₂ : Fin ws₂.sum → Block)
    (s₃ : Fin ws₃.sum → Block) (t : Tapes₃ Block ws₁.sum ws₂.sum ws₃.sum)
    (u : Tapes₃ Block K₁ K₂ K₃) (v : Blake2sView₃ h₁ h₂)
    (hv : forgetView (workGood st₁ st₂ st₃ ws₁.sum ws₂.sum ws₃.sum K₁ K₂ K₃ (romGood₃ h₁ h₂))
        (openViewOf (workProver₃ E Why D piv Src Cm M₀ Sat R paths₁ paths₂ ser serO Kc ws₁ ws₂
          ws₃ st₁ st₂ st₃ x w)
          (weaveRules st₁ st₂ st₃ (sqRules₃ E Why D piv Src Cm M₀ Sat ws₁ ws₂ ws₃ x w d₂ d₃)
            K₁ K₂ K₃) ((sp, sh), s₂, s₃) (mergeTapes₃ st₁ st₂ st₃ t u)) = some v) :
    v.opened₁ = wideOpened₁ E Kc x (Rounds.regroup (ws₁ ++ ws₂)
      (List.replicate (ws₁ ++ ws₂).length default)
      (List.ofFn t.1 ++ List.ofFn (mixAt (cutLen d₂ t.2.1) t.2.1 s₂))) :=
  workProver₃_opened₁_chk (chk := PublicCheck.pruned S) E Why D piv Src Cm M₀ Sat paths₁ paths₂ ser
    serO ws₁ ws₂ ws₃ x w R st₁ st₂ st₃ hK hpos hsq hq hws₁ hws₂ d₂ d₃ sp sh s₂ s₃ t u v hv

end Work

end Recovery

end PQZcash.Hinoki.ZK
