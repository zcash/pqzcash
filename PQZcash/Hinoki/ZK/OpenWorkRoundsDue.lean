module

public import PQZcash.Hinoki.ZK.OpenWorkRounds
public import PQZcash.Hinoki.ZK.SearchTapeDue

@[expose] public section

/-!
# The interactive statement with searches, for any round at which the prover sends

`OpenWorkRounds.lean` proves the interactive statement of a prover with searches from that of
the prover without them, for a prover that sends its message at the gate of a `coin` step. This
file proves it for a prover that sends at any rounds `due₁`, `due₂`, `due₃` of its three stages
that obey `DueLaws` (`SearchTapeDue.lean`). With `firstAt`, the round after every block of the
game, the message is sent before a search that precedes the next block of the game: the order
of the Rust, which absorbs a message, then searches, then samples.

## Definitions

`workMsgAt`, `weaveMsgsAt`, `weaveProverAt₃`, `weaveRulesAt`, `weaveOfAt`, `weaveViewAt`,
`weaveSimAt` and `workGoodAt` are the definitions of `OpenWorkRounds.lean` without the suffix,
with `due` for the gate of a `coin` step, `stopWithAt` for `stopWith`, `stageOkAt` for `stageOk`
and `weaveAt` for `weave`.

The message that a prover with searches sends at a due round is the message of the prover
without searches before the next block of the game, and its message at every other round is
empty. With `firstAt` one round is due between two blocks of the game, so the view holds each
message of the prover without searches once. A framer (`Framer`, `OpenWorkLayout.lean`) says
what the transcript absorbs of it.

## Results

* `weaveProverAt₃_view`: the view of the prover with searches is woven from the view of the
  prover without them, for blocks after which no message is pending.
* `hint_weaveAt`: the interactive statement with searches from the one without, with the same
  error.
* `workMsgAt_gateAt`, `weaveProverAt₃_gateAt`, `weaveRulesAt_gateAt`, `weaveOfAt_gateAt`,
  `weaveViewAt_gateAt`, `workGoodAt_gateAt`: at the gates these are the definitions of
  `OpenWorkRounds.lean`.

## What is not claimed

The theorems here are about the model of a prover with searches. That the prover of the Rust
sends and stops at the rounds `firstAt` of a schedule is not proved here.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp PQZcash.Fields CompPoly
open MeasureTheory
open scoped ENNReal

/-! ## The messages of a stage with searches -/

section Messages

/-- The message of a round of a stage with searches that sends at the rounds `due`: the message
`msg` of the prover without searches at the blocks of the `coin` rounds so far, at a due round,
and the empty message at the other rounds. -/
def workMsgAt (due : List Block → Bool) (steps : List (WStep Block))
    (msg : List Block → List UInt8) (bs : List Block) : List UInt8 :=
  if due bs then msg (coinsOf steps bs) else []

/-- A message of a stage with searches is shorter than `2 ^ 64` bytes when every message `msg`
of the prover without searches is: it is one of those messages or empty. -/
theorem length_workMsgAt_lt {due : List Block → Bool} {steps : List (WStep Block)}
    {msg : List Block → List UInt8} (h : ∀ c, (msg c).length < 2 ^ 64) (bs : List Block) :
    (workMsgAt due steps msg bs).length < 2 ^ 64 := by
  unfold workMsgAt
  split_ifs
  · exact h _
  · simp

/-- The messages of a stage with searches on the blocks `bs`, from the messages `ms` of its
`coin` rounds in order. -/
def weaveMsgsAt (due : List Block → Bool) (steps : List (WStep Block))
    (ms : List (List UInt8)) (bs : List Block) : List (List UInt8) :=
  msgsFrom (workMsgAt due steps fun c => ms.getD c.length []) [] bs

/-- The messages of a prover with searches are woven from the messages of the prover without
searches on the blocks of the `coin` rounds, if no message is pending after the blocks: a
message that was sent and whose block of the game was not read is a message that the prover
without searches has not sent. -/
theorem msgsFrom_workMsgAt (due : List Block → Bool) (steps : List (WStep Block))
    (msg : List Block → List UInt8) (bs : List Block) (hp : pendOf due steps bs = false) :
    msgsFrom (workMsgAt due steps msg) [] bs =
      weaveMsgsAt due steps (msgsFrom msg [] (coinsOf steps bs)) bs := by
  refine msgsFrom_congr bs [] fun i hi => ?_
  simp only [List.nil_append, workMsgAt]
  by_cases hc : due (bs.take i) = true
  · simp only [hc, ↓reduceIte]
    have hlen := coinsOf_take_lt_of_pendOf hp hi hc
    rw [getD_msgsFrom msg _ [] hlen, List.nil_append]
    congr 1
    obtain ⟨t, ht⟩ := coinsOf_take_prefix steps bs i
    rw [← ht, List.take_left' rfl]
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]

/-- At the gates, `workMsgAt` is `workMsg`. -/
theorem workMsgAt_gateAt (steps : List (WStep Block)) (msg : List Block → List UInt8) :
    workMsgAt (gateAt steps) steps msg = workMsg steps msg :=
  rfl

end Messages

/-! ## The prover, the rules and the simulator -/

section Weave

variable {h₁ h₂ : ℕ} {Ω : Type} (due₁ due₂ due₃ : List Block → Bool)
  (st₁ st₂ st₃ : List (WStep Block)) (R R₀ : Rules₃)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
  (rows₁ : Ω → Fin (2 ^ h₁) → List F128) (rows₂ : Ω → List Block → Fin (2 ^ h₂) → List F128)
  (msg₁ : Ω → List Block → List UInt8) (msg₂ : Ω → List Block → List Block → List UInt8)
  (msg₃ : Ω → List Block → List Block → List Block → List UInt8)
  (opened₁ : Ω → List Block → List Block → Finset (Fin (2 ^ h₁ + 2 ^ h₂)))
  (opened : Ω → List Block → List Block → List Block → Finset (Fin (2 ^ h₁ + 2 ^ h₂)))

/-- The prover with searches that sends at the rounds `due₁`, `due₂`, `due₃` of its stages, in
the format of the rules `R`: `rulesProver₃` whose columns, messages and positions are those of
the prover without searches at the blocks of the `coin` rounds. At a due round it sends the
message of the prover without searches before the next block of the game, and its message at
the other rounds is empty. With `firstAt` the message is sent at the round after the block of
the game before, which is the first round of a search if a search precedes the next block. -/
def weaveProverAt₃ : FSProver₃ (blake2sLayoutFormat₃ (R.layout h₁ h₂) paths₁ paths₂) Ω :=
  rulesProver₃ R h₁ h₂ paths₁ paths₂ rows₁ (fun ω b₁ => rows₂ ω (coinsOf st₁ b₁))
    (fun ω => workMsgAt due₁ st₁ (msg₁ ω))
    (fun ω b₁ => workMsgAt due₂ st₂ (msg₂ ω (coinsOf st₁ b₁)))
    (fun ω b₁ b₂ => workMsgAt due₃ st₃ (msg₃ ω (coinsOf st₁ b₁) (coinsOf st₂ b₂)))
    (fun ω b₁ b₂ => opened₁ ω (coinsOf st₁ b₁) (coinsOf st₂ b₂))
    (fun ω b₁ b₂ b₃ => opened ω (coinsOf st₁ b₁) (coinsOf st₂ b₂) (coinsOf st₃ b₃))

/-- The stop rules of the prover with searches that sends at the rounds `due₁`, `due₂`, `due₃`,
over the stop rules `S` of the prover without searches, with `K₁`, `K₂` and `K₃` blocks for the
searches of the stages. A stage stops by `stopWithAt`: it reads the stop rule of `S` at its due
rounds. The attempt goes on after a stage that ended in order if `S` goes on. The third
stage does not run after a second stage with a search at its cap or open. -/
def weaveRulesAt (S : OpenRules Ω Block) (K₁ K₂ K₃ : ℕ) : OpenRules Ω Block where
  N₁ := S.N₁ + K₁
  N₂ := S.N₂ + K₂
  N₃ := S.N₃ + K₃
  stop₁ ω bs := stopWithAt due₁ st₁ S.N₁ K₁ (S.stop₁ ω) bs
  go₁ ω b₁ := stageOkAt due₁ st₁ S.N₁ K₁ b₁ && S.go₁ ω (coinsOf st₁ b₁)
  stop₂ ω b₁ bs := stopWithAt due₂ st₂ S.N₂ K₂ (S.stop₂ ω (coinsOf st₁ b₁)) bs
  go₂ ω b₁ b₂ := stageOkAt due₂ st₂ S.N₂ K₂ b₂ && S.go₂ ω (coinsOf st₁ b₁) (coinsOf st₂ b₂)
  stop₃ ω b₁ b₂ bs :=
    (wrun st₂ b₂).dead || (wrun st₂ b₂).search.isSome ||
      stopWithAt due₃ st₃ S.N₃ K₃ (S.stop₃ ω (coinsOf st₁ b₁) (coinsOf st₂ b₂)) bs

/-- A view without searches woven with the blocks `b₁`, `b₂`, `b₃` of three stages with
searches: the blocks are those given, the messages are woven from the messages of the view,
and the positions and columns are those of the view. -/
def weaveOfAt (v : Blake2sView₃ h₁ h₂) (b₁ b₂ b₃ : List Block) : Blake2sView₃ h₁ h₂ :=
  { msgs₁ := weaveMsgsAt due₁ st₁ v.msgs₁ b₁
    coins₁ := b₁
    msgs₂ := weaveMsgsAt due₂ st₂ v.msgs₂ b₂
    coins₂ := b₂
    opened := v.opened
    rows := v.rows
    opened₁ := v.opened₁
    rows₁ := v.rows₁
    msgs₃ := weaveMsgsAt due₃ st₃ v.msgs₃ b₃
    coins₃ := b₃ }

/-- **The simulator of the searches.** From a view `v` without searches and the tapes `u` for
the searches of the three stages: the blocks of each stage are `weaveAt` of the blocks of `v`
and the tape, and the view is `weaveOfAt`. No view if a stage did not end in order. It reads the
schedules, the view and the tapes only. -/
def weaveViewAt (n₁ n₂ n₃ : ℕ) (u : List Block × List Block × List Block)
    (v : Blake2sView₃ h₁ h₂) : Option (Blake2sView₃ h₁ h₂) :=
  if stageOkAt due₁ st₁ n₁ u.1.length (weaveAt due₁ st₁ v.coins₁ u.1) &&
      stageOkAt due₂ st₂ n₂ u.2.1.length (weaveAt due₂ st₂ v.coins₂ u.2.1) &&
      stageOkAt due₃ st₃ n₃ u.2.2.length (weaveAt due₃ st₃ v.coins₃ u.2.2) then
    some (weaveOfAt due₁ due₂ due₃ st₁ st₂ st₃ v (weaveAt due₁ st₁ v.coins₁ u.1)
      (weaveAt due₂ st₂ v.coins₂ u.2.1) (weaveAt due₃ st₃ v.coins₃ u.2.2))
  else none

/-- The simulator of one attempt with searches, as a function of its randomness: the
simulator `sim` of the attempt without searches, and `weaveViewAt` on three tapes. -/
def weaveSimAt {R' : Type} (n₁ n₂ n₃ : ℕ) {K₁ K₂ K₃ : ℕ} (sim : R' → Option (Blake2sView₃ h₁ h₂))
    (x : R' × Tapes₃ Block K₁ K₂ K₃) : Option (Blake2sView₃ h₁ h₂) :=
  (sim x.1).bind
    (weaveViewAt due₁ due₂ due₃ st₁ st₂ st₃ n₁ n₂ n₃
      (List.ofFn x.2.1, List.ofFn x.2.2.1, List.ofFn x.2.2.2))

/-- The public test of a view with searches: the three stages ended in order (`stageOkAt`: no
search at its cap, no step open and no message pending, and the stage at a due round or its
schedule complete), and `g` passes. `K₁`, `K₂` and `K₃` are the numbers of blocks of the stages that
are not blocks of the game. -/
def workGoodAt (n₁ n₂ n₃ K₁ K₂ K₃ : ℕ) (g : Blake2sView₃ h₁ h₂ → Bool)
    (v : Blake2sView₃ h₁ h₂) : Bool :=
  stageOkAt due₁ st₁ n₁ K₁ v.coins₁ && stageOkAt due₂ st₂ n₂ K₂ v.coins₂ &&
    stageOkAt due₃ st₃ n₃ K₃ v.coins₃ && g v

/-- **The view of the prover with searches is woven from the view of the prover without
them** on the blocks of the `coin` rounds, for blocks after which no message is pending (`pendOf`):
every message that the prover with searches sent is then a message of the view without
searches. -/
theorem weaveProverAt₃_view (ω : Ω) (b₁ b₂ b₃ : List Block) (i₁ : pendOf due₁ st₁ b₁ = false)
    (i₂ : pendOf due₂ st₂ b₂ = false) (i₃ : pendOf due₃ st₃ b₃ = false) :
    (weaveProverAt₃ due₁ due₂ due₃ st₁ st₂ st₃ R paths₁ paths₂ rows₁ rows₂ msg₁ msg₂ msg₃ opened₁
        opened).view ω b₁ b₂ b₃ =
      weaveOfAt due₁ due₂ due₃ st₁ st₂ st₃
        ((rulesProver₃ R₀ h₁ h₂ paths₁ paths₂ rows₁ rows₂ msg₁ msg₂ msg₃ opened₁ opened).view ω
          (coinsOf st₁ b₁) (coinsOf st₂ b₂) (coinsOf st₃ b₃)) b₁ b₂ b₃ :=
  Blake2sView₃.mk_congr (msgsFrom_workMsgAt due₁ st₁ _ b₁ i₁) rfl
    (msgsFrom_workMsgAt due₂ st₂ _ b₂ i₂) rfl (msgsFrom_workMsgAt due₃ st₃ _ b₃ i₃) rfl rfl rfl

variable {due₁ due₂ due₃ st₁ st₂ st₃}

/-- What is kept of a view with searches on woven blocks. `V₀` is the view without searches
as a function of the blocks of its stages, and `V` the view with searches: its blocks are
those given (`hcoinsV`), and it is woven from `V₀` at the blocks of the `coin` rounds if no
stage has a message pending (`hV`). Let `W₁` be woven from `c₁`, `W₂` from `c₂` if the
first stage read all of `c₁`, and `W₃` from `c₃` if also the second ended in order. Then
`forgetView` keeps of `V W₁ W₂ W₃` what `weaveViewAt` gives on what is kept of `V₀ c₁ c₂ c₃`. -/
theorem forget_weave_coreAt (hD₁ : DueLaws st₁ due₁) (hD₂ : DueLaws st₂ due₂)
    (hD₃ : DueLaws st₃ due₃) {good₀ g : Blake2sView₃ h₁ h₂ → Bool}
    (hg : ∀ v b₁ b₂ b₃, g (weaveOfAt due₁ due₂ due₃ st₁ st₂ st₃ v b₁ b₂ b₃) = good₀ v)
    (V₀ V : List Block → List Block → List Block → Blake2sView₃ h₁ h₂)
    (hV : ∀ b₁ b₂ b₃, pendOf due₁ st₁ b₁ = false → pendOf due₂ st₂ b₂ = false →
      pendOf due₃ st₃ b₃ = false → V b₁ b₂ b₃ =
        weaveOfAt due₁ due₂ due₃ st₁ st₂ st₃
          (V₀ (coinsOf st₁ b₁) (coinsOf st₂ b₂) (coinsOf st₃ b₃)) b₁ b₂ b₃)
    (hcoinsV : ∀ b₁ b₂ b₃, (V b₁ b₂ b₃).coins₁ = b₁ ∧ (V b₁ b₂ b₃).coins₂ = b₂ ∧
      (V b₁ b₂ b₃).coins₃ = b₃)
    (hcoins : ∀ c₁ c₂ c₃, (V₀ c₁ c₂ c₃).coins₁ = c₁ ∧ (V₀ c₁ c₂ c₃).coins₂ = c₂ ∧
      (V₀ c₁ c₂ c₃).coins₃ = c₃) {n₁ n₂ n₃ K₁ K₂ K₃ : ℕ}
    {c₁ c₂ c₃ W₁ W₂ W₃ u₁ u₂ u₃ : List Block} (hc₁ : c₁.length ≤ n₁) (hc₂ : c₂.length ≤ n₂)
    (hc₃ : c₃.length ≤ n₃) (hu₁ : u₁.length = K₁) (hu₂ : u₂.length = K₂)
    (hu₃ : u₃.length = K₃) (e₁ : W₁ = weaveAt due₁ st₁ c₁ u₁)
    (e₂ : coinsOf st₁ W₁ = c₁ → W₂ = weaveAt due₂ st₂ c₂ u₂)
    (e₃ : coinsOf st₁ W₁ = c₁ → stageOkAt due₂ st₂ n₂ K₂ W₂ = true → W₃ = weaveAt due₃ st₃ c₃ u₃) :
    forgetView (workGoodAt due₁ due₂ due₃ st₁ st₂ st₃ n₁ n₂ n₃ K₁ K₂ K₃ g) (V W₁ W₂ W₃) =
      (forgetView good₀ (V₀ c₁ c₂ c₃)).bind
        (weaveViewAt due₁ due₂ due₃ st₁ st₂ st₃ n₁ n₂ n₃ (u₁, u₂, u₃)) := by
  subst e₁ hu₁ hu₂ hu₃
  -- The test of a view with searches, by the view without them.
  have hW : ∀ b₁ b₂ b₃ : List Block,
      workGoodAt due₁ due₂ due₃ st₁ st₂ st₃ n₁ n₂ n₃ u₁.length u₂.length u₃.length g (V b₁ b₂ b₃) =
      (stageOkAt due₁ st₁ n₁ u₁.length b₁ && stageOkAt due₂ st₂ n₂ u₂.length b₂ &&
        stageOkAt due₃ st₃ n₃ u₃.length b₃ &&
        good₀ (V₀ (coinsOf st₁ b₁) (coinsOf st₂ b₂) (coinsOf st₃ b₃))) := by
    intro b₁ b₂ b₃
    obtain ⟨a₁, a₂, a₃⟩ := hcoinsV b₁ b₂ b₃
    simp only [workGoodAt, a₁, a₂, a₃]
    by_cases o₁ : stageOkAt due₁ st₁ n₁ u₁.length b₁ = true
    swap
    · simp [o₁]
    by_cases o₂ : stageOkAt due₂ st₂ n₂ u₂.length b₂ = true
    swap
    · simp [o₂]
    by_cases o₃ : stageOkAt due₃ st₃ n₃ u₃.length b₃ = true
    swap
    · simp [o₃]
    rw [hV b₁ b₂ b₃ (pendOf_of_stageOkAt o₁) (pendOf_of_stageOkAt o₂) (pendOf_of_stageOkAt o₃),
      hg _ b₁ b₂ b₃]
  -- The simulator on a view of the prover without searches.
  have hSim : weaveViewAt due₁ due₂ due₃ st₁ st₂ st₃ n₁ n₂ n₃ (u₁, u₂, u₃) (V₀ c₁ c₂ c₃) =
      if (stageOkAt due₁ st₁ n₁ u₁.length (weaveAt due₁ st₁ c₁ u₁) &&
          stageOkAt due₂ st₂ n₂ u₂.length (weaveAt due₂ st₂ c₂ u₂) &&
          stageOkAt due₃ st₃ n₃ u₃.length (weaveAt due₃ st₃ c₃ u₃)) = true then
        some (weaveOfAt due₁ due₂ due₃ st₁ st₂ st₃ (V₀ c₁ c₂ c₃) (weaveAt due₁ st₁ c₁ u₁)
          (weaveAt due₂ st₂ c₂ u₂) (weaveAt due₃ st₃ c₃ u₃))
      else none := by
    obtain ⟨a₁, a₂, a₃⟩ := hcoins c₁ c₂ c₃
    simp only [weaveViewAt, a₁, a₂, a₃]
  have hR : ∀ (v : Blake2sView₃ h₁ h₂) (f : Blake2sView₃ h₁ h₂ → Option (Blake2sView₃ h₁ h₂)),
      (forgetView good₀ v).bind f = if good₀ v = true then f v else none := by
    intro v f
    unfold forgetView
    split_ifs <;> rfl
  rw [hR, hSim]
  unfold forgetView
  rw [hW]
  by_cases o₁ : stageOkAt due₁ st₁ n₁ u₁.length (weaveAt due₁ st₁ c₁ u₁) = true
  swap
  · simp [o₁]
  have k₁ := coinsOf_weaveAt_of_stageOk hD₁ hc₁ le_rfl o₁
  obtain rfl := e₂ k₁
  by_cases o₂ : stageOkAt due₂ st₂ n₂ u₂.length (weaveAt due₂ st₂ c₂ u₂) = true
  swap
  · simp [o₂]
  have k₂ := coinsOf_weaveAt_of_stageOk hD₂ hc₂ le_rfl o₂
  obtain rfl := e₃ k₁ o₂
  by_cases o₃ : stageOkAt due₃ st₃ n₃ u₃.length (weaveAt due₃ st₃ c₃ u₃) = true
  swap
  · simp [o₃]
  have k₃ := coinsOf_weaveAt_of_stageOk hD₃ hc₃ le_rfl o₃
  rw [hV _ _ _ (pendOf_of_stageOkAt o₁) (pendOf_of_stageOkAt o₂) (pendOf_of_stageOkAt o₃), k₁, k₂,
    k₃]
  by_cases hgd : good₀ (V₀ c₁ c₂ c₃) = true
  · simp only [o₁, o₂, o₃, hgd, Bool.and_self, ↓reduceIte]
  · simp [hgd]

/-- **On the same randomness, the prover with searches keeps what the simulator of the
searches gives.** For the tapes `t` of the prover without searches and the tapes `u` of the
searches: `forgetView` of the view of the prover with searches, on the blocks that its stop
rules consume from the merged tapes, is `weaveViewAt` on `u` of `forgetView` of the view of an
attempt of the prover without searches on `t`. -/
theorem forget_openViewOf_weaveAt (hD₁ : DueLaws st₁ due₁) (hD₂ : DueLaws st₂ due₂)
    (hD₃ : DueLaws st₃ due₃) {good₀ g : Blake2sView₃ h₁ h₂ → Bool}
    (hg : ∀ v b₁ b₂ b₃, g (weaveOfAt due₁ due₂ due₃ st₁ st₂ st₃ v b₁ b₂ b₃) = good₀ v)
    (S : OpenRules Ω Block)
    {K₁ K₂ K₃ : ℕ} (ω : Ω) (t : Tapes₃ Block S.N₁ S.N₂ S.N₃) (u : Tapes₃ Block K₁ K₂ K₃) :
    forgetView (workGoodAt due₁ due₂ due₃ st₁ st₂ st₃ S.N₁ S.N₂ S.N₃ K₁ K₂ K₃ g)
        ((weaveProverAt₃ due₁ due₂ due₃ st₁ st₂ st₃ R paths₁ paths₂ rows₁ rows₂ msg₁ msg₂ msg₃
          opened₁ opened).view ω
          (cutTape ((weaveRulesAt due₁ due₂ due₃ st₁ st₂ st₃ S K₁ K₂ K₃).stop₁ ω)
            (mergeTapes (coinPick st₁) [] (List.ofFn t.1) (List.ofFn u.1)) : List Block)
          (cutTape ((weaveRulesAt due₁ due₂ due₃ st₁ st₂ st₃ S K₁ K₂ K₃).stop₂ ω
              (cutTape ((weaveRulesAt due₁ due₂ due₃ st₁ st₂ st₃ S K₁ K₂ K₃).stop₁ ω)
                (mergeTapes (coinPick st₁) [] (List.ofFn t.1) (List.ofFn u.1))))
            (mergeTapes (coinPick st₂) [] (List.ofFn t.2.1) (List.ofFn u.2.1)) : List Block)
          (cutTape ((weaveRulesAt due₁ due₂ due₃ st₁ st₂ st₃ S K₁ K₂ K₃).stop₃ ω
              (cutTape ((weaveRulesAt due₁ due₂ due₃ st₁ st₂ st₃ S K₁ K₂ K₃).stop₁ ω)
                (mergeTapes (coinPick st₁) [] (List.ofFn t.1) (List.ofFn u.1)))
              (cutTape ((weaveRulesAt due₁ due₂ due₃ st₁ st₂ st₃ S K₁ K₂ K₃).stop₂ ω
                  (cutTape ((weaveRulesAt due₁ due₂ due₃ st₁ st₂ st₃ S K₁ K₂ K₃).stop₁ ω)
                    (mergeTapes (coinPick st₁) [] (List.ofFn t.1) (List.ofFn u.1))))
                (mergeTapes (coinPick st₂) [] (List.ofFn t.2.1) (List.ofFn u.2.1))))
            (mergeTapes (coinPick st₃) [] (List.ofFn t.2.2) (List.ofFn u.2.2)) : List Block)) =
      (forgetView good₀ (openViewOf
        (rulesProver₃ R₀ h₁ h₂ paths₁ paths₂ rows₁ rows₂ msg₁ msg₂ msg₃ opened₁ opened) S ω
          t)).bind
        (weaveViewAt due₁ due₂ due₃ st₁ st₂ st₃ S.N₁ S.N₂ S.N₃
          (List.ofFn u.1, List.ofFn u.2.1, List.ofFn u.2.2)) := by
  have hlen : ∀ {n : ℕ} (d : List Block → Bool) (b : Fin n → Block),
      (cutTape d (List.ofFn b)).length ≤ n := fun d b =>
    (cutTape_length_le d _).trans (by simp)
  have E₁ : cutTape ((weaveRulesAt due₁ due₂ due₃ st₁ st₂ st₃ S K₁ K₂ K₃).stop₁ ω)
      (mergeTapes (coinPick st₁) [] (List.ofFn t.1) (List.ofFn u.1)) =
      weaveAt due₁ st₁ (S.cut₁ ω t) (List.ofFn u.1) :=
    cutTape_merge_eq_weaveAt hD₁ (S.stop₁ ω) t.1 u.1
  have E₂ : coinsOf st₁ (cutTape ((weaveRulesAt due₁ due₂ due₃ st₁ st₂ st₃ S K₁ K₂ K₃).stop₁ ω)
        (mergeTapes (coinPick st₁) [] (List.ofFn t.1) (List.ofFn u.1))) = S.cut₁ ω t →
      cutTape ((weaveRulesAt due₁ due₂ due₃ st₁ st₂ st₃ S K₁ K₂ K₃).stop₂ ω
          (cutTape ((weaveRulesAt due₁ due₂ due₃ st₁ st₂ st₃ S K₁ K₂ K₃).stop₁ ω)
            (mergeTapes (coinPick st₁) [] (List.ofFn t.1) (List.ofFn u.1))))
        (mergeTapes (coinPick st₂) [] (List.ofFn t.2.1) (List.ofFn u.2.1)) =
      weaveAt due₂ st₂ (S.cut₂ ω t) (List.ofFn u.2.1) := by
    intro k₁
    change cutTape (stopWithAt due₂ st₂ S.N₂ K₂ (S.stop₂ ω (coinsOf st₁ _))) _ = _
    rw [k₁]
    exact cutTape_merge_eq_weaveAt hD₂ (S.stop₂ ω (S.cut₁ ω t)) t.2.1 u.2.1
  refine forget_weave_coreAt hD₁ hD₂ hD₃ hg
    (fun a b c : List Block =>
      (rulesProver₃ R₀ h₁ h₂ paths₁ paths₂ rows₁ rows₂ msg₁ msg₂ msg₃ opened₁ opened).view ω a b
        c)
    (fun a b c : List Block =>
      (weaveProverAt₃ due₁ due₂ due₃ st₁ st₂ st₃ R paths₁ paths₂ rows₁ rows₂ msg₁ msg₂ msg₃
        opened₁ opened).view ω a b c)
    (weaveProverAt₃_view due₁ due₂ due₃ st₁ st₂ st₃ R R₀ paths₁ paths₂ rows₁ rows₂ msg₁ msg₂ msg₃
      opened₁ opened
      ω) (fun _ _ _ => ⟨rfl, rfl, rfl⟩) (fun _ _ _ => ⟨rfl, rfl, rfl⟩)
    (c₁ := S.cut₁ ω t) (c₂ := S.cut₂ ω t) (c₃ := S.cut₃ ω t) (hlen _ _) (hlen _ _) (hlen _ _)
    (List.length_ofFn (f := u.1)) (List.length_ofFn (f := u.2.1)) (List.length_ofFn (f := u.2.2))
    E₁ E₂ fun k₁ o₂ => ?_
  have k₂ : coinsOf st₂ (cutTape ((weaveRulesAt due₁ due₂ due₃ st₁ st₂ st₃ S K₁ K₂ K₃).stop₂ ω
        (cutTape ((weaveRulesAt due₁ due₂ due₃ st₁ st₂ st₃ S K₁ K₂ K₃).stop₁ ω)
          (mergeTapes (coinPick st₁) [] (List.ofFn t.1) (List.ofFn u.1))))
      (mergeTapes (coinPick st₂) [] (List.ofFn t.2.1) (List.ofFn u.2.1))) = S.cut₂ ω t := by
    rw [E₂ k₁] at o₂ ⊢
    exact coinsOf_weaveAt_of_stageOk hD₂ (hlen _ _) (List.length_ofFn (f := u.2.1)).ge o₂
  have hfun : (weaveRulesAt due₁ due₂ due₃ st₁ st₂ st₃ S K₁ K₂ K₃).stop₃ ω
      (cutTape ((weaveRulesAt due₁ due₂ due₃ st₁ st₂ st₃ S K₁ K₂ K₃).stop₁ ω)
        (mergeTapes (coinPick st₁) [] (List.ofFn t.1) (List.ofFn u.1)))
      (cutTape ((weaveRulesAt due₁ due₂ due₃ st₁ st₂ st₃ S K₁ K₂ K₃).stop₂ ω
          (cutTape ((weaveRulesAt due₁ due₂ due₃ st₁ st₂ st₃ S K₁ K₂ K₃).stop₁ ω)
            (mergeTapes (coinPick st₁) [] (List.ofFn t.1) (List.ofFn u.1))))
        (mergeTapes (coinPick st₂) [] (List.ofFn t.2.1) (List.ofFn u.2.1))) =
      stopWithAt due₃ st₃ S.N₃ K₃ (S.stop₃ ω (S.cut₁ ω t) (S.cut₂ ω t)) := by
    funext bs
    change ((wrun st₂ _).dead || (wrun st₂ _).search.isSome ||
      stopWithAt due₃ st₃ S.N₃ K₃ (S.stop₃ ω (coinsOf st₁ _) (coinsOf st₂ _)) bs) = _
    rw [dead_of_stageOkAt o₂, search_of_stageOkAt o₂, k₁, k₂]
    rfl
  rw [hfun]
  exact cutTape_merge_eq_weaveAt hD₃ (S.stop₃ ω (S.cut₁ ω t) (S.cut₂ ω t)) t.2.2 u.2.2

variable (due₁ due₂ due₃ st₁ st₂ st₃)

/-- **The prover with searches keeps what the simulator of the searches gives of the view
without them.** What `forgetView` keeps of the view of an attempt of `weaveProverAt₃` with the
rules `weaveRulesAt` has the law of `weaveViewAt`, on three independent uniform tapes of `K₁`,
`K₂` and `K₃` blocks, of what `forgetView` keeps of the view of an attempt of the prover
without searches. Conditional on `hg`: the test `g` of a woven view is `good₀` of the view. -/
theorem openView_weave_forget_eqAt (hD₁ : DueLaws st₁ due₁) (hD₂ : DueLaws st₂ due₂)
    (hD₃ : DueLaws st₃ due₃) {good₀ g : Blake2sView₃ h₁ h₂ → Bool}
    (hg : ∀ v b₁ b₂ b₃, g (weaveOfAt due₁ due₂ due₃ st₁ st₂ st₃ v b₁ b₂ b₃) = good₀ v)
    (S : OpenRules Ω Block)
    (K₁ K₂ K₃ : ℕ) (μ : PMF Ω) :
    (openView
        (weaveProverAt₃ due₁ due₂ due₃ st₁ st₂ st₃ R paths₁ paths₂ rows₁ rows₂ msg₁ msg₂ msg₃
          opened₁ opened)
        (weaveRulesAt due₁ due₂ due₃ st₁ st₂ st₃ S K₁ K₂ K₃) μ).map
        (forgetView (workGoodAt due₁ due₂ due₃ st₁ st₂ st₃ S.N₁ S.N₂ S.N₃ K₁ K₂ K₃ g)) =
      ((openView
        (rulesProver₃ R₀ h₁ h₂ paths₁ paths₂ rows₁ rows₂ msg₁ msg₂ msg₃ opened₁ opened) S
          μ).map (forgetView good₀)).bind fun o =>
        (openTapes Block K₁ K₂ K₃).map fun u => o.bind
          (weaveViewAt due₁ due₂ due₃ st₁ st₂ st₃ S.N₁ S.N₂ S.N₃
            (List.ofFn u.1, List.ofFn u.2.1, List.ofFn u.2.2)) := by
  unfold openView openDraw
  simp only [PMF.map_bind, PMF.map_comp, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  refine congrArg _ (funext fun ω => ?_)
  have hM := openTapes_merge_map (coinPick st₁) (coinPick st₂) (coinPick st₃) S.N₁ S.N₂ S.N₃
    K₁ K₂ K₃ fun l₁ l₂ l₃ : List Block =>
      forgetView (workGoodAt due₁ due₂ due₃ st₁ st₂ st₃ S.N₁ S.N₂ S.N₃ K₁ K₂ K₃ g)
        ((weaveProverAt₃ due₁ due₂ due₃ st₁ st₂ st₃ R paths₁ paths₂ rows₁ rows₂ msg₁ msg₂ msg₃
          opened₁ opened).view ω
          (cutTape ((weaveRulesAt due₁ due₂ due₃ st₁ st₂ st₃ S K₁ K₂ K₃).stop₁ ω) l₁)
          (cutTape ((weaveRulesAt due₁ due₂ due₃ st₁ st₂ st₃ S K₁ K₂ K₃).stop₂ ω
            (cutTape ((weaveRulesAt due₁ due₂ due₃ st₁ st₂ st₃ S K₁ K₂ K₃).stop₁ ω) l₁)) l₂)
          (cutTape ((weaveRulesAt due₁ due₂ due₃ st₁ st₂ st₃ S K₁ K₂ K₃).stop₃ ω
            (cutTape ((weaveRulesAt due₁ due₂ due₃ st₁ st₂ st₃ S K₁ K₂ K₃).stop₁ ω) l₁)
            (cutTape ((weaveRulesAt due₁ due₂ due₃ st₁ st₂ st₃ S K₁ K₂ K₃).stop₂ ω
              (cutTape ((weaveRulesAt due₁ due₂ due₃ st₁ st₂ st₃ S K₁ K₂ K₃).stop₁ ω) l₁)) l₂)) l₃))
  refine hM.trans (congrArg _ (funext fun t => congrArg _ (funext fun u => ?_)))
  exact congrArg PMF.pure (forget_openViewOf_weaveAt R R₀ paths₁ paths₂ rows₁ rows₂ msg₁ msg₂ msg₃
    opened₁ opened hD₁ hD₂ hD₃ hg S ω t u)

/-- **The interactive statement with the answers of the searches, from the one without
searches.** If what is kept of the view of an attempt of the prover without searches is
within `ε` of a simulator `sim` on uniform randomness, then what is kept of the view of an
attempt of `weaveProverAt₃` is within `ε` of `weaveSimAt`: `sim`, and `weaveViewAt` on three
independent uniform tapes. The error does not change. -/
theorem hint_weaveAt (hD₁ : DueLaws st₁ due₁) (hD₂ : DueLaws st₂ due₂)
    (hD₃ : DueLaws st₃ due₃) {good₀ g : Blake2sView₃ h₁ h₂ → Bool}
    (hg : ∀ v b₁ b₂ b₃, g (weaveOfAt due₁ due₂ due₃ st₁ st₂ st₃ v b₁ b₂ b₃) = good₀ v)
    (S : OpenRules Ω Block)
    (K₁ K₂ K₃ : ℕ) (μ : PMF Ω) {R' : Type} [Fintype R'] [Nonempty R']
    (sim : R' → Option (Blake2sView₃ h₁ h₂)) {ε : ℝ≥0∞}
    (hint : EventClose
      ((openView
        (rulesProver₃ R₀ h₁ h₂ paths₁ paths₂ rows₁ rows₂ msg₁ msg₂ msg₃ opened₁ opened) S
          μ).map (forgetView good₀)) ((uniform R').map sim) ε) :
    EventClose
      ((openView
        (weaveProverAt₃ due₁ due₂ due₃ st₁ st₂ st₃ R paths₁ paths₂ rows₁ rows₂ msg₁ msg₂ msg₃
          opened₁ opened)
        (weaveRulesAt due₁ due₂ due₃ st₁ st₂ st₃ S K₁ K₂ K₃) μ).map
        (forgetView (workGoodAt due₁ due₂ due₃ st₁ st₂ st₃ S.N₁ S.N₂ S.N₃ K₁ K₂ K₃ g)))
      ((uniform (R' × Tapes₃ Block K₁ K₂ K₃)).map
        (weaveSimAt due₁ due₂ due₃ st₁ st₂ st₃ S.N₁ S.N₂ S.N₃ sim)) ε := by
  rw [openView_weave_forget_eqAt due₁ due₂ due₃ st₁ st₂ st₃ R R₀ paths₁ paths₂ rows₁ rows₂ msg₁
    msg₂ msg₃ opened₁ opened hD₁ hD₂ hD₃ hg S K₁ K₂ K₃ μ]
  have h := Retry.eventClose_bind_kernel hint fun o =>
    (openTapes Block K₁ K₂ K₃).map fun u => o.bind
      (weaveViewAt due₁ due₂ due₃ st₁ st₂ st₃ S.N₁ S.N₂ S.N₃
        (List.ofFn u.1, List.ofFn u.2.1, List.ofFn u.2.2))
  have e : (((uniform R').map sim).bind fun o =>
      (openTapes Block K₁ K₂ K₃).map fun u => o.bind
        (weaveViewAt due₁ due₂ due₃ st₁ st₂ st₃ S.N₁ S.N₂ S.N₃
          (List.ofFn u.1, List.ofFn u.2.1, List.ofFn u.2.2))) =
      (uniform (R' × Tapes₃ Block K₁ K₂ K₃)).map
        (weaveSimAt due₁ due₂ due₃ st₁ st₂ st₃ S.N₁ S.N₂ S.N₃ sim) := by
    rw [uniform_prod, PMF.map_bind, PMF.bind_map, openTapes_eq_uniform]
    refine congrArg _ (funext fun ρ => ?_)
    rw [PMF.map_comp]
    rfl
  rwa [e] at h

end Weave

/-! ## The gate of a `coin` step: the definitions of `OpenWorkRounds.lean` -/

section Gate

variable {h₁ h₂ : ℕ} {Ω : Type} (st₁ st₂ st₃ : List (WStep Block)) (R : Rules₃)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
  (rows₁ : Ω → Fin (2 ^ h₁) → List F128) (rows₂ : Ω → List Block → Fin (2 ^ h₂) → List F128)
  (msg₁ : Ω → List Block → List UInt8) (msg₂ : Ω → List Block → List Block → List UInt8)
  (msg₃ : Ω → List Block → List Block → List Block → List UInt8)
  (opened₁ : Ω → List Block → List Block → Finset (Fin (2 ^ h₁ + 2 ^ h₂)))
  (opened : Ω → List Block → List Block → List Block → Finset (Fin (2 ^ h₁ + 2 ^ h₂)))

/-- At the gates, `weaveProverAt₃` is `weaveProver₃`. -/
theorem weaveProverAt₃_gateAt :
    weaveProverAt₃ (gateAt st₁) (gateAt st₂) (gateAt st₃) st₁ st₂ st₃ R paths₁ paths₂ rows₁ rows₂
        msg₁ msg₂ msg₃ opened₁ opened =
      weaveProver₃ st₁ st₂ st₃ R paths₁ paths₂ rows₁ rows₂ msg₁ msg₂ msg₃ opened₁ opened :=
  rfl

/-- At the gates, `weaveRulesAt` is `weaveRules`. -/
theorem weaveRulesAt_gateAt (S : OpenRules Ω Block) (K₁ K₂ K₃ : ℕ) :
    weaveRulesAt (gateAt st₁) (gateAt st₂) (gateAt st₃) st₁ st₂ st₃ S K₁ K₂ K₃ =
      weaveRules st₁ st₂ st₃ S K₁ K₂ K₃ := by
  simp only [weaveRulesAt, weaveRules, stopWithAt_gateAt, stageOkAt_gateAt]

/-- At the gates, `weaveOfAt` is `weaveOf`. -/
theorem weaveOfAt_gateAt (v : Blake2sView₃ h₁ h₂) (b₁ b₂ b₃ : List Block) :
    weaveOfAt (gateAt st₁) (gateAt st₂) (gateAt st₃) st₁ st₂ st₃ v b₁ b₂ b₃ =
      weaveOf st₁ st₂ st₃ v b₁ b₂ b₃ :=
  rfl

/-- At the gates, `weaveViewAt` is `weaveView`. -/
theorem weaveViewAt_gateAt (n₁ n₂ n₃ : ℕ) (u : List Block × List Block × List Block)
    (v : Blake2sView₃ h₁ h₂) :
    weaveViewAt (gateAt st₁) (gateAt st₂) (gateAt st₃) st₁ st₂ st₃ n₁ n₂ n₃ u v =
      weaveView st₁ st₂ st₃ n₁ n₂ n₃ u v := by
  simp only [weaveViewAt, weaveView, stageOkAt_gateAt, weaveAt_gateAt, weaveOfAt_gateAt]

/-- At the gates, `workGoodAt` is `workGood`. -/
theorem workGoodAt_gateAt (n₁ n₂ n₃ K₁ K₂ K₃ : ℕ) (g : Blake2sView₃ h₁ h₂ → Bool)
    (v : Blake2sView₃ h₁ h₂) :
    workGoodAt (gateAt st₁) (gateAt st₂) (gateAt st₃) st₁ st₂ st₃ n₁ n₂ n₃ K₁ K₂ K₃ g v =
      workGood st₁ st₂ st₃ n₁ n₂ n₃ K₁ K₂ K₃ g v := by
  simp only [workGoodAt, workGood, stageOkAt_gateAt]

end Gate

end PQZcash.Hinoki.ZK
