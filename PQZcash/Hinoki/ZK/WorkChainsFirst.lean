module

public import PQZcash.Hinoki.ZK.WorkChainsPlain
public import PQZcash.Hinoki.ZK.SearchTapeDue

@[expose] public section

/-!
# Proofs of work in the order of the Rust: the message before the search

Wherever a search precedes a challenge, the Rust absorbs the message of the prover, then
searches, then samples (`proof/reductions/sumcheck.rs`, `prove_round`; `pcs/beep/mod.rs`). The
layout `rustWorkChains` absorbs the message at the `coin` step, after the search. This file has
the layout and the prover of the order of the Rust, and the theorems of `WorkChainsShape.lean`,
`WorkChainsPlain.lean` and `OpenWorkChains.lean` for them. The shape for any rounds is
`WorkChainLayout.openShape_weaveAt` and `openShape_plain_weaveAt` in those files.

## The two parts of the order

* The prover sends its message, and the stage reads the stop rule of the game, at the rounds
  `firstAt` (`SearchTapeDue.lean`): the first round of a stage and the round after every block
  of the game. This is `weaveProverAt₃` and `weaveRulesAt` (`OpenWorkRounds.lean`).
* The transcript absorbs at these rounds, and at no other first round of a step: the framer
  `Framer.atFirst steps f` is `f` at the first step of a stage and at the step after a `coin`
  step, and absorbs nothing at the other steps. `frameAt_atFirst` says that along a run these
  are the rounds `firstAt`.

## Results

* `WorkChainLayout.atFirst`, `Valid.atFirst`: a valid layout with the framers `Framer.atFirst`
  of any short framers is valid.
* `WorkChainLayout.blake2s_first_weave_seeded_open_run_forget_error_bound` and
  `blake2s_first_plain_weave_seeded_open_run_forget_error_bound`: Fiat–Shamir with retries, an
  early opening, derived salts and proofs of work, for the prover that sends at the rounds
  `firstAt` in any valid layout, from the interactive statement of the prover without
  searches. The bound is that of the order of `rustWorkChains`.
* `WorkChainLayout.blake2s_atFirst_weave_seeded_open_run_forget_error_bound` and
  `blake2s_atFirst_plain_weave_seeded_open_run_forget_error_bound`: these at a layout
  `L.atFirst f₁ f₂ f₃`, the order of the Rust.

## What this closes, and what it does not

In the model at this instance, the digest that a search hashes is the digest of a transcript
that holds the message sent before the search. This is one of the differences between the model
and the transcript of the Rust that `notes/message-before-search.md` lists: the order of
message and search. The framer `f` reads the number of steps left and the blocks of the game so
far, so an absorb that depends on the position in the chain or on earlier blocks, and is not a
message of the prover, is a framer; the table of the absorbs of the Rust is not in this file.

With `firstAt` a message is shown to the framer at one round. A framer that absorbs a message
in parts, at several steps between two blocks of the game, needs the prover that sends at the
rounds `stepAt` (`SearchTapeDue.lean`), which shows the message at each of these steps.
`openShape_weaveAt` and `blake2s_shape_weaveAt_seeded_open_run_forget_error_bound` hold for it
(`stepAt_laws`); the statements named `first` here are for `firstAt`.

Not proved here:

* `MatchesPublication` (`TraceRefinement/Internal/Composed.lean`) is not proved for any byte
  prover, and it is false for the model until the other differences that
  `notes/message-before-search.md` lists are removed as well.
* The Recovery endpoints, the profile theorems and the composed theorems are stated for
  `rustWorkChains`, `weaveProver₃`, `weaveRules` and `workGood`: the order with the message at
  the `coin` step. Restating them at this instance changes their statements. In this order the
  endpoint of the table model (`RecoveryRomFirstWork.lean`), the seven measured profiles as
  success-only zero knowledge (`KeyRomFirstUpper.lean`, `KeyRomFirstUpperProfiles.lean`), the
  retry policy at the key switch authorization (`KeyRomFirstUpperComplete.lean`) and one
  publication at it (`ReleaseFirstUpper.lean`,
  `TraceRefinement/Internal/ComposedFirstUpper.lean`) are stated, as new theorems.
* The bounds on the probability that a stage ends in order (`SearchTapeComplete.lean`) hold for
  any due rounds with `DueLaws` and `DueEnds`, so for this order. Above a stage, the
  completeness bound of a key is stated in this order at the key switch authorization
  (`KeyRomFirstUpperComplete.lean` for the pruned check, `Check/KeyRomFirstUpperComplete.lean`
  from a bound on the test of a `PublicCheck`), and for the gates at the other keys.
* The prover without searches has one message for each block of the game, so a search after
  the last block of the game of a stage has no message in either order.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp PQZcash.Fields CompPoly
open CompPoly.Bytes CompPoly.DelimitedCodec
open MeasureTheory
open scoped ENNReal

/-! ## The framer of the order of the Rust -/

section First

/-- With `left` steps of the schedule `steps` left, a message is due at the first round of the
step: the step is the first of the schedule or the step after a `coin` step, and a `coin` step
is left. Along a run this is `firstAt` (`firstAt_eq_groupStart`). -/
def groupStart {B : Type} (steps : List (WStep B)) (left : ℕ) : Bool :=
  (decide (steps.length ≤ left) ||
      match steps.drop (steps.length - left - 1) with
      | .coin _ :: _ => true
      | _ => false) &&
    (steps.drop (steps.length - left)).any WStep.isCoin

/-- Before the first step, a message is due if the schedule has a `coin` step. -/
theorem groupStart_length {B : Type} (steps : List (WStep B)) :
    groupStart steps steps.length = steps.any WStep.isCoin := by
  simp [groupStart]

/-- After the step `st`, a message is due if `st` is a `coin` step and a `coin` step is
left. -/
theorem groupStart_of_append {B : Type} (q : List (WStep B)) (st : WStep B)
    (rest : List (WStep B)) :
    groupStart (q ++ st :: rest) rest.length = (st.isCoin && rest.any WStep.isCoin) := by
  have h₁ : (q ++ st :: rest).length - rest.length - 1 = q.length := by
    simp only [List.length_append, List.length_cons]
    omega
  have h₂ : (q ++ st :: rest).length - rest.length = (q ++ [st]).length := by
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  have h₃ : decide ((q ++ st :: rest).length ≤ rest.length) = false := by
    simp only [List.length_append, List.length_cons, decide_eq_false_iff_not]
    omega
  have h₄ : (q ++ st :: rest).drop (q ++ [st]).length = rest := by
    rw [List.append_cons q st rest, List.drop_left]
  rw [groupStart, h₁, h₂, h₃, h₄, List.drop_left]
  cases st <;> simp [WStep.isCoin]

/-- **Along a run, the rounds of the order of the Rust are the first rounds of the steps at
which a message is due.** At the first round of a step of a schedule that has not stopped,
`firstAt` is `groupStart` of the number of steps left. -/
theorem firstAt_eq_groupStart (steps : List (WStep Block)) (bs : List Block)
    (hst : (wrun steps bs).stopped = false) (hs : (wrun steps bs).search = none) :
    firstAt steps bs = groupStart steps (wrun steps bs).todo.length := by
  induction bs using List.reverseRecOn with
  | nil =>
    rw [firstAt_nil]
    exact (groupStart_length steps).symm
  | append_singleton pre b _ =>
    rw [wrun_snoc] at hst hs
    obtain ⟨st, htodo, hcoin⟩ := WState.step_done hst hs
    obtain ⟨q, hq⟩ := wrun_todo_suffix steps pre
    rw [htodo] at hq
    have key := groupStart_of_append q st ((wrun steps pre).step b).todo
    rw [hq] at key
    rw [firstAt_snoc, wrun_snoc, hst, hcoin, key]
    rfl

/-- **The framer of the order of the Rust.** It is the framer `f` at the first step of the
schedule `steps` and at the step after a `coin` step, while a `coin` step is left, and it
absorbs nothing at the other steps. With a search before a `coin` step, the message is absorbed
at the first round of the search, before the digest that the search hashes is asked, and
nothing is absorbed at the `coin` step. `f` reads the number of steps left and the blocks of
the game so far. -/
def Framer.atFirst (steps : List (WStep Block)) (f : Framer) : Framer := fun left a coins =>
  if groupStart steps left then f left a coins else []

/-- `Framer.atFirst` of a short framer is short. -/
theorem Framer.atFirst_short (steps : List (WStep Block)) {f : Framer} (h : f.Short) :
    (Framer.atFirst steps f).Short := by
  intro left a coins ha x hx
  unfold Framer.atFirst at hx
  split_ifs at hx
  · exact h left a coins ha x hx
  · exact absurd hx List.not_mem_nil

/-- **What the framer of the order of the Rust absorbs along a run.** At the first round of a
step of a schedule that has not stopped, `Framer.atFirst steps f` absorbs what `f` gives if the
round is one of `firstAt`, the rounds at which the prover `weaveProverAt₃` of that order sends,
and nothing otherwise. So the transcript absorbs a message at the round at which it is sent,
once. -/
theorem frameAt_atFirst (f : Framer) (steps : List (WStep Block)) (ms : List (List UInt8))
    (bs : List Block) (i : ℕ) (hst : (wrun steps (bs.take i)).stopped = false)
    (hs : (wrun steps (bs.take i)).search = none) :
    frameAt (Framer.atFirst steps f) steps ms bs i =
      if firstAt steps (bs.take i) then frameAt f steps ms bs i else [] := by
  rw [firstAt_eq_groupStart steps _ hst hs]
  rfl

end First

namespace WorkChainLayout

variable (L : WorkChainLayout)

/-- **The layout in the order of the Rust.** The layout `L` with the framers `Framer.atFirst`
of `f₁`, `f₂`, `f₃` at the schedules of its three stages: a message is absorbed at the first
round of the stage and at the round after a block of the game, before the search that follows.
For the five chains of the Rust, `L` is `rustWorkChains`; the argument `frame` of
`rustWorkChains` is then not read. -/
def atFirst (f₁ f₂ f₃ : Framer) : WorkChainLayout :=
  L.withFrames (Framer.atFirst L.st₁.steps f₁) (Framer.atFirst L.st₂.steps f₂)
    (Framer.atFirst L.st₃.steps f₃)

variable {L} in
/-- A valid layout is valid in the order of the Rust, for any short framers. -/
theorem Valid.atFirst (hL : L.Valid) {f₁ f₂ f₃ : Framer} (h₁ : f₁.Short) (h₂ : f₂.Short)
    (h₃ : f₃.Short) : (L.atFirst f₁ f₂ f₃).Valid :=
  hL.withFrames (Framer.atFirst_short _ h₁) (Framer.atFirst_short _ h₂)
    (Framer.atFirst_short _ h₃)

variable {L}

/-! ## Fiat–Shamir in the order of the Rust -/

section FiatShamir

variable {h₁ h₂ : ℕ} {Ω Aux β : Type}
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
  (rows₁ : Ω → Fin (2 ^ h₁) → List F128) (rows₂ : Ω → List Block → Fin (2 ^ h₂) → List F128)
  (msg₁ : Ω → List Block → List UInt8) (msg₂ : Ω → List Block → List Block → List UInt8)
  (msg₃ : Ω → List Block → List Block → List Block → List UInt8)
  (opened₁ : Ω → List Block → List Block → Finset (Fin (2 ^ h₁ + 2 ^ h₂)))
  (opened : Ω → List Block → List Block → List Block → Finset (Fin (2 ^ h₁ + 2 ^ h₂)))

/-- **Fiat–Shamir with retries, an early opening, derived salts and proofs of work, for the
prover that sends before the search.** For a valid layout `L`: the prover `weaveProverAt₃` sends
its messages at the rounds `firstAt` of the schedules of `L`, in the format of the rules of
`L`. Its game `fsOpenSeededGame` with the stop rules `weaveRulesAt` over the stop rules `S` of
the prover without searches is within
`blake2sSaltSeedBound h₁ h₂ c q₁ q₃ +
  blake2sOpenWorkBound h₁ h₂ (S.N₁ + K₁) (S.N₂ + K₂) (S.N₃ + K₃) c q₁ q₃ εint`
of the simulated game `fsOpenRunGame` on `weaveSimAt`. The bound is that of the order with the
message at the `coin` step (`blake2s_shape_weave_seeded_open_run_forget_error_bound`).

The order of the Rust is the case of a layout `L₀.atFirst f₁ f₂ f₃`, valid by `Valid.atFirst`:
its transcript absorbs what the framers give of a message at the round at which the message is
sent, and nothing at the other first rounds of a step (`frameAt_atFirst`). The statement holds
for the framers of any valid layout; with framers that do not absorb at the rounds `firstAt`
the transcript does not hold the messages.

Conditional on `hL`, the laws of the layout, which ask of its framers that they are short; on
`hN₁`, `hN₂`, `hN₃`, a stage has at most `2 ^ 64` blocks; on `hmsg₁`, `hmsg₂`, `hmsg₃`, the
messages are shorter than `2 ^ 64` bytes; on `hg`, `hgood₀` and `hint`, the interactive
statement of the prover without searches in the format of any rules `R₀`; and on the budgets.
No hypothesis is on the shape of the queries.

Not claimed: that the prover of the Rust is this prover (`MatchesPublication` is not proved,
and is false for the model until the other differences that `notes/message-before-search.md`
lists are removed); and anything about the probability that an attempt passes `workGoodAt`. -/
theorem blake2s_first_weave_seeded_open_run_forget_error_bound (L : WorkChainLayout)
    (hL : L.Valid) (R₀ : Rules₃) (S : OpenRules Ω Block) (K₁ K₂ K₃ : ℕ)
    (hN₁ : S.N₁ + K₁ ≤ UInt64.size)
    (hN₂ : S.N₂ + K₂ ≤ UInt64.size) (hN₃ : S.N₃ + K₃ ≤ UInt64.size)
    (hmsg₁ : ∀ ω bs, (msg₁ ω bs).length < 2 ^ 64)
    (hmsg₂ : ∀ ω b₁ bs, (msg₂ ω b₁ bs).length < 2 ^ 64)
    (hmsg₃ : ∀ ω b₁ b₂ bs, (msg₃ ω b₁ b₂ bs).length < 2 ^ 64) (c : ℕ) (μ : PMF Ω) {R' : Type}
    [Fintype R'] [Nonempty R'] (sim : R' → Option (Blake2sView₃ h₁ h₂))
    (good₀ g : Blake2sView₃ h₁ h₂ → Bool)
    (hg : ∀ v b₁ b₂ b₃,
      g (weaveOfAt (firstAt L.st₁.steps) (firstAt L.st₂.steps) (firstAt L.st₃.steps)
        L.st₁.steps L.st₂.steps L.st₃.steps v b₁ b₂ b₃) = good₀ v)
    (hgood₀ : ∀ ω c₁ c₂ c₃,
      good₀ ((rulesProver₃ R₀ h₁ h₂ paths₁ paths₂ rows₁ rows₂ msg₁ msg₂ msg₃ opened₁
        opened).view ω c₁ c₂ c₃) = true → S.go₁ ω c₁ = true ∧ S.go₂ ω c₁ c₂ = true)
    {εint : ℝ≥0∞}
    (hint : EventClose
      ((openView
        (rulesProver₃ R₀ h₁ h₂ paths₁ paths₂ rows₁ rows₂ msg₁ msg₂ msg₃ opened₁ opened) S
          μ).map (forgetView good₀)) ((uniform R').map sim) εint)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sProof₃ → Aux → Blake2sComp β}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃) :
    EventClose
      (fsOpenSeededGame (κ := Blake2sOracle.rowSalts) (Sd := Digest × Digest)
        (twoSeedInput (saltBlocks h₁)) (saltBlocks h₁ + saltBlocks h₂) (blake2sSaltExpand h₁ h₂)
        (weaveProverAt₃ (firstAt L.st₁.steps) (firstAt L.st₂.steps) (firstAt L.st₃.steps)
          L.st₁.steps L.st₂.steps L.st₃.steps L.rules paths₁ paths₂ rows₁ rows₂ msg₁ msg₂ msg₃
          opened₁ opened)
        (weaveRulesAt (firstAt L.st₁.steps) (firstAt L.st₂.steps) (firstAt L.st₃.steps)
          L.st₁.steps L.st₂.steps L.st₃.steps S K₁ K₂ K₃) c μ
        (workGoodAt (firstAt L.st₁.steps) (firstAt L.st₂.steps) (firstAt L.st₃.steps)
          L.st₁.steps L.st₂.steps L.st₃.steps S.N₁ S.N₂ S.N₃ K₁ K₂ K₃ g) pre post)
      (fsOpenRunGame (blake2sLayoutFormat₃ (L.rules.layout h₁ h₂) paths₁ paths₂) c
        (weaveSimAt (firstAt L.st₁.steps) (firstAt L.st₂.steps) (firstAt L.st₃.steps)
          L.st₁.steps L.st₂.steps L.st₃.steps S.N₁ S.N₂ S.N₃ (K₁ := K₁) (K₂ := K₂) (K₃ := K₃)
          sim) pre post)
      (blake2sSaltSeedBound h₁ h₂ c q₁ q₃ +
        blake2sOpenWorkBound h₁ h₂ (S.N₁ + K₁) (S.N₂ + K₂) (S.N₃ + K₃) c q₁ q₃ εint) :=
  blake2s_shape_weaveAt_seeded_open_run_forget_error_bound _ _ _ _ _ _ _ R₀ paths₁ paths₂ rows₁
    rows₂ msg₁ msg₂ msg₃ opened₁ opened (firstAt_laws _) (firstAt_laws _) (firstAt_laws _) S K₁
    K₂ K₃
    (openShape_weaveAt paths₁ paths₂ rows₁ rows₂ msg₁ msg₂ msg₃ opened₁ opened _ _ _ hL S K₁ K₂
      K₃ hN₁ hN₂ hN₃ hmsg₁ hmsg₂ hmsg₃)
    c μ sim good₀ g hg hgood₀ hint hpre hpost

/-- **The same in the rules without salts in the first opening**, the rules of Hinoki:
`blake2s_first_weave_seeded_open_run_forget_error_bound` with `plainRules` for `rules`. The
hypotheses, the bound and what is not claimed are the same. -/
theorem blake2s_first_plain_weave_seeded_open_run_forget_error_bound (L : WorkChainLayout)
    (hL : L.Valid) (R₀ : Rules₃) (S : OpenRules Ω Block) (K₁ K₂ K₃ : ℕ)
    (hN₁ : S.N₁ + K₁ ≤ UInt64.size)
    (hN₂ : S.N₂ + K₂ ≤ UInt64.size) (hN₃ : S.N₃ + K₃ ≤ UInt64.size)
    (hmsg₁ : ∀ ω bs, (msg₁ ω bs).length < 2 ^ 64)
    (hmsg₂ : ∀ ω b₁ bs, (msg₂ ω b₁ bs).length < 2 ^ 64)
    (hmsg₃ : ∀ ω b₁ b₂ bs, (msg₃ ω b₁ b₂ bs).length < 2 ^ 64) (c : ℕ) (μ : PMF Ω) {R' : Type}
    [Fintype R'] [Nonempty R'] (sim : R' → Option (Blake2sView₃ h₁ h₂))
    (good₀ g : Blake2sView₃ h₁ h₂ → Bool)
    (hg : ∀ v b₁ b₂ b₃,
      g (weaveOfAt (firstAt L.st₁.steps) (firstAt L.st₂.steps) (firstAt L.st₃.steps)
        L.st₁.steps L.st₂.steps L.st₃.steps v b₁ b₂ b₃) = good₀ v)
    (hgood₀ : ∀ ω c₁ c₂ c₃,
      good₀ ((rulesProver₃ R₀ h₁ h₂ paths₁ paths₂ rows₁ rows₂ msg₁ msg₂ msg₃ opened₁
        opened).view ω c₁ c₂ c₃) = true → S.go₁ ω c₁ = true ∧ S.go₂ ω c₁ c₂ = true)
    {εint : ℝ≥0∞}
    (hint : EventClose
      ((openView
        (rulesProver₃ R₀ h₁ h₂ paths₁ paths₂ rows₁ rows₂ msg₁ msg₂ msg₃ opened₁ opened) S
          μ).map (forgetView good₀)) ((uniform R').map sim) εint)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sProof₃ → Aux → Blake2sComp β}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃) :
    EventClose
      (fsOpenSeededGame (κ := Blake2sOracle.rowSalts) (Sd := Digest × Digest)
        (twoSeedInput (saltBlocks h₁)) (saltBlocks h₁ + saltBlocks h₂) (blake2sSaltExpand h₁ h₂)
        (weaveProverAt₃ (firstAt L.st₁.steps) (firstAt L.st₂.steps) (firstAt L.st₃.steps)
          L.st₁.steps L.st₂.steps L.st₃.steps L.plainRules paths₁ paths₂ rows₁ rows₂ msg₁ msg₂ msg₃
          opened₁ opened)
        (weaveRulesAt (firstAt L.st₁.steps) (firstAt L.st₂.steps) (firstAt L.st₃.steps)
          L.st₁.steps L.st₂.steps L.st₃.steps S K₁ K₂ K₃) c μ
        (workGoodAt (firstAt L.st₁.steps) (firstAt L.st₂.steps) (firstAt L.st₃.steps)
          L.st₁.steps L.st₂.steps L.st₃.steps S.N₁ S.N₂ S.N₃ K₁ K₂ K₃ g) pre post)
      (fsOpenRunGame (blake2sLayoutFormat₃ (L.plainRules.layout h₁ h₂) paths₁ paths₂) c
        (weaveSimAt (firstAt L.st₁.steps) (firstAt L.st₂.steps) (firstAt L.st₃.steps)
          L.st₁.steps L.st₂.steps L.st₃.steps S.N₁ S.N₂ S.N₃ (K₁ := K₁) (K₂ := K₂) (K₃ := K₃)
          sim) pre post)
      (blake2sSaltSeedBound h₁ h₂ c q₁ q₃ +
        blake2sOpenWorkBound h₁ h₂ (S.N₁ + K₁) (S.N₂ + K₂) (S.N₃ + K₃) c q₁ q₃ εint) :=
  blake2s_shape_weaveAt_seeded_open_run_forget_error_bound _ _ _ _ _ _ _ R₀ paths₁ paths₂ rows₁
    rows₂ msg₁ msg₂ msg₃ opened₁ opened (firstAt_laws _) (firstAt_laws _) (firstAt_laws _) S K₁
    K₂ K₃
    (openShape_plain_weaveAt paths₁ paths₂ rows₁ rows₂ msg₁ msg₂ msg₃ opened₁ opened _ _ _ hL S
      K₁ K₂ K₃ hN₁ hN₂ hN₃ hmsg₁ hmsg₂ hmsg₃)
    c μ sim good₀ g hg hgood₀ hint hpre hpost

/-- **The statement for the order of the Rust.**
`blake2s_first_weave_seeded_open_run_forget_error_bound`
at the layout `L.atFirst f₁ f₂ f₃`: the prover sends at the rounds `firstAt`, and the
transcript absorbs what the framers `f₁`, `f₂`, `f₃` give of a message at the round at which
the message is sent, and nothing at the other first rounds of a step (`frameAt_atFirst`). So
the digest that a search hashes is the digest of a transcript that holds the message sent
before it.

Conditional on `hL`; on `hf₁`, `hf₂`, `hf₃`, the framers are short; and on the other
hypotheses of that statement. The bound and what is not claimed are the same. -/
theorem blake2s_atFirst_weave_seeded_open_run_forget_error_bound (L : WorkChainLayout)
    (hL : L.Valid) {f₁ f₂ f₃ : Framer} (hf₁ : f₁.Short) (hf₂ : f₂.Short) (hf₃ : f₃.Short)
    (R₀ : Rules₃) (S : OpenRules Ω Block) (K₁ K₂ K₃ : ℕ)
    (hN₁ : S.N₁ + K₁ ≤ UInt64.size)
    (hN₂ : S.N₂ + K₂ ≤ UInt64.size) (hN₃ : S.N₃ + K₃ ≤ UInt64.size)
    (hmsg₁ : ∀ ω bs, (msg₁ ω bs).length < 2 ^ 64)
    (hmsg₂ : ∀ ω b₁ bs, (msg₂ ω b₁ bs).length < 2 ^ 64)
    (hmsg₃ : ∀ ω b₁ b₂ bs, (msg₃ ω b₁ b₂ bs).length < 2 ^ 64) (c : ℕ) (μ : PMF Ω) {R' : Type}
    [Fintype R'] [Nonempty R'] (sim : R' → Option (Blake2sView₃ h₁ h₂))
    (good₀ g : Blake2sView₃ h₁ h₂ → Bool)
    (hg : ∀ v b₁ b₂ b₃,
      g (weaveOfAt (firstAt L.st₁.steps) (firstAt L.st₂.steps) (firstAt L.st₃.steps)
        L.st₁.steps L.st₂.steps L.st₃.steps v b₁ b₂ b₃) = good₀ v)
    (hgood₀ : ∀ ω c₁ c₂ c₃,
      good₀ ((rulesProver₃ R₀ h₁ h₂ paths₁ paths₂ rows₁ rows₂ msg₁ msg₂ msg₃ opened₁
        opened).view ω c₁ c₂ c₃) = true → S.go₁ ω c₁ = true ∧ S.go₂ ω c₁ c₂ = true)
    {εint : ℝ≥0∞}
    (hint : EventClose
      ((openView
        (rulesProver₃ R₀ h₁ h₂ paths₁ paths₂ rows₁ rows₂ msg₁ msg₂ msg₃ opened₁ opened) S
          μ).map (forgetView good₀)) ((uniform R').map sim) εint)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sProof₃ → Aux → Blake2sComp β}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃) :
    EventClose
      (fsOpenSeededGame (κ := Blake2sOracle.rowSalts) (Sd := Digest × Digest)
        (twoSeedInput (saltBlocks h₁)) (saltBlocks h₁ + saltBlocks h₂) (blake2sSaltExpand h₁ h₂)
        (weaveProverAt₃ (firstAt L.st₁.steps) (firstAt L.st₂.steps) (firstAt L.st₃.steps)
          L.st₁.steps L.st₂.steps L.st₃.steps (L.atFirst f₁ f₂ f₃).rules paths₁ paths₂ rows₁
          rows₂ msg₁ msg₂ msg₃ opened₁ opened)
        (weaveRulesAt (firstAt L.st₁.steps) (firstAt L.st₂.steps) (firstAt L.st₃.steps)
          L.st₁.steps L.st₂.steps L.st₃.steps S K₁ K₂ K₃) c μ
        (workGoodAt (firstAt L.st₁.steps) (firstAt L.st₂.steps) (firstAt L.st₃.steps)
          L.st₁.steps L.st₂.steps L.st₃.steps S.N₁ S.N₂ S.N₃ K₁ K₂ K₃ g) pre post)
      (fsOpenRunGame
        (blake2sLayoutFormat₃ ((L.atFirst f₁ f₂ f₃).rules.layout h₁ h₂) paths₁ paths₂) c
        (weaveSimAt (firstAt L.st₁.steps) (firstAt L.st₂.steps) (firstAt L.st₃.steps)
          L.st₁.steps L.st₂.steps L.st₃.steps S.N₁ S.N₂ S.N₃ (K₁ := K₁) (K₂ := K₂) (K₃ := K₃)
          sim) pre post)
      (blake2sSaltSeedBound h₁ h₂ c q₁ q₃ +
        blake2sOpenWorkBound h₁ h₂ (S.N₁ + K₁) (S.N₂ + K₂) (S.N₃ + K₃) c q₁ q₃ εint) :=
  blake2s_first_weave_seeded_open_run_forget_error_bound paths₁ paths₂ rows₁ rows₂
    msg₁ msg₂ msg₃ opened₁ opened (L.atFirst f₁ f₂ f₃) (hL.atFirst hf₁ hf₂ hf₃) R₀ S K₁ K₂ K₃ hN₁
    hN₂ hN₃ hmsg₁ hmsg₂ hmsg₃ c μ sim good₀ g hg hgood₀ hint hpre hpost

/-- **The statement for the order of the Rust.**
`blake2s_first_plain_weave_seeded_open_run_forget_error_bound`
at the layout `L.atFirst f₁ f₂ f₃`: the prover sends at the rounds `firstAt`, and the
transcript absorbs what the framers `f₁`, `f₂`, `f₃` give of a message at the round at which
the message is sent, and nothing at the other first rounds of a step (`frameAt_atFirst`). So
the digest that a search hashes is the digest of a transcript that holds the message sent
before it.

Conditional on `hL`; on `hf₁`, `hf₂`, `hf₃`, the framers are short; and on the other
hypotheses of that statement. The bound and what is not claimed are the same. -/
theorem blake2s_atFirst_plain_weave_seeded_open_run_forget_error_bound (L : WorkChainLayout)
    (hL : L.Valid) {f₁ f₂ f₃ : Framer} (hf₁ : f₁.Short) (hf₂ : f₂.Short) (hf₃ : f₃.Short)
    (R₀ : Rules₃) (S : OpenRules Ω Block) (K₁ K₂ K₃ : ℕ)
    (hN₁ : S.N₁ + K₁ ≤ UInt64.size)
    (hN₂ : S.N₂ + K₂ ≤ UInt64.size) (hN₃ : S.N₃ + K₃ ≤ UInt64.size)
    (hmsg₁ : ∀ ω bs, (msg₁ ω bs).length < 2 ^ 64)
    (hmsg₂ : ∀ ω b₁ bs, (msg₂ ω b₁ bs).length < 2 ^ 64)
    (hmsg₃ : ∀ ω b₁ b₂ bs, (msg₃ ω b₁ b₂ bs).length < 2 ^ 64) (c : ℕ) (μ : PMF Ω) {R' : Type}
    [Fintype R'] [Nonempty R'] (sim : R' → Option (Blake2sView₃ h₁ h₂))
    (good₀ g : Blake2sView₃ h₁ h₂ → Bool)
    (hg : ∀ v b₁ b₂ b₃,
      g (weaveOfAt (firstAt L.st₁.steps) (firstAt L.st₂.steps) (firstAt L.st₃.steps)
        L.st₁.steps L.st₂.steps L.st₃.steps v b₁ b₂ b₃) = good₀ v)
    (hgood₀ : ∀ ω c₁ c₂ c₃,
      good₀ ((rulesProver₃ R₀ h₁ h₂ paths₁ paths₂ rows₁ rows₂ msg₁ msg₂ msg₃ opened₁
        opened).view ω c₁ c₂ c₃) = true → S.go₁ ω c₁ = true ∧ S.go₂ ω c₁ c₂ = true)
    {εint : ℝ≥0∞}
    (hint : EventClose
      ((openView
        (rulesProver₃ R₀ h₁ h₂ paths₁ paths₂ rows₁ rows₂ msg₁ msg₂ msg₃ opened₁ opened) S
          μ).map (forgetView good₀)) ((uniform R').map sim) εint)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sProof₃ → Aux → Blake2sComp β}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃) :
    EventClose
      (fsOpenSeededGame (κ := Blake2sOracle.rowSalts) (Sd := Digest × Digest)
        (twoSeedInput (saltBlocks h₁)) (saltBlocks h₁ + saltBlocks h₂) (blake2sSaltExpand h₁ h₂)
        (weaveProverAt₃ (firstAt L.st₁.steps) (firstAt L.st₂.steps) (firstAt L.st₃.steps)
          L.st₁.steps L.st₂.steps L.st₃.steps (L.atFirst f₁ f₂ f₃).plainRules paths₁ paths₂ rows₁
          rows₂ msg₁ msg₂ msg₃ opened₁ opened)
        (weaveRulesAt (firstAt L.st₁.steps) (firstAt L.st₂.steps) (firstAt L.st₃.steps)
          L.st₁.steps L.st₂.steps L.st₃.steps S K₁ K₂ K₃) c μ
        (workGoodAt (firstAt L.st₁.steps) (firstAt L.st₂.steps) (firstAt L.st₃.steps)
          L.st₁.steps L.st₂.steps L.st₃.steps S.N₁ S.N₂ S.N₃ K₁ K₂ K₃ g) pre post)
      (fsOpenRunGame
        (blake2sLayoutFormat₃ ((L.atFirst f₁ f₂ f₃).plainRules.layout h₁ h₂) paths₁ paths₂) c
        (weaveSimAt (firstAt L.st₁.steps) (firstAt L.st₂.steps) (firstAt L.st₃.steps)
          L.st₁.steps L.st₂.steps L.st₃.steps S.N₁ S.N₂ S.N₃ (K₁ := K₁) (K₂ := K₂) (K₃ := K₃)
          sim) pre post)
      (blake2sSaltSeedBound h₁ h₂ c q₁ q₃ +
        blake2sOpenWorkBound h₁ h₂ (S.N₁ + K₁) (S.N₂ + K₂) (S.N₃ + K₃) c q₁ q₃ εint) :=
  blake2s_first_plain_weave_seeded_open_run_forget_error_bound paths₁ paths₂ rows₁ rows₂
    msg₁ msg₂ msg₃ opened₁ opened (L.atFirst f₁ f₂ f₃) (hL.atFirst hf₁ hf₂ hf₃) R₀ S K₁ K₂ K₃ hN₁
    hN₂ hN₃ hmsg₁ hmsg₂ hmsg₃ c μ sim good₀ g hg hgood₀ hint hpre hpost

end FiatShamir

end WorkChainLayout

end PQZcash.Hinoki.ZK
