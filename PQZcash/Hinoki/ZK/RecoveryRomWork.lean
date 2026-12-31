module

public import PQZcash.Hinoki.ZK.OpenWorkRounds
public import PQZcash.Hinoki.ZK.RecoveryRomFull

@[expose] public section

/-!
# The hashed Recovery prover with proofs of work, and its interactive statement

`Recovery.fullProver₃` (`RecoveryRomFull.lean`) has no proof-of-work query. This file adds the
searches of `grind` (`transcript/mod.rs:85-120`) to it as rounds, and states the interactive
statement of the prover without them.

## The interactive statement without searches

The interactive statement of the hashed Recovery prover without searches:

* `rulesLoopProver₃_forget_close` and `rulesLoopProver₃_go`, for a prover with a loop;
* `rulesLoopProver₃_squeeze_forget_close` and `rulesLoopProver₃_squeeze_go`, with one round
  for each squeeze;
* `Recovery.fullProver₃_forget_close` and `Recovery.fullProver₃_go`: what `forgetView` keeps
  of the view of an attempt of `Recovery.fullProver₃` has the law of `sqSimView₃` on uniform
  randomness, with error `0`, in the format of any rules.

## The prover with searches

`Recovery.workProver₃` is `weaveProver₃` (`OpenWorkRounds.lean`) of the columns, messages and
positions of `Recovery.fullProver₃`, for three schedules. A search reads no witness: its
digest round hashes the transcript so far, its answers are blocks of the oracle, and its
message is empty. `Recovery.workSimView₃` is `sqSimView₃` and `weaveView` on three tapes: the
simulator draws the lead blocks of every step and the seed and the answers of every search as
uniform blocks and cuts them at the schedule.

`OpenWorkChains.lean` and `RecoveryRomFullWork.lean` have the endpoints for this prover, over a
transcript with several chains.

## What is still not the transcript of the Rust

* The schedules, the tests and the caps of the searches are parameters. A stage has `K`
  blocks for the digests and the answers of all its searches, and a search has a cap. The
  Rust has no cap below `2 ^ 64` at the sites that write a `u64` nonce
  (`transcript/mod.rs:96-120`).
* A schedule is a list: the searches of a stage whose loop of squeezes ended early are those
  before the next squeeze of the schedule.
* The loops of the positions have a cap, the decoder and the code are parameters, both seeds are
  drawn at the start of an attempt, the stop is the flag of the model, a round that is not the first
  squeeze of its group has the empty encoding, and the rejection loops are rounds of a fixed number
  of squeezes.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp PQZcash.Fields CompPoly
open MeasureTheory
open scoped ENNReal

/-! ## The interactive statement of a prover with a loop -/

section Loop

variable {M Z Ω : Type} {h₁ h₂ : ℕ} (R : Rules₃)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
  (ser serO : M → List UInt8)
  (opened₁R : List (M × Block) → List (M × Block) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)))
  (openedR : List (M × Block) → List (M × Block) → List (M × Block) → Z →
    Finset (Fin (2 ^ h₁ + 2 ^ h₂)))
  (rowR : List (M × Block) → List (M × Block) → List (M × Block) → Z →
    Fin (2 ^ h₁ + 2 ^ h₂) → List F128)
  (G : Rounds.Prover Ω Block M Z) (rows₁ : Ω → Fin (2 ^ h₁) → List F128)
  (rows₂ : Ω → List Block → Fin (2 ^ h₂) → List F128) (n₁ n₂ n₃ : ℕ) {Aux β : Type}

/-- **The interactive statement of the hashed prover with a loop, in the format of any rules.** What
`forgetView good` keeps of the view of an attempt of `rulesLoopProver₃`, with the stop rules
`loopRules` and uniform shadow tapes, is within `εint` of `sim` read by `blake2sStageView` and cut
by `compressView`. Conditional on `hgood`, `htrim`, `hrow` and `hint`. -/
theorem rulesLoopProver₃_forget_close (μ : PMF Ω) (sim : PMF (Option (Rounds.View M Block Z)))
    (good : Blake2sView₃ h₁ h₂ → Bool) (halt : List (M × Block) → Bool)
    (d₂ d₃ : List Block → Bool)
    (hgood : ∀ ω (b₁ b₂ b₃ : List Block),
      good ((rulesRoundsProver₃ R paths₁ paths₂ ser serO opened₁R openedR G rows₁ rows₂).view
        ω b₁ b₂ b₃) = true →
      ∀ i ≤ (b₁ ++ b₂ ++ b₃).length, halt (G.rounds ω [] ((b₁ ++ b₂ ++ b₃).take i)) = false)
    (htrim : ∀ a c v, good (Blake2sView₃.trim a c v) = good v)
    (hrow : ∀ ω (b₁ b₂ b₃ : List Block), b₁.length = n₁ → b₂.length = n₂ → b₃.length = n₃ →
      (good ((rulesRoundsProver₃ R paths₁ paths₂ ser serO opened₁R openedR G rows₁ rows₂).view
          ω b₁ b₂ b₃) = true ∨
        good (blake2sStageView ser serO opened₁R openedR rowR (G.rounds ω [] b₁) (G.rounds ω b₁ b₂)
          (G.rounds ω (b₁ ++ b₂) b₃) (G.last ω (b₁ ++ b₂ ++ b₃))) = true) →
      ∀ j, (j ∈ opened₁R (G.rounds ω [] b₁) (G.rounds ω b₁ b₂) ∨
          j ∈ openedR (G.rounds ω [] b₁) (G.rounds ω b₁ b₂) (G.rounds ω (b₁ ++ b₂) b₃)
            (G.last ω (b₁ ++ b₂ ++ b₃))) →
        rowR (G.rounds ω [] b₁) (G.rounds ω b₁ b₂) (G.rounds ω (b₁ ++ b₂) b₃)
          (G.last ω (b₁ ++ b₂ ++ b₃)) j = Fin.append (rows₁ ω) (rows₂ ω b₁) j)
    {εint : ℝ≥0∞}
    (hint : EventClose
      ((G.interleaved halt (n₁ + n₂ + n₃) μ).map
        (Rounds.passed fun v =>
          good (stageView (blake2sStageView ser serO opened₁R openedR rowR) n₁ n₂ v))) sim εint) :
    EventClose
      ((openView (rulesLoopProver₃ R paths₁ paths₂ ser serO opened₁R openedR G rows₁ rows₂ n₂
        n₃) (loopRules G n₁ n₂ n₃ halt d₂ d₃) (loopState μ n₂ n₃)).map (forgetView good))
      (sim.map (Option.map (compressView d₂ d₃ ∘
        stageView (blake2sStageView ser serO opened₁R openedR rowR) n₁ n₂))) εint := by
  -- The interactive input for the prover without the loop, over one context.
  have hint' := hint₃_of_interleaved_of_view
    (blake2sRoundsProver₃ ser serO opened₁R openedR Context.opening paths₁ paths₂ G rows₁ rows₂)
    G (blake2sStageView ser serO opened₁R openedR rowR) n₁ n₂ n₃ μ good halt hgood
    (fun ω b₁ b₂ b₃ e₁ e₂ e₃ => blake2sRoundsProver₃_forget_view ser serO opened₁R openedR rowR
      Context.opening paths₁ paths₂ G rows₁ rows₂ good ω b₁ b₂ b₃ (hrow ω b₁ b₂ b₃ e₁ e₂ e₃))
    hint
  -- The prover with the loop, in either format, keeps the cut of what that prover keeps.
  have hview : openView
      (rulesLoopProver₃ R paths₁ paths₂ ser serO opened₁R openedR G rows₁ rows₂ n₂ n₃)
      (loopRules G n₁ n₂ n₃ halt d₂ d₃) (loopState μ n₂ n₃) =
      openView (loopProver₃ ser serO opened₁R openedR Context.opening paths₁ paths₂ G rows₁
        rows₂ n₂ n₃) (loopRules G n₁ n₂ n₃ halt d₂ d₃) (loopState μ n₂ n₃) := rfl
  rw [hview, openView_loop_forget_eq Context.opening paths₁ paths₂ ser serO opened₁R openedR
    G rows₁ rows₂ n₁ n₂ n₃ μ good halt d₂ d₃ hgood htrim]
  have h := hint'.map (Option.map (compressView d₂ d₃))
  have e : (sim.map (Option.map
      (stageView (blake2sStageView ser serO opened₁R openedR rowR) n₁ n₂))).map
        (Option.map (compressView d₂ d₃)) =
      sim.map (Option.map (compressView d₂ d₃ ∘
        stageView (blake2sStageView ser serO opened₁R openedR rowR) n₁ n₂)) := by
    rw [PMF.map_comp, Option.map_comp_map]
  exact Eq.mp (congrArg (fun q => EventClose _ q εint) e) h

/-- A passing view of the prover with the loop belongs to an attempt that went on after its
first two stages. Conditional on `hgood` and `htrim`. -/
theorem rulesLoopProver₃_go (good : Blake2sView₃ h₁ h₂ → Bool) (halt : List (M × Block) → Bool)
    (hgood : ∀ ω (b₁ b₂ b₃ : List Block),
      good ((rulesRoundsProver₃ R paths₁ paths₂ ser serO opened₁R openedR G rows₁ rows₂).view
        ω b₁ b₂ b₃) = true →
      ∀ i ≤ (b₁ ++ b₂ ++ b₃).length, halt (G.rounds ω [] ((b₁ ++ b₂ ++ b₃).take i)) = false)
    (htrim : ∀ a c v, good (Blake2sView₃.trim a c v) = good v)
    (ω : Ω × (Fin n₂ → Block) × (Fin n₃ → Block)) (b₁ b₂ b₃ : List Block)
    (hg : good ((rulesLoopProver₃ R paths₁ paths₂ ser serO opened₁R openedR G rows₁ rows₂ n₂
      n₃).view ω b₁ b₂ b₃) = true) :
    (!halt (G.rounds ω.1 [] b₁)) = true ∧ (!halt (G.rounds ω.1 [] (b₁ ++ b₂))) = true := by
  have hg' : good ((blake2sRoundsProver₃ ser serO opened₁R openedR Context.opening paths₁
      paths₂ G rows₁ rows₂).view ω.1 b₁ (completeTape ω.2.1 b₂ : List Block)
        (completeTape ω.2.2 b₃ : List Block)) = true :=
    ((htrim _ _ _).symm.trans (congrArg good (loopProver₃_view ser serO opened₁R openedR
      Context.opening paths₁ paths₂ G rows₁ rows₂ n₂ n₃ ω b₁ b₂ b₃)).symm).trans hg
  have hX : ∀ X Y : List Block,
      X ++ Y = b₁ ++ completeTape ω.2.1 b₂ ++ completeTape ω.2.2 b₃ →
      halt (G.rounds ω.1 [] X) = false := by
    intro X Y e
    have h := hgood ω.1 _ _ _ hg' X.length (by rw [← e, List.length_append]; omega)
    rwa [← e, List.take_left' rfl] at h
  have e₁ := hX b₁ (completeTape ω.2.1 b₂ ++ completeTape ω.2.2 b₃)
    (List.append_assoc _ _ _).symm
  have e₂ := hX (b₁ ++ b₂) ((List.ofFn ω.2.1).drop b₂.length ++ completeTape ω.2.2 b₃)
    (by simp only [completeTape, List.append_assoc])
  exact ⟨by rw [e₁]; rfl, by rw [e₂]; rfl⟩

/-- The hashed prover with a loop and with searches, in the format of the rules `R`:
`weaveProver₃` of the columns, messages and positions of `rulesLoopProver₃`, for the schedules
`st₁`, `st₂`, `st₃`. It reads the blocks of the `coin` rounds only. -/
def workLoopProver₃ (st₁ st₂ st₃ : List (WStep Block)) :
    FSProver₃ (blake2sLayoutFormat₃ (R.layout h₁ h₂) paths₁ paths₂)
      (Ω × (Fin n₂ → Block) × (Fin n₃ → Block)) :=
  weaveProver₃ st₁ st₂ st₃ R paths₁ paths₂ (fun ω => rows₁ ω.1) (fun ω b₁ => rows₂ ω.1 b₁)
    (fun ω bs => ser (G.msg ω.1 bs))
    (fun ω (b₁ bs : List Block) => ser (G.msg ω.1 (b₁ ++ bs)))
    (fun ω (b₁ b₂ bs : List Block) => headMsg serO ser G ω.1 (b₁ ++ completeTape ω.2.1 b₂) bs)
    (fun ω (b₁ b₂ : List Block) =>
      opened₁R (G.rounds ω.1 [] b₁) (G.rounds ω.1 b₁ (completeTape ω.2.1 b₂)))
    (fun ω (b₁ b₂ b₃ : List Block) =>
      openedR (G.rounds ω.1 [] b₁) (G.rounds ω.1 b₁ (completeTape ω.2.1 b₂))
        (G.rounds ω.1 (b₁ ++ completeTape ω.2.1 b₂) (completeTape ω.2.2 b₃))
        (G.last ω.1 (b₁ ++ completeTape ω.2.1 b₂ ++ completeTape ω.2.2 b₃)))

end Loop

/-! ## The interactive statement with one round for each squeeze -/

section Squeeze

variable {M Z Ω : Type} {h₁ h₂ k : ℕ} (R : Rules₃)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
  (ser serO : Option M × Bool → List UInt8)
  (opened₁R : List ((Option M × Bool) × Block) → List ((Option M × Bool) × Block) →
    Finset (Fin (2 ^ h₁ + 2 ^ h₂)))
  (openedR : List ((Option M × Bool) × Block) → List ((Option M × Bool) × Block) →
    List ((Option M × Bool) × Block) → Z → Finset (Fin (2 ^ h₁ + 2 ^ h₂)))
  (rowR : List ((Option M × Bool) × Block) → List ((Option M × Bool) × Block) →
    List ((Option M × Bool) × Block) → Z → Fin (2 ^ h₁ + 2 ^ h₂) → List F128)
  (G : Rounds.Prover Ω (Fin k → Block) M Z) (halt : List (M × (Fin k → Block)) → Bool)
  (ws₁ ws₂ ws₃ : List ℕ)
  (rows₁ : Ω × (Fin (ws₁ ++ ws₂ ++ ws₃).length → Fin k → Block) → Fin (2 ^ h₁) → List F128)
  (rows₂ : Ω × (Fin (ws₁ ++ ws₂ ++ ws₃).length → Fin k → Block) → List Block →
    Fin (2 ^ h₂) → List F128)

/-- **The interactive statement of the hashed prover with one round for each squeeze and a loop, in
the format of any rules, from the interleaved game of the groups.** What `forgetView good` keeps of
the view of an attempt of `rulesLoopProver₃` of the game of the squeezes is within `εint` of `simR`
on uniform randomness, read by `Rounds.splitView` and `blake2sStageView` and cut by `compressView`.
Conditional on `hk`, `hsplit`, `hgoodG`, `hgoodP`, `htrim`, `hrow` and `hint`. -/
theorem rulesLoopProver₃_squeeze_forget_close (hk : ∀ w ∈ ws₁ ++ ws₂ ++ ws₃, w ≤ k)
    (μ : PMF Ω) {R' : Type} [Fintype R'] [Nonempty R']
    (simR : R' → Option (Rounds.View M (Fin k → Block) Z))
    (good : Blake2sView₃ h₁ h₂ → Bool) (gG : Rounds.View M (Fin k → Block) Z → Bool)
    (d₂ d₃ : List Block → Bool)
    (hsplit : ∀ ω (cs : List (Fin k → Block)), cs.length = (ws₁ ++ ws₂ ++ ws₃).length →
      good (stageView (blake2sStageView ser serO opened₁R openedR rowR) ws₁.sum ws₂.sum
        (Rounds.splitView halt (ws₁ ++ ws₂ ++ ws₃) (G.view ω cs))) = gG (G.view ω cs))
    (hgoodG : ∀ ω (cs : List (Fin k → Block)), cs.length = (ws₁ ++ ws₂ ++ ws₃).length →
      gG (G.view ω cs) = true →
      ∀ i ≤ cs.length, halt (G.rounds ω [] (cs.take i)) = false)
    (hgoodP : ∀ (ω : Ω × (Fin (ws₁ ++ ws₂ ++ ws₃).length → Fin k → Block))
      (b₁ b₂ b₃ : List Block),
      good ((rulesRoundsProver₃ R paths₁ paths₂ ser serO opened₁R openedR
        (G.squeeze halt (ws₁ ++ ws₂ ++ ws₃)) rows₁ rows₂).view ω b₁ b₂ b₃) = true →
      ∀ i ≤ (Rounds.regroup (ws₁ ++ ws₂ ++ ws₃) (List.ofFn ω.2) (b₁ ++ b₂ ++ b₃)).length,
        halt (G.rounds ω.1 []
          ((Rounds.regroup (ws₁ ++ ws₂ ++ ws₃) (List.ofFn ω.2) (b₁ ++ b₂ ++ b₃)).take i)) =
            false)
    (htrim : ∀ a c v, good (Blake2sView₃.trim a c v) = good v)
    (hrow : ∀ (ω : Ω × (Fin (ws₁ ++ ws₂ ++ ws₃).length → Fin k → Block))
      (b₁ b₂ b₃ : List Block), b₁.length = ws₁.sum → b₂.length = ws₂.sum →
      b₃.length = ws₃.sum →
      (good ((rulesRoundsProver₃ R paths₁ paths₂ ser serO opened₁R openedR
          (G.squeeze halt (ws₁ ++ ws₂ ++ ws₃)) rows₁ rows₂).view ω b₁ b₂ b₃) = true ∨
        good (blake2sStageView ser serO opened₁R openedR rowR
          ((G.squeeze halt (ws₁ ++ ws₂ ++ ws₃)).rounds ω [] b₁)
          ((G.squeeze halt (ws₁ ++ ws₂ ++ ws₃)).rounds ω b₁ b₂)
          ((G.squeeze halt (ws₁ ++ ws₂ ++ ws₃)).rounds ω (b₁ ++ b₂) b₃)
          ((G.squeeze halt (ws₁ ++ ws₂ ++ ws₃)).last ω (b₁ ++ b₂ ++ b₃))) = true) →
      ∀ j, (j ∈ opened₁R ((G.squeeze halt (ws₁ ++ ws₂ ++ ws₃)).rounds ω [] b₁)
            ((G.squeeze halt (ws₁ ++ ws₂ ++ ws₃)).rounds ω b₁ b₂) ∨
          j ∈ openedR ((G.squeeze halt (ws₁ ++ ws₂ ++ ws₃)).rounds ω [] b₁)
            ((G.squeeze halt (ws₁ ++ ws₂ ++ ws₃)).rounds ω b₁ b₂)
            ((G.squeeze halt (ws₁ ++ ws₂ ++ ws₃)).rounds ω (b₁ ++ b₂) b₃)
            ((G.squeeze halt (ws₁ ++ ws₂ ++ ws₃)).last ω (b₁ ++ b₂ ++ b₃))) →
        rowR ((G.squeeze halt (ws₁ ++ ws₂ ++ ws₃)).rounds ω [] b₁)
          ((G.squeeze halt (ws₁ ++ ws₂ ++ ws₃)).rounds ω b₁ b₂)
          ((G.squeeze halt (ws₁ ++ ws₂ ++ ws₃)).rounds ω (b₁ ++ b₂) b₃)
          ((G.squeeze halt (ws₁ ++ ws₂ ++ ws₃)).last ω (b₁ ++ b₂ ++ b₃)) j =
            Fin.append (rows₁ ω) (rows₂ ω b₁) j)
    {εint : ℝ≥0∞}
    (hint : EventClose
      ((G.interleaved halt (ws₁ ++ ws₂ ++ ws₃).length μ).map (Rounds.passed gG))
      ((uniform R').map simR) εint) :
    EventClose
      ((openView
        (rulesLoopProver₃ R paths₁ paths₂ ser serO opened₁R openedR
          (G.squeeze halt (ws₁ ++ ws₂ ++ ws₃)) rows₁ rows₂ ws₂.sum ws₃.sum)
        (loopRules (G.squeeze halt (ws₁ ++ ws₂ ++ ws₃)) ws₁.sum ws₂.sum ws₃.sum
          Rounds.flagStop d₂ d₃)
        (loopState (prodLaw μ (uniform (Fin (ws₁ ++ ws₂ ++ ws₃).length → Fin k → Block)))
          ws₂.sum ws₃.sum)).map (forgetView good))
      ((uniform R').map (Option.map (compressView d₂ d₃ ∘
          stageView (blake2sStageView ser serO opened₁R openedR rowR) ws₁.sum ws₂.sum) ∘
        (Option.map (Rounds.splitView halt (ws₁ ++ ws₂ ++ ws₃)) ∘ simR))) εint := by
  have hn : (ws₁ ++ ws₂ ++ ws₃).sum = ws₁.sum + ws₂.sum + ws₃.sum := by
    rw [List.sum_append, List.sum_append]
  -- The interactive statement about the game of the squeezes.
  have hS := G.squeeze_successOnly_hvzk_error_bound halt (ws₁ ++ ws₂ ++ ws₃) hk gG
    (fun v => good (stageView (blake2sStageView ser serO opened₁R openedR rowR) ws₁.sum ws₂.sum
      v)) hsplit hgoodG μ hint
  rw [hn, PMF.map_comp] at hS
  have h := rulesLoopProver₃_forget_close R paths₁ paths₂ ser serO opened₁R openedR rowR
    (G.squeeze halt (ws₁ ++ ws₂ ++ ws₃)) rows₁ rows₂ ws₁.sum ws₂.sum ws₃.sum _ _ good
    Rounds.flagStop d₂ d₃
    (fun ω b₁ b₂ b₃ hg i hi => G.squeeze_flagStop_eq_false halt (ws₁ ++ ws₂ ++ ws₃) ω
      (b₁ ++ b₂ ++ b₃) (hgoodP ω b₁ b₂ b₃ hg) i hi)
    htrim hrow hS
  rwa [PMF.map_comp] at h

/-- A passing view of the hashed prover with one round for each squeeze belongs to an attempt
that went on after its first two stages. Conditional on `hgoodP` and `htrim`. -/
theorem rulesLoopProver₃_squeeze_go (good : Blake2sView₃ h₁ h₂ → Bool)
    (d₂ d₃ : List Block → Bool)
    (hgoodP : ∀ (ω : Ω × (Fin (ws₁ ++ ws₂ ++ ws₃).length → Fin k → Block))
      (b₁ b₂ b₃ : List Block),
      good ((rulesRoundsProver₃ R paths₁ paths₂ ser serO opened₁R openedR
        (G.squeeze halt (ws₁ ++ ws₂ ++ ws₃)) rows₁ rows₂).view ω b₁ b₂ b₃) = true →
      ∀ i ≤ (Rounds.regroup (ws₁ ++ ws₂ ++ ws₃) (List.ofFn ω.2) (b₁ ++ b₂ ++ b₃)).length,
        halt (G.rounds ω.1 []
          ((Rounds.regroup (ws₁ ++ ws₂ ++ ws₃) (List.ofFn ω.2) (b₁ ++ b₂ ++ b₃)).take i)) =
            false)
    (htrim : ∀ a c v, good (Blake2sView₃.trim a c v) = good v)
    (ω : (Ω × (Fin (ws₁ ++ ws₂ ++ ws₃).length → Fin k → Block)) ×
      (Fin ws₂.sum → Block) × (Fin ws₃.sum → Block)) (b₁ b₂ b₃ : List Block)
    (hg : good ((rulesLoopProver₃ R paths₁ paths₂ ser serO opened₁R openedR
      (G.squeeze halt (ws₁ ++ ws₂ ++ ws₃)) rows₁ rows₂ ws₂.sum ws₃.sum).view ω b₁ b₂ b₃) =
        true) :
    (loopRules (G.squeeze halt (ws₁ ++ ws₂ ++ ws₃)) ws₁.sum ws₂.sum ws₃.sum Rounds.flagStop d₂
        d₃).go₁ ω b₁ = true ∧
      (loopRules (G.squeeze halt (ws₁ ++ ws₂ ++ ws₃)) ws₁.sum ws₂.sum ws₃.sum Rounds.flagStop
        d₂ d₃).go₂ ω b₁ b₂ = true :=
  rulesLoopProver₃_go R paths₁ paths₂ ser serO opened₁R openedR
    (G.squeeze halt (ws₁ ++ ws₂ ++ ws₃)) rows₁ rows₂ ws₂.sum ws₃.sum good Rounds.flagStop
    (fun ω b₁ b₂ b₃ hg i hi => G.squeeze_flagStop_eq_false halt (ws₁ ++ ws₂ ++ ws₃) ω
      (b₁ ++ b₂ ++ b₃) (hgoodP ω b₁ b₂ b₃ hg) i hi)
    htrim ω b₁ b₂ b₃ hg

end Squeeze

namespace Recovery

open Schedule LayoutS Disclosures Interactive CompactS Checks

/-! ## The interactive statement of the hashed Recovery prover -/

section Hint

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd : Type} {p : Profile} {G : Geometry} {S : Placement G}
  {header : Stmt → HC → Hd} {k : ℕ}
  (E : Decoder p Fp Fq2 Stmt HC Hd header G (Fin k → Block)) (Why : Type)
  {P : Compiled p Fp Fq2 Stmt Hd (Fin G.pins → F128)}
  (D : LayoutS.DataLayout S (DataIdx p P.witnessWords)) (piv : Fin G.pins → S.PadIdx)
  {h₁ h₂ : ℕ}
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
  (ser serO : RoundMsg (Fin G.pins → F128) (Chunk (sorts Fp Fq2)) F128 → List UInt8)
  {Kc : ColumnCode F128 G Hd (Fin G.groups → Fin k → Block) (2 ^ h₁) (2 ^ h₂)}
  (ws₁ ws₂ ws₃ : List ℕ) {Src : Source p Fp Fq2 Stmt Hd (Fin G.pins → F128)}

variable [chk : PublicCheck S] in
/-- `fullProver₃_go` for the check of a `PublicCheck`: the same statement with `Decoder.goodChk` in
place of `Decoder.good`. `fullProver₃_go` is the case `PublicCheck.pruned`. -/
theorem fullProver₃_go_chk (R : Rules₃) (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin G.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop) (hq : 0 < G.queries₁)
    (d₂ d₃ : List Block → Bool) (x : Stmt) (w : Wit)
    (ω : ((ProverTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128)) ×
      (Fin (ws₁ ++ ws₂ ++ ws₃).length → Fin k → Block)) ×
        (Fin ws₂.sum → Block) × (Fin ws₃.sum → Block)) (b₁ b₂ b₃ : List Block)
    (hg : romGood₃ h₁ h₂
      ((fullProverChk₃ E Why D piv Src Cm M₀ Sat R paths₁ paths₂ ser serO Kc ws₁ ws₂ ws₃ x w).view
        ω b₁ b₂ b₃) = true) :
    (sqRulesChk₃ E Why D piv Src Cm M₀ Sat ws₁ ws₂ ws₃ x w d₂ d₃).go₁ ω b₁ = true ∧
      (sqRulesChk₃ E Why D piv Src Cm M₀ Sat ws₁ ws₂ ws₃ x w d₂ d₃).go₂ ω b₁ b₂ = true := by
  refine rulesLoopProver₃_squeeze_go R paths₁ paths₂ (optSer ser) (optSer serO)
    (sqOpened₁ E Kc ws₁ ws₂ x) (fun _ _ _ z => lastOpenedOf Kc (firstLeaf h₁ h₂) z)
    ((wideLayoutChk E Why D piv Src Cm M₀ Sat).prover x w)
    ((wideLayoutChk E Why D piv Src Cm M₀ Sat).halt x) ws₁ ws₂ ws₃
    (fun ω => wideRows₁ (header := header) Why D Src Cm M₀ Kc x w ω.1)
    (sqRows₂ E Why D Src Cm M₀ Kc ws₁ ws₂ ws₃ x w) (romGood₃ h₁ h₂) d₂ d₃ ?_
    (fun _ _ _ => rfl) ω b₁ b₂ b₃ hg
  intro ω b₁ b₂ b₃ hg i hi
  have h : (lastOpenedOf Kc (firstLeaf h₁ h₂)
      (((wideLayoutChk E Why D piv Src Cm M₀ Sat).prover x w).last ω.1
        (Rounds.regroup (ws₁ ++ ws₂ ++ ws₃) (List.ofFn ω.2) (b₁ ++ b₂ ++ b₃)))).Nonempty :=
    of_decide_eq_true hg
  exact romLayout_halt_eq_false_chk E x w ω.1 _
    ((nonempty_lastOpenedOf_iff Kc hq _ _).mp h) i hi

/-- A passing view of `fullProver₃`, in the format of any rules, belongs to an attempt that
went on after its first two stages. Conditional on `hq`, level 1 has a query. -/
theorem fullProver₃_go (R : Rules₃) (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin G.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop) (hq : 0 < G.queries₁)
    (d₂ d₃ : List Block → Bool) (x : Stmt) (w : Wit)
    (ω : ((ProverTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128)) ×
      (Fin (ws₁ ++ ws₂ ++ ws₃).length → Fin k → Block)) ×
        (Fin ws₂.sum → Block) × (Fin ws₃.sum → Block)) (b₁ b₂ b₃ : List Block)
    (hg : romGood₃ h₁ h₂
      ((fullProver₃ E Why D piv Src Cm M₀ Sat R paths₁ paths₂ ser serO Kc ws₁ ws₂ ws₃ x w).view
        ω b₁ b₂ b₃) = true) :
    (sqRules₃ E Why D piv Src Cm M₀ Sat ws₁ ws₂ ws₃ x w d₂ d₃).go₁ ω b₁ = true ∧
      (sqRules₃ E Why D piv Src Cm M₀ Sat ws₁ ws₂ ws₃ x w d₂ d₃).go₂ ω b₁ b₂ = true :=
  fullProver₃_go_chk (chk := PublicCheck.pruned S) E Why D piv paths₁ paths₂ ser serO ws₁ ws₂ ws₃ R
    Cm M₀ Sat hq d₂ d₃ x w ω b₁ b₂ b₃ hg

variable [chk : PublicCheck S] in
/-- `fullProver₃_forget_close` for the check of a `PublicCheck`: the same statement with
`Decoder.goodChk` in place of `Decoder.good`. `fullProver₃_forget_close` is the case
`PublicCheck.pruned`. -/
theorem fullProver₃_forget_close_chk (R : Rules₃) (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin G.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀ (replay (Why := Why) P header) E.laws Sat)
    (hK : Kc.Reads E.frame) (hpos : Kc.EarlyPos) (hsq : SqueezePos E Kc ws₁ ws₂)
    (hall : ∀ x hd, ∃ f : Fin E.nh → Fin k → Block, header x (E.decH f) = hd)
    (hq : 0 < G.queries₁) (hk : ∀ w ∈ ws₁ ++ ws₂ ++ ws₃, w ≤ k)
    (hws₁ : ws₁.length = E.nh + E.np + (G.lanes₀ + 1)) (hws₂ : ws₂.length = 2)
    (hws₃ : ws₃.length = G.lanes₁ + 2) (d₂ d₃ : List Block → Bool) {x : Stmt} {w : Wit}
    (hw : Sat x w) :
    EventClose
      ((openView
        (fullProverChk₃ E Why D piv Src Cm M₀ Sat R paths₁ paths₂ ser serO Kc ws₁ ws₂ ws₃ x w)
        (sqRulesChk₃ E Why D piv Src Cm M₀ Sat ws₁ ws₂ ws₃ x w d₂ d₃)
        (loopState
          (prodLaw (prodLaw (tapes E.laws (schedule p)).prover (uniform (S.PadIdx → F128)))
            (uniform (Fin (ws₁ ++ ws₂ ++ ws₃).length → Fin k → Block))) ws₂.sum
          ws₃.sum)).map (forgetView (romGood₃ h₁ h₂)))
      ((uniform (SimRand S E)).map
        (sqSimViewChk₃ E Why D piv ser serO ws₁ ws₂ ws₃ (wideSlices E Why D hK) d₂ d₃ x)) 0 := by
  have hlen : (ws₁ ++ ws₂ ++ ws₃).length = E.nh + E.np + G.groups := by
    rw [List.length_append, List.length_append, hws₁, hws₂, hws₃]
    have := rounds_split G E.nh E.np
    omega
  -- The simulator, with the flags of the stop of the layout: they are not read.
  have hfun : sqSimViewChk₃ E Why D piv ser serO ws₁ ws₂ ws₃ (wideSlices E Why D hK) d₂ d₃ x =
      (Option.map (compressView d₂ d₃ ∘ stageView (blake2sStageView (optSer ser) (optSer serO)
        (sqOpened₁ E Kc ws₁ ws₂ x) (fun _ _ _ z => lastOpenedOf Kc (firstLeaf h₁ h₂) z)
        (fun _ _ _ z => columnOfView (wideSlices E Why D hK) z)) ws₁.sum ws₂.sum) ∘
        (Option.map (Rounds.splitView ((wideLayoutChk E Why D piv Src Cm M₀ Sat).halt x)
          (ws₁ ++ ws₂ ++ ws₃)) ∘ simAttemptChk E Why D piv x)) :=
    funext fun ρ => sqSimView₃_eq_chk E Why D piv ser serO ws₁ ws₂ ws₃ (wideSlices E Why D hK)
      ((wideLayoutChk E Why D piv Src Cm M₀ Sat).halt x) d₂ d₃ x ρ
  rw [hfun]
  refine rulesLoopProver₃_squeeze_forget_close R paths₁ paths₂
    (optSer ser) (optSer serO) (sqOpened₁ E Kc ws₁ ws₂ x)
    (fun _ _ _ z => lastOpenedOf Kc (firstLeaf h₁ h₂) z)
    (fun _ _ _ z => columnOfView (wideSlices E Why D hK) z)
    ((wideLayoutChk E Why D piv Src Cm M₀ Sat).prover x w)
    ((wideLayoutChk E Why D piv Src Cm M₀ Sat).halt x) ws₁ ws₂ ws₃
    (fun ω => wideRows₁ (header := header) Why D Src Cm M₀ Kc x w ω.1)
    (sqRows₂ E Why D Src Cm M₀ Kc ws₁ ws₂ ws₃ x w) hk _ (simAttemptChk E Why D piv x)
    (romGood₃ h₁ h₂) (fun v => v.2.isSome) d₂ d₃ ?_ ?_ ?_ (fun _ _ _ => rfl) ?_ ?_
  · -- The test on a view of the format reads whether the response is a view.
    intro ω cs _
    rw [Bool.eq_iff_iff]
    change decide (lastOpenedOf Kc (firstLeaf h₁ h₂) _).Nonempty = true ↔ _
    rw [decide_eq_true_eq]
    exact nonempty_lastOpenedOf_iff Kc hq _ _
  · intro ω cs _ hg i hi
    exact romLayout_halt_eq_false_chk E x w ω cs hg i hi
  · intro ω b₁ b₂ b₃ hg i hi
    have h : (lastOpenedOf Kc (firstLeaf h₁ h₂)
        (((wideLayoutChk E Why D piv Src Cm M₀ Sat).prover x w).last ω.1
          (Rounds.regroup (ws₁ ++ ws₂ ++ ws₃) (List.ofFn ω.2) (b₁ ++ b₂ ++ b₃)))).Nonempty :=
      of_decide_eq_true hg
    exact romLayout_halt_eq_false_chk E x w ω.1 _
      ((nonempty_lastOpenedOf_iff Kc hq _ _).mp h) i hi
  · rintro ⟨ω, sh⟩ b₁ b₂ b₃ hb₁ hb₂ hb₃ hg j hj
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
  · have hcap :=
      recovery_wide_rounds_successOnly_hvzk_chk_error_bound E Why D piv Src Cm M₀ Sat TF hall hw
    rw [romLayout_simLaw_eq_simAttempt_chk E D piv _ Sat x] at hcap
    rw [hlen]
    exact hcap

/-- **The interactive statement of the hashed Recovery prover, in the format of any rules.** For
every pair of `Sat`, what `forgetView (romGood₃ h₁ h₂)` keeps of the view of an attempt of
`fullProver₃`, with the stop rules `sqRules₃` and uniform shadow tapes, has the law of `sqSimView₃`
on uniform randomness: the error is `0`. The view does not depend on the rules `R`.

Conditional on `TF`, `hK`, `hpos`, `hsq`, `hall`, `hq`, `hk`, `hws₁`, `hws₂` and `hws₃` of
that theorem. -/
theorem fullProver₃_forget_close (R : Rules₃) (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin G.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀ (replay (Why := Why) P header) E.laws Sat)
    (hK : Kc.Reads E.frame) (hpos : Kc.EarlyPos) (hsq : SqueezePos E Kc ws₁ ws₂)
    (hall : ∀ x hd, ∃ f : Fin E.nh → Fin k → Block, header x (E.decH f) = hd)
    (hq : 0 < G.queries₁) (hk : ∀ w ∈ ws₁ ++ ws₂ ++ ws₃, w ≤ k)
    (hws₁ : ws₁.length = E.nh + E.np + (G.lanes₀ + 1)) (hws₂ : ws₂.length = 2)
    (hws₃ : ws₃.length = G.lanes₁ + 2) (d₂ d₃ : List Block → Bool) {x : Stmt} {w : Wit}
    (hw : Sat x w) :
    EventClose
      ((openView
        (fullProver₃ E Why D piv Src Cm M₀ Sat R paths₁ paths₂ ser serO Kc ws₁ ws₂ ws₃ x w)
        (sqRules₃ E Why D piv Src Cm M₀ Sat ws₁ ws₂ ws₃ x w d₂ d₃)
        (loopState
          (prodLaw (prodLaw (tapes E.laws (schedule p)).prover (uniform (S.PadIdx → F128)))
            (uniform (Fin (ws₁ ++ ws₂ ++ ws₃).length → Fin k → Block))) ws₂.sum
          ws₃.sum)).map (forgetView (romGood₃ h₁ h₂)))
      ((uniform (SimRand S E)).map
        (sqSimView₃ E Why D piv ser serO ws₁ ws₂ ws₃ (wideSlices E Why D hK) d₂ d₃ x)) 0 :=
  fullProver₃_forget_close_chk (chk := PublicCheck.pruned S) E Why D piv paths₁ paths₂ ser serO ws₁
    ws₂ ws₃ R Cm M₀ Sat TF hK hpos hsq hall hq hk hws₁ hws₂ hws₃ d₂ d₃ hw

end Hint

/-! ## The prover and the simulator with searches -/

section Model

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
  (Sat : Stmt → Wit → Prop) {h₁ h₂ : ℕ} (R : Rules₃)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
  (ser serO : RoundMsg (Fin G.pins → F128) (Chunk (sorts Fp Fq2)) F128 → List UInt8)
  (Kc : ColumnCode F128 G Hd (Fin G.groups → Fin k → Block) (2 ^ h₁) (2 ^ h₂))
  (ws₁ ws₂ ws₃ : List ℕ) (st₁ st₂ st₃ : List (WStep Block))

variable [chk : PublicCheck S] in
/-- `workProver₃` with `Decoder.goodChk`, the check of a `PublicCheck`, in place of `Decoder.good`.
`workProver₃` is the case `PublicCheck.pruned`. -/
noncomputable def workProverChk₃ (x : Stmt) (w : Wit) :
    FSProver₃ (blake2sLayoutFormat₃ (R.layout h₁ h₂) paths₁ paths₂)
      (((ProverTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128)) ×
        (Fin (ws₁ ++ ws₂ ++ ws₃).length → Fin k → Block)) ×
          (Fin ws₂.sum → Block) × (Fin ws₃.sum → Block)) :=
  workLoopProver₃ R paths₁ paths₂ (optSer ser) (optSer serO) (sqOpened₁ E Kc ws₁ ws₂ x)
    (fun _ _ _ z => lastOpenedOf Kc (firstLeaf h₁ h₂) z)
    (((wideLayoutChk E Why D piv Src Cm M₀ Sat).prover x w).squeeze
      ((wideLayoutChk E Why D piv Src Cm M₀ Sat).halt x) (ws₁ ++ ws₂ ++ ws₃))
    (fun ω => wideRows₁ (header := header) Why D Src Cm M₀ Kc x w ω.1)
    (sqRows₂ E Why D Src Cm M₀ Kc ws₁ ws₂ ws₃ x w) ws₂.sum ws₃.sum st₁ st₂ st₃

/-- **The hashed prover of a table model with each squeeze hashed by itself and with
searches, in the format of a layout by rules.** `workLoopProver₃` for the game of the squeezes
of `wideLayout`: the columns, messages and positions of `fullProver₃` at the blocks of the `coin`
rounds of the schedules `st₁`, `st₂`, `st₃`, with the message at the first round of a `coin`
step, and the empty message at its later rounds and in a search. Its queries are those of the
rules `R`. -/
noncomputable def workProver₃ (x : Stmt) (w : Wit) :
    FSProver₃ (blake2sLayoutFormat₃ (R.layout h₁ h₂) paths₁ paths₂)
      (((ProverTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128)) ×
        (Fin (ws₁ ++ ws₂ ++ ws₃).length → Fin k → Block)) ×
          (Fin ws₂.sum → Block) × (Fin ws₃.sum → Block)) :=
  workProverChk₃ (chk := PublicCheck.pruned S) E Why D piv Src Cm M₀ Sat R paths₁ paths₂ ser serO Kc
    ws₁ ws₂ ws₃ st₁ st₂ st₃ x w

variable {Kc}
  (Rd : ColumnReader Kc E.frame fun pub => D.extend ((replay (Why := Why) P header).query pub))

variable [chk : PublicCheck S] in
/-- `workSimView₃` with `Decoder.goodChk`, the check of a `PublicCheck`, in place of `Decoder.good`.
`workSimView₃` is the case `PublicCheck.pruned`. -/
def workSimViewChk₃ (d₂ d₃ : List Block → Bool) (K₁ K₂ K₃ : ℕ) (x : Stmt)
    (ρ : SimRand S E × Tapes₃ Block K₁ K₂ K₃) : Option (Blake2sView₃ h₁ h₂) :=
  weaveSim st₁ st₂ st₃ ws₁.sum ws₂.sum ws₃.sum
    (sqSimViewChk₃ E Why D piv ser serO ws₁ ws₂ ws₃ Rd d₂ d₃ x) ρ

/-- **The simulator of one attempt of the hashed Recovery proof with searches**, as a function
of the statement and its randomness: `sqSimView₃` on the randomness of the attempt without
searches, and `weaveView` on three tapes of `K₁`, `K₂` and `K₃` blocks. The lead blocks of
every step and the seed and the answers of every search are blocks of these tapes, cut where
the schedule accepts or reaches the cap. It reads neither the witness nor the model. -/
def workSimView₃ (d₂ d₃ : List Block → Bool) (K₁ K₂ K₃ : ℕ) (x : Stmt)
    (ρ : SimRand S E × Tapes₃ Block K₁ K₂ K₃) : Option (Blake2sView₃ h₁ h₂) :=
  workSimViewChk₃ (chk := PublicCheck.pruned S) E Why D piv ser serO ws₁ ws₂ ws₃ st₁ st₂ st₃ Rd d₂
    d₃ K₁ K₂ K₃ x ρ

end Model

end Recovery

end PQZcash.Hinoki.ZK
