module

public import PQZcash.Hinoki.ZK.Blake2sForget
public import PQZcash.Hinoki.ZK.FiatShamirBridge

@[expose] public section

/-!
# The bridge from a game in rounds, over BLAKE2s

`FiatShamirBridge.lean` turns a prover in rounds into an `FSProver` of an abstract format. This
file does it for the format of `Blake2sFormat.lean` and proves that the result is `blake2sProver`.
So the retry theorem of `Blake2sForget.lean` holds with its interactive hypothesis stated about
the interleaved game.

## Objects

* The messages of the game are byte strings and its challenges are 32-byte blocks. The final
  response is a `Blake2sFinal`: the opened positions and the columns at these positions.
* `blake2sReading` reads a view in rounds as a `Blake2sView`: the messages, the blocks, and the
  final response. The transcript input of a round is `Transcript.sampleQuery` of the root, the
  earlier messages and blocks, and the message of the round.
* `blake2sRounds` is the game in rounds with the messages `msg` and the opened positions
  `opened`, and `blake2sRoundProver` adds the committed columns `rows`.
  `blake2sRoundProver_fsProver` shows that its `FSProver` is `blake2sProver`.

## Result

`blake2s_rounds_fiatShamir_halt_forget_error_bound`: the hashed prover that stops when `halt`
holds of its transcript and retries up to `c` times is within `blake2sForgetBound` of the
forgetting simulator. The interactive hypothesis is that what is kept of one interleaved attempt
is within `εint` of `sim`. The scope is that of `Blake2sForget.lean`: one tree, no proof of work,
32-byte samples in every round.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp PQZcash.Fields CompPoly
open MeasureTheory
open scoped ENNReal

/-- The final response of a prover in the format of BLAKE2s: the opened positions and the columns
at these positions. -/
structure Blake2sFinal (h : ℕ) where
  /-- The opened positions. -/
  opened : Finset (Fin (2 ^ h))
  /-- The columns at the opened positions. -/
  rows : (j : Fin (2 ^ h)) → j ∈ opened → List F128

/-- The steps that rounds add to a transcript: each round absorbs its message and samples its
block. -/
def roundHist : List (List UInt8 × Block) → List Transcript.Entry
  | [] => []
  | e :: tail => .absorbed e.1 :: .sampled e.2.toList :: roundHist tail

/-- The steps of two runs of rounds, one after the other. -/
theorem roundHist_append (a b : List (List UInt8 × Block)) :
    roundHist (a ++ b) = roundHist a ++ roundHist b := by
  induction a with
  | nil => rfl
  | cons e a ih => simp [roundHist, ih]

/-- The query that samples the block of a round: the transcript has absorbed the root `r`, run
the rounds `pre`, and absorbed the message `a`. -/
def blake2sInput (ctx : Context) (r : Digest) (pre : List (List UInt8 × Block)) (a : List UInt8) :
    Context × List UInt8 :=
  (⟨ctx, .absorbed r.toList :: (roundHist pre ++ [.absorbed a])⟩ : Transcript).sampleQuery 32

/-- The queries of a view of the format are the inputs of its rounds. -/
theorem viewInputs_roundHist (ctx : Context) (r : Digest) (pre tail : List (List UInt8 × Block)) :
    viewInputs ctx (.absorbed r.toList :: roundHist pre) (tail.map Prod.fst) (tail.map Prod.snd) =
      roundInputs (blake2sInput ctx r) pre tail := by
  induction tail generalizing pre with
  | nil => rfl
  | cons e tail ih =>
    rw [List.map_cons, List.map_cons, viewInputs, roundInputs, ← ih (pre ++ [e]),
      roundHist_append]
    rfl

/-- How the format of BLAKE2s reads a view in rounds. The view of the format holds the messages,
the blocks, the opened positions and the opened columns. -/
def blake2sReading (ctx : Context) (h : ℕ)
    (paths : List (List Digest) → Finset (Fin (2 ^ h)) → List Digest) :
    RoundReading (blake2sFormat ctx h paths) (List UInt8) (Blake2sFinal h) where
  toView v := ⟨v.1.map Prod.fst, v.1.map Prod.snd, v.2.opened, v.2.rows⟩
  input := blake2sInput ctx
  coins_toView _ := rfl
  inputs_toView r v := viewInputs_roundHist ctx r [] v.1

variable {h : ℕ} {Ω : Type}

/-- The steps of the rounds of a prover are `roundEntries` of its messages. -/
theorem roundHist_rounds {Z : Type*} (G : Rounds.Prover Ω Block (List UInt8) Z) (ω : Ω)
    (pre tail : List Block) :
    roundHist (G.rounds ω pre tail) = roundEntries (G.msg ω) pre tail := by
  induction tail generalizing pre with
  | nil => rfl
  | cons b tail ih => rw [Rounds.Prover.rounds, roundHist, roundEntries, ih]

/-- The messages of the rounds of a prover are `msgsFrom`. -/
theorem map_fst_rounds {Z : Type*} (G : Rounds.Prover Ω Block (List UInt8) Z) (ω : Ω)
    (pre tail : List Block) :
    (G.rounds ω pre tail).map Prod.fst = msgsFrom (G.msg ω) pre tail := by
  induction tail generalizing pre with
  | nil => rfl
  | cons b tail ih => rw [Rounds.Prover.rounds, List.map_cons, msgsFrom, ih]

/-- The game in rounds of a prover in the format of BLAKE2s. `msg ω bs` is the message after the
blocks `bs`. The final response is the positions `opened ω bs` with the committed columns there. -/
def blake2sRounds (rows : Ω → Fin (2 ^ h) → List F128) (msg : Ω → List Block → List UInt8)
    (opened : Ω → List Block → Finset (Fin (2 ^ h))) :
    Rounds.Prover Ω Block (List UInt8) (Blake2sFinal h) where
  msg := msg
  last ω bs := ⟨opened ω bs, fun j _ => rows ω j⟩

/-- A prover in rounds in the format of BLAKE2s: `blake2sRounds` with the committed
columns `rows`. -/
def blake2sRoundProver (ctx : Context) (h : ℕ)
    (paths : List (List Digest) → Finset (Fin (2 ^ h)) → List Digest)
    (rows : Ω → Fin (2 ^ h) → List F128) (msg : Ω → List Block → List UInt8)
    (opened : Ω → List Block → Finset (Fin (2 ^ h))) :
    RoundProver (blake2sFormat ctx h paths) (blake2sReading ctx h paths) Ω where
  toProver := blake2sRounds rows msg opened
  rows := rows
  openedRow_view _ _ _ _ := rfl

/-- Two provers of one format with the same columns, inputs and views are equal. -/
theorem FSProver.ext' {ι : Type} {spec : OracleSpec.{0, 0, 0} ι} {τ ℓ : ι}
    {Salt Row V Tr R Out : Type} {m : ℕ} {F : FSFormat spec τ ℓ Salt Row V Tr R Out m}
    {P Q : FSProver F Ω} (h₁ : P.rows = Q.rows) (h₂ : P.next = Q.next) (h₃ : P.view = Q.view) :
    P = Q := by
  cases P
  cases Q
  simp only at h₁ h₂ h₃
  subst h₁ h₂ h₃
  rfl

section Prover

variable (ctx : Context) (paths : List (List Digest) → Finset (Fin (2 ^ h)) → List Digest)
  (rows : Ω → Fin (2 ^ h) → List F128) (msg : Ω → List Block → List UInt8)
  (opened : Ω → List Block → Finset (Fin (2 ^ h)))

/-- **The prover in rounds gives `blake2sProver`.** The `FSProver` that `RoundProver.fsProver`
builds from `blake2sRoundProver` is the prover of `Blake2sFormat.lean` with the same columns,
messages and opened positions. -/
theorem blake2sRoundProver_fsProver :
    (blake2sRoundProver ctx h paths rows msg opened).fsProver =
      blake2sProver ctx h paths rows msg opened := by
  refine FSProver.ext' rfl ?_ ?_
  · funext ω r bs
    exact congrArg
      (fun hist => (⟨ctx, .absorbed r.toList :: (hist ++ [.absorbed (msg ω bs)])⟩ :
        Transcript).sampleQuery 32)
      (roundHist_rounds (blake2sRounds rows msg opened) ω [] bs)
  · funext ω bs
    exact congrArg₂ (fun a b => (⟨a, b, opened ω bs, fun j _ => rows ω j⟩ : Blake2sView h))
      (map_fst_rounds (blake2sRounds rows msg opened) ω [] bs)
      ((blake2sRounds rows msg opened).map_snd_rounds ω [] bs)

variable {Aux β : Type}

/-- **Fiat–Shamir with retries over BLAKE2s, from the interleaved interactive game.**
`blake2s_fiatShamir_halt_forget_error_bound` with its interactive hypothesis stated about the
game that is played round by round: what a success-only publication keeps of one interleaved
attempt of `blake2sRounds`, with the public stop `halt`, is within `εint` of `sim`. The
simulated game runs `fsForgetSim` on `sim` read as a `Blake2sView`. The error is
`blake2sForgetBound`. Conditional on `hint`, on `hgood` (a passing view belongs to a run that did
not stop), on the bound `hmsg` on the length of a message, and on the budgets. -/
theorem blake2s_rounds_fiatShamir_halt_forget_error_bound
    (hmsg : ∀ ω bs, (msg ω bs).length < 2 ^ 64) (n c : ℕ) (μ : PMF Ω)
    (sim : PMF (Option (Rounds.View (List UInt8) Block (Blake2sFinal h))))
    (good : Blake2sView h → Bool) (halt : List (List UInt8 × Block) → Bool)
    (hgood : ∀ ω bs, good ((blake2sReading ctx h paths).toView
        ((blake2sRounds rows msg opened).view ω bs)) = true →
      ∀ i < bs.length, halt ((blake2sRounds rows msg opened).rounds ω [] (bs.take i)) = false)
    {εint : ℝ≥0∞}
    (hint : EventClose
      (((blake2sRounds rows msg opened).interleaved halt n μ).map
        (Rounds.passed fun v => good ((blake2sReading ctx h paths).toView v))) sim εint)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sProof → Aux → Blake2sComp β}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃) :
    EventClose
      (fsHaltRealGame (blake2sProver ctx h paths rows msg opened) n c μ good
        ((blake2sRoundProver ctx h paths rows msg opened).fsHalt halt) pre post)
      (fsForgetSimGame (blake2sFormat ctx h paths) c
        (sim.map (Option.map (blake2sReading ctx h paths).toView)) pre post)
      (blake2sForgetBound h n c q₁ q₃ εint) := by
  have hint' := hint_of_interleaved (blake2sRoundProver ctx h paths rows msg opened) n μ good halt
    hgood hint
  have hgood' : ∀ ω bs,
      good ((blake2sRoundProver ctx h paths rows msg opened).fsProver.view ω bs) = true →
      ∀ i < bs.length,
        (blake2sRoundProver ctx h paths rows msg opened).fsHalt halt ω (bs.take i) = false := hgood
  rw [blake2sRoundProver_fsProver] at hint' hgood'
  exact blake2s_fiatShamir_halt_forget_error_bound ctx paths rows msg opened hmsg n c μ _ good _
    hgood' hint' hpre hpost

end Prover

end PQZcash.Hinoki.ZK
