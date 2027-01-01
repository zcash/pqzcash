module

public import PQZcash.Hinoki.ZK.WorkChainsFirst
public import PQZcash.Hinoki.ZK.RecoveryRomFullWork

@[expose] public section

/-!
# The random-oracle endpoint of Recovery with proofs of work, in the order of the Rust

`RecoveryRomFullWork.lean` states the random-oracle endpoint of Recovery for a layout with
several chains and searches, with the message of the prover absorbed at the `coin` step, after
the search that precedes it. This file states it in the order of the Rust: the message is sent
and absorbed before that search.

* `workLoopProverAt₃`, `Recovery.workProverChkAt₃`: `workLoopProver₃` and
  `Recovery.workProverChk₃` with `weaveProverAt₃` for `weaveProver₃`: the prover sends at the
  rounds `due₁`, `due₂`, `due₃`.
* `Recovery.recovery_model_rom_first_work_run_successOnly_finite_security`: the endpoint
  `recovery_model_rom_full_work_run_successOnly_finite_security` for the prover that sends at
  the rounds `firstAt`, in any valid layout, with the same bound and the same hypotheses.
* `Recovery.recovery_model_rom_atFirst_work_run_successOnly_finite_security`: this at a layout
  `L.atFirst f₁ f₂ f₃`, the order of the Rust.

## What is not claimed

This is the endpoint of the table model with `TableFacts` only. The corollaries for the model of
the Pallas side, the decoder of the Rust, the profiles and the composed statements are stated
for the order with the message at the `coin` step and are not restated here;
`KeyRomFirstUpper.lean` states the profile of the key switch in this order, and
`TraceRefinement/Internal/ComposedFirstUpper.lean` one publication at it. The prover is the
designed one with the placement S, not the prover of the Rust: `MatchesPublication` is not
proved, and is false for the model until the other differences that
`notes/message-before-search.md` lists are removed. The view is success-only, and nothing is
said about the probability that an attempt passes.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp PQZcash.Fields CompPoly
open MeasureTheory
open scoped ENNReal

section Loop

variable {M Z Ω : Type} {h₁ h₂ : ℕ} (R : Rules₃)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
  (ser serO : M → List UInt8)
  (opened₁R : List (M × Block) → List (M × Block) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)))
  (openedR : List (M × Block) → List (M × Block) → List (M × Block) → Z →
    Finset (Fin (2 ^ h₁ + 2 ^ h₂)))
  (G : Rounds.Prover Ω Block M Z) (rows₁ : Ω → Fin (2 ^ h₁) → List F128)
  (rows₂ : Ω → List Block → Fin (2 ^ h₂) → List F128) (n₂ n₃ : ℕ)

/-- `workLoopProver₃` for a prover that sends at the rounds `due₁`, `due₂`, `due₃`:
`weaveProverAt₃` of the columns, messages and positions of `rulesLoopProver₃`, for the
schedules `st₁`, `st₂`, `st₃`. At `gateAt` it is `workLoopProver₃`
(`workLoopProverAt₃_gateAt`). -/
def workLoopProverAt₃ (due₁ due₂ due₃ : List Block → Bool) (st₁ st₂ st₃ : List (WStep Block)) :
    FSProver₃ (blake2sLayoutFormat₃ (R.layout h₁ h₂) paths₁ paths₂)
      (Ω × (Fin n₂ → Block) × (Fin n₃ → Block)) :=
  weaveProverAt₃ due₁ due₂ due₃ st₁ st₂ st₃ R paths₁ paths₂ (fun ω => rows₁ ω.1)
    (fun ω b₁ => rows₂ ω.1 b₁) (fun ω bs => ser (G.msg ω.1 bs))
    (fun ω (b₁ bs : List Block) => ser (G.msg ω.1 (b₁ ++ bs)))
    (fun ω (b₁ b₂ bs : List Block) => headMsg serO ser G ω.1 (b₁ ++ completeTape ω.2.1 b₂) bs)
    (fun ω (b₁ b₂ : List Block) =>
      opened₁R (G.rounds ω.1 [] b₁) (G.rounds ω.1 b₁ (completeTape ω.2.1 b₂)))
    (fun ω (b₁ b₂ b₃ : List Block) =>
      openedR (G.rounds ω.1 [] b₁) (G.rounds ω.1 b₁ (completeTape ω.2.1 b₂))
        (G.rounds ω.1 (b₁ ++ completeTape ω.2.1 b₂) (completeTape ω.2.2 b₃))
        (G.last ω.1 (b₁ ++ completeTape ω.2.1 b₂ ++ completeTape ω.2.2 b₃)))

/-- At the gates, `workLoopProverAt₃` is `workLoopProver₃`. -/
theorem workLoopProverAt₃_gateAt (st₁ st₂ st₃ : List (WStep Block)) :
    workLoopProverAt₃ R paths₁ paths₂ ser serO opened₁R openedR G rows₁ rows₂ n₂ n₃ (gateAt st₁)
        (gateAt st₂) (gateAt st₃) st₁ st₂ st₃ =
      workLoopProver₃ R paths₁ paths₂ ser serO opened₁R openedR G rows₁ rows₂ n₂ n₃ st₁ st₂
        st₃ := by
  simp only [workLoopProverAt₃, workLoopProver₃, weaveProverAt₃_gateAt]

end Loop

namespace Recovery

open Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder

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
/-- `workProverChk₃` for a prover that sends at the rounds `due₁`, `due₂`, `due₃`: the columns,
messages and positions of the hashed prover of the table model at the blocks of the `coin`
rounds of the schedules, with the message of the prover before the next block of the game sent
at a due round, and the empty message at the other rounds. -/
noncomputable def workProverChkAt₃ (due₁ due₂ due₃ : List Block → Bool) (x : Stmt) (w : Wit) :
    FSProver₃ (blake2sLayoutFormat₃ (R.layout h₁ h₂) paths₁ paths₂)
      (((ProverTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128)) ×
        (Fin (ws₁ ++ ws₂ ++ ws₃).length → Fin k → Block)) ×
          (Fin ws₂.sum → Block) × (Fin ws₃.sum → Block)) :=
  workLoopProverAt₃ R paths₁ paths₂ (optSer ser) (optSer serO) (sqOpened₁ E Kc ws₁ ws₂ x)
    (fun _ _ _ z => lastOpenedOf Kc (firstLeaf h₁ h₂) z)
    (((wideLayoutChk E Why D piv Src Cm M₀ Sat).prover x w).squeeze
      ((wideLayoutChk E Why D piv Src Cm M₀ Sat).halt x) (ws₁ ++ ws₂ ++ ws₃))
    (fun ω => wideRows₁ (header := header) Why D Src Cm M₀ Kc x w ω.1)
    (sqRows₂ E Why D Src Cm M₀ Kc ws₁ ws₂ ws₃ x w) ws₂.sum ws₃.sum due₁ due₂ due₃ st₁ st₂ st₃

variable [chk : PublicCheck S] in
/-- At the gates, `workProverChkAt₃` is `workProverChk₃`, the prover of the endpoints with the
message at the `coin` step. -/
theorem workProverChkAt₃_gateAt (x : Stmt) (w : Wit) :
    workProverChkAt₃ E Why D piv Src Cm M₀ Sat R paths₁ paths₂ ser serO Kc ws₁ ws₂ ws₃ st₁ st₂
        st₃ (gateAt st₁) (gateAt st₂) (gateAt st₃) x w =
      workProverChk₃ E Why D piv Src Cm M₀ Sat R paths₁ paths₂ ser serO Kc ws₁ ws₂ ws₃ st₁ st₂
        st₃ x w := by
  simp only [workProverChkAt₃, workProverChk₃, workLoopProverAt₃_gateAt]

variable {Kc}
  (Rd : ColumnReader Kc E.frame fun pub => D.extend ((replay (Why := Why) P header).query pub))

variable [chk : PublicCheck S] in
/-- `workSimViewChk₃` for a prover that sends at the rounds `due₁`, `due₂`, `due₃`: the
simulator `sqSimViewChk₃` of the attempt without searches, and the simulator of the searches
`weaveViewAt` on three tapes of `K₁`, `K₂` and `K₃` blocks. It reads neither the witness nor
the model. At `gateAt` it is `workSimViewChk₃` (`workSimViewChkAt₃_gateAt`). -/
def workSimViewChkAt₃ (due₁ due₂ due₃ : List Block → Bool) (d₂ d₃ : List Block → Bool)
    (K₁ K₂ K₃ : ℕ) (x : Stmt) (ρ : SimRand S E × Tapes₃ Block K₁ K₂ K₃) :
    Option (Blake2sView₃ h₁ h₂) :=
  weaveSimAt due₁ due₂ due₃ st₁ st₂ st₃ ws₁.sum ws₂.sum ws₃.sum
    (sqSimViewChk₃ E Why D piv ser serO ws₁ ws₂ ws₃ Rd d₂ d₃ x) ρ

omit [Fintype Fp] [Fintype Fq2] in
variable [chk : PublicCheck S] in
/-- At the gates, `workSimViewChkAt₃` is `workSimViewChk₃`, the simulator of the endpoints with
the message at the `coin` step. -/
theorem workSimViewChkAt₃_gateAt (d₂ d₃ : List Block → Bool) (K₁ K₂ K₃ : ℕ) (x : Stmt) :
    workSimViewChkAt₃ E Why D piv ser serO ws₁ ws₂ ws₃ st₁ st₂ st₃ Rd (gateAt st₁) (gateAt st₂)
        (gateAt st₃) d₂ d₃ K₁ K₂ K₃ x =
      workSimViewChk₃ E Why D piv ser serO ws₁ ws₂ ws₃ st₁ st₂ st₃ Rd d₂ d₃ K₁ K₂ K₃ x := by
  funext ρ
  simp only [workSimViewChkAt₃, workSimViewChk₃, weaveSimAt_gateAt]

end Model

section Endpoint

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
  (ws₁ ws₂ ws₃ : List ℕ) {Aux β : Type} {Src : Source p Fp Fq2 Stmt Hd (Fin G.pins → F128)}

/-- **Zero knowledge of the designed prover with retries, in the random-oracle model, over a
transcript with several chains and proofs of work, in the order of the Rust: the message is
absorbed before the search.** The statement of
`recovery_model_rom_full_work_run_successOnly_finite_security` for another real game, with the
same bound
`blake2sSaltSeedBound h₁ h₂ c q₁ q₃ +
  blake2sOpenWorkBound h₁ h₂ (ws₁.sum + K₁) (ws₂.sum + K₂) (ws₃.sum + K₃) c q₁ q₃ 0`.

The real game. The prover follows the schedules of `L`. It sends the message before a block of
the game at the first round of the stage or at the round after the block of the game before
(`firstAt`). In a layout `L₀.atFirst f₁ f₂ f₃`, valid by `WorkChainLayout.Valid.atFirst`, the
transcript absorbs there what the framer of the stage gives of it (`frameAt_atFirst`), so the
digest that a search between the two blocks hashes is the digest of a transcript that holds the
message: the order of the Rust. The statement holds for the framers of any valid layout. The
stage reads the stop of the prover without searches at these rounds. The public test
`workGoodAt` also rejects a stage that ends with a message sent and its block of the game not
read; at `firstAt` that rejects nothing more (`stageOkAt_firstAt`).

The simulated game is `sqSimView₃` and the simulator of the searches `weaveViewAt` on three
tapes. It reads neither the witness nor the model.

Conditional on the hypotheses of `recovery_model_rom_full_work_run_successOnly_finite_security`,
and on no other.

Scope. The prover is the designed one with the placement S, not the prover of the Rust at the
pinned revision. The order of message and search is one of the differences between the two that
`notes/message-before-search.md` lists, and `MatchesPublication` stays unproved. The view is
success-only: the statement says nothing about the probability that an attempt passes. -/
theorem recovery_model_rom_first_work_run_successOnly_finite_security (L : WorkChainLayout)
    (hL : L.Valid) (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin G.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀ (replay (Why := Why) P header) E.laws Sat)
    (hK : Kc.Reads E.frame) (hpos : Kc.EarlyPos) (hsq : SqueezePos E Kc ws₁ ws₂)
    (hall : ∀ x hd, ∃ f : Fin E.nh → Fin k → Block, header x (E.decH f) = hd)
    (hq : 0 < G.queries₁) (hser : ∀ m, (ser m).length < 2 ^ 64)
    (hserO : ∀ m, (serO m).length < 2 ^ 64) (hk : ∀ w ∈ ws₁ ++ ws₂ ++ ws₃, w ≤ k)
    (hws₁ : ws₁.length = E.nh + E.np + (G.lanes₀ + 1)) (hws₂ : ws₂.length = 2)
    (hws₃ : ws₃.length = G.lanes₁ + 2) (d₂ d₃ : List Block → Bool) (K₁ K₂ K₃ : ℕ)
    (hN₁ : ws₁.sum + K₁ ≤ UInt64.size) (hN₂ : ws₂.sum + K₂ ≤ UInt64.size)
    (hN₃ : ws₃.sum + K₃ ≤ UInt64.size) {x : Stmt} {w : Wit}
    (hw : Sat x w) (c : ℕ) {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sProof₃ → Aux → Blake2sComp β}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃) :
    EventClose
      (fsOpenSeededGame (κ := Blake2sOracle.rowSalts) (Sd := Digest × Digest)
        (twoSeedInput (saltBlocks h₁)) (saltBlocks h₁ + saltBlocks h₂) (blake2sSaltExpand h₁ h₂)
        (workProverChkAt₃ (chk := PublicCheck.pruned S) E Why D piv Src Cm M₀ Sat L.rules paths₁
          paths₂ ser serO Kc ws₁ ws₂ ws₃ L.st₁.steps L.st₂.steps L.st₃.steps
          (firstAt L.st₁.steps) (firstAt L.st₂.steps) (firstAt L.st₃.steps) x w)
        (weaveRulesAt (firstAt L.st₁.steps) (firstAt L.st₂.steps) (firstAt L.st₃.steps)
          L.st₁.steps L.st₂.steps L.st₃.steps
          (sqRules₃ E Why D piv Src Cm M₀ Sat ws₁ ws₂ ws₃ x w d₂ d₃) K₁ K₂ K₃) c
        (loopState
          (prodLaw (prodLaw (tapes E.laws (schedule p)).prover (uniform (S.PadIdx → F128)))
            (uniform (Fin (ws₁ ++ ws₂ ++ ws₃).length → Fin k → Block))) ws₂.sum ws₃.sum)
        (workGoodAt (firstAt L.st₁.steps) (firstAt L.st₂.steps) (firstAt L.st₃.steps)
          L.st₁.steps L.st₂.steps L.st₃.steps ws₁.sum ws₂.sum ws₃.sum K₁ K₂ K₃
          (romGood₃ h₁ h₂)) pre post)
      (fsOpenRunGame (blake2sLayoutFormat₃ (L.rules.layout h₁ h₂) paths₁ paths₂) c
        (weaveSimAt (firstAt L.st₁.steps) (firstAt L.st₂.steps) (firstAt L.st₃.steps)
          L.st₁.steps L.st₂.steps L.st₃.steps ws₁.sum ws₂.sum ws₃.sum (K₁ := K₁) (K₂ := K₂)
          (K₃ := K₃)
          (sqSimView₃ E Why D piv ser serO ws₁ ws₂ ws₃ (wideSlices E Why D hK) d₂ d₃ x)) pre
        post)
      (blake2sSaltSeedBound h₁ h₂ c q₁ q₃ +
        blake2sOpenWorkBound h₁ h₂ (ws₁.sum + K₁) (ws₂.sum + K₂) (ws₃.sum + K₃) c q₁ q₃ 0) := by
  unfold workProverChkAt₃ workLoopProverAt₃
  exact WorkChainLayout.blake2s_first_weave_seeded_open_run_forget_error_bound paths₁ paths₂ _ _
    _ _ _ _ _ L hL L.rules
    (sqRules₃ E Why D piv Src Cm M₀ Sat ws₁ ws₂ ws₃ x w d₂ d₃) K₁ K₂ K₃ hN₁ hN₂ hN₃
    (fun _ _ => length_optSer_lt hser _) (fun _ _ _ => length_optSer_lt hser _)
    (fun _ _ _ _ => length_headMsg_lt _ _ _ (fun _ _ => length_optSer_lt hser _)
      (fun _ _ => length_optSer_lt hserO _) _ _ _)
    c _ (sqSimView₃ E Why D piv ser serO ws₁ ws₂ ws₃ (wideSlices E Why D hK) d₂ d₃ x)
    (romGood₃ h₁ h₂) (romGood₃ h₁ h₂) (fun _ _ _ _ => rfl)
    (fullProver₃_go E Why D piv paths₁ paths₂ ser serO ws₁ ws₂ ws₃ L.rules Cm M₀ Sat hq d₂ d₃ x
      w)
    (fullProver₃_forget_close E Why D piv paths₁ paths₂ ser serO ws₁ ws₂ ws₃ L.rules Cm M₀ Sat
      TF hK hpos hsq hall hq hk hws₁ hws₂ hws₃ d₂ d₃ hw)
    hpre hpost

/-- **Zero knowledge of the designed prover with retries, over a transcript with several
chains and proofs of work, in the order of the Rust.**
`recovery_model_rom_first_work_run_successOnly_finite_security` at the layout
`L.atFirst f₁ f₂ f₃`: the prover sends the message before a block of the game at the round
after the block of the game before, the transcript absorbs there what the framers `f₁`, `f₂`,
`f₃` give of it, and nothing at the other first rounds of a step (`frameAt_atFirst`). So the
digest that a search between the two blocks hashes is the digest of a transcript that holds the
message: the Rust absorbs, then searches, then samples.

Conditional on `hL`; on `hf₁`, `hf₂`, `hf₃`, the framers are short; and on the hypotheses of
`recovery_model_rom_full_work_run_successOnly_finite_security`. The bound is the same.

Scope. The prover is the designed one with the placement S, not the prover of the Rust at the
pinned revision. The order of message and search is one of the differences between the two that
`notes/message-before-search.md` lists; this statement removes it up to the table model, and
`MatchesPublication` stays unproved, and false for the model until the others are removed. The
view is success-only: nothing is said about the probability that an attempt passes. -/
theorem recovery_model_rom_atFirst_work_run_successOnly_finite_security (L : WorkChainLayout)
    (hL : L.Valid) {f₁ f₂ f₃ : Framer} (hf₁ : f₁.Short) (hf₂ : f₂.Short) (hf₃ : f₃.Short)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin G.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀ (replay (Why := Why) P header) E.laws Sat)
    (hK : Kc.Reads E.frame) (hpos : Kc.EarlyPos) (hsq : SqueezePos E Kc ws₁ ws₂)
    (hall : ∀ x hd, ∃ f : Fin E.nh → Fin k → Block, header x (E.decH f) = hd)
    (hq : 0 < G.queries₁) (hser : ∀ m, (ser m).length < 2 ^ 64)
    (hserO : ∀ m, (serO m).length < 2 ^ 64) (hk : ∀ w ∈ ws₁ ++ ws₂ ++ ws₃, w ≤ k)
    (hws₁ : ws₁.length = E.nh + E.np + (G.lanes₀ + 1)) (hws₂ : ws₂.length = 2)
    (hws₃ : ws₃.length = G.lanes₁ + 2) (d₂ d₃ : List Block → Bool) (K₁ K₂ K₃ : ℕ)
    (hN₁ : ws₁.sum + K₁ ≤ UInt64.size) (hN₂ : ws₂.sum + K₂ ≤ UInt64.size)
    (hN₃ : ws₃.sum + K₃ ≤ UInt64.size) {x : Stmt} {w : Wit}
    (hw : Sat x w) (c : ℕ) {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sProof₃ → Aux → Blake2sComp β}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃) :
    EventClose
      (fsOpenSeededGame (κ := Blake2sOracle.rowSalts) (Sd := Digest × Digest)
        (twoSeedInput (saltBlocks h₁)) (saltBlocks h₁ + saltBlocks h₂) (blake2sSaltExpand h₁ h₂)
        (workProverChkAt₃ (chk := PublicCheck.pruned S) E Why D piv Src Cm M₀ Sat
          (L.atFirst f₁ f₂ f₃).rules paths₁ paths₂ ser serO Kc ws₁ ws₂ ws₃ L.st₁.steps
          L.st₂.steps L.st₃.steps (firstAt L.st₁.steps) (firstAt L.st₂.steps)
          (firstAt L.st₃.steps) x w)
        (weaveRulesAt (firstAt L.st₁.steps) (firstAt L.st₂.steps) (firstAt L.st₃.steps)
          L.st₁.steps L.st₂.steps L.st₃.steps
          (sqRules₃ E Why D piv Src Cm M₀ Sat ws₁ ws₂ ws₃ x w d₂ d₃) K₁ K₂ K₃) c
        (loopState
          (prodLaw (prodLaw (tapes E.laws (schedule p)).prover (uniform (S.PadIdx → F128)))
            (uniform (Fin (ws₁ ++ ws₂ ++ ws₃).length → Fin k → Block))) ws₂.sum ws₃.sum)
        (workGoodAt (firstAt L.st₁.steps) (firstAt L.st₂.steps) (firstAt L.st₃.steps)
          L.st₁.steps L.st₂.steps L.st₃.steps ws₁.sum ws₂.sum ws₃.sum K₁ K₂ K₃
          (romGood₃ h₁ h₂)) pre post)
      (fsOpenRunGame
        (blake2sLayoutFormat₃ ((L.atFirst f₁ f₂ f₃).rules.layout h₁ h₂) paths₁ paths₂) c
        (weaveSimAt (firstAt L.st₁.steps) (firstAt L.st₂.steps) (firstAt L.st₃.steps)
          L.st₁.steps L.st₂.steps L.st₃.steps ws₁.sum ws₂.sum ws₃.sum (K₁ := K₁) (K₂ := K₂)
          (K₃ := K₃)
          (sqSimView₃ E Why D piv ser serO ws₁ ws₂ ws₃ (wideSlices E Why D hK) d₂ d₃ x)) pre
        post)
      (blake2sSaltSeedBound h₁ h₂ c q₁ q₃ +
        blake2sOpenWorkBound h₁ h₂ (ws₁.sum + K₁) (ws₂.sum + K₂) (ws₃.sum + K₃) c q₁ q₃ 0) :=
  recovery_model_rom_first_work_run_successOnly_finite_security (P := P) E Why D piv paths₁
    paths₂ ser serO ws₁ ws₂ ws₃ (L.atFirst f₁ f₂ f₃) (hL.atFirst hf₁ hf₂ hf₃) Cm M₀ Sat TF hK
    hpos hsq hall hq hser hserO hk hws₁ hws₂ hws₃ d₂ d₃ K₁ K₂ K₃ hN₁ hN₂ hN₃ hw c hpre hpost

end Endpoint

end Recovery

end PQZcash.Hinoki.ZK
