module

public import PQZcash.Hinoki.ZK.RecoveryRom

@[expose] public section

/-!
# The simulator of one attempt as a function of its randomness

The endpoints of `RecoveryRom.lean` compare the real game with a simulated game on the law
`DecodedLayout.simLaw`. That law is defined by conditioning: it runs the simulator on coins, and
then draws challenge blocks uniformly among those that decode to these coins
(`Rounds.resample`, `Rounds.fibreLaw`). A conditional law is not an algorithm. This file gives
the algorithm and proves that it has that law.

## The algorithm

`Recovery.simAttempt E Why D piv x ρ` is a function. Its arguments are the public parameters,
the statement `x` and the randomness `ρ : SimRand S E`, which has four parts:

1. `E.nh + E.np + G.groups` challenge blocks of type `C`;
2. the pins, `G.pins` elements of `F128`;
3. a value for each message of the step list (`Schedule.MsgTape`): the simulated masked values,
   operands, differences and blinded combinations;
4. the pads, one element of `F128` for each index of `S.PadIdx`.

It decodes the blocks to the header coins, the verifier's tape and the coins of the opening, as
the verifier does. It runs `Recovery.attemptSimRun` on these coins with the pins, the values and
the pads. If the attempt passes (`Interactive.doneView`), it lays the view out in rounds next to
the blocks that it drew (`simLift`). There is no witness, prover model or relation among the
arguments, and no law.

## Results

* `Interactive.DecodedLayout.simLaw_eq_blockFirst`: for every layout with decoded challenges
  whose decoding is exact, whose simulator coins are values zipped with the verifier's coins,
  and whose simulated views record their coins, `simLaw` is the law of "draw the blocks,
  decode, run the simulator, lift". The step from the conditional law is
  `Rounds.map_uniform_fibre`.
* `Schedule.simLaw_eq_map_simTape`: the tape of the simulator of a step list is a uniform
  `MsgTape` zipped with the verifier's tape.
* `Schedule.simulate_done_recTape`: the log of a completed simulated step list records the
  verifier's tape.
* `Recovery.romLayout_simLaw_eq_simAttempt`: `simLaw x` of `romLayout`, for every prover model
  and relation, is the image of the uniform law on `SimRand S E` under `simAttempt`. The laws
  of the coins of `romLayout` are those of the decoded challenges (`Decoder.laws`), so its
  decoding is exact and the theorem has no hypothesis.
* `Recovery.exists_simAttempt_isSome`: `simAttempt` returns a view on some randomness when
  `simLaw x` is not the constant `none`.

## What is not covered

* `simAttempt` is a plain definition, so it terminates on every input. Nothing here bounds its
  running time. The pin solve inside `attemptSimRun` is `CompactS.pivotSolve`, which inverts by
  the adjugate.
* The public parameters (`header`, the compiled constants `P`, the decoder `E`) are arbitrary
  functions. The simulator is an algorithm relative to them.
* The uniform law on `SimRand S E` uses `Fintype F128`, which is not computable by design. The
  function `simAttempt` takes no `Fintype` instance.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle
open scoped ENNReal

/-! ## Independent draws in another order -/

/-- Five independent draws, one of them inside a zipped pair, with the pair of the first draw
and the zipped draw made first. -/
theorem map_prodLaw_zip {A H R V Z K W : Type*} (a : PMF A) (h : PMF H) (m : PMF R) (v : PMF V)
    (z : PMF Z) (zip : R → V → K) (F : A × H × K × Z → W) :
    (prodLaw a (prodLaw h (prodLaw ((prodLaw m v).map fun rv => zip rv.1 rv.2) z))).map F =
      (prodLaw a v).bind fun k => (prodLaw h (prodLaw m z)).map fun ρ =>
        F (k.1, ρ.1, zip ρ.2.1 k.2, ρ.2.2) := by
  simp only [prodLaw, ← PMF.bind_pure_comp, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  refine congrArg _ (funext fun x => ?_)
  refine Eq.trans (congrArg _ (funext fun y => ?_)) (PMF.bind_comm h v _)
  exact PMF.bind_comm m v _

namespace Interactive

universe uPub uRest

section BlockFirst

variable {B Stmt Wit HC Hd Pins TP TV CS Ab : Type*} {Pub : Type uPub} {Data Pads Words : Type*}
  {Rest : Pub → Type uRest} [CommRing B]
  [AddCommGroup Data] [Module B Data] [AddCommGroup Pads] [Module B Pads]
  [AddCommGroup Words] [Module B Words] [AddCommGroup Pins] [Module B Pins]
  [∀ pub, AddCommGroup (Rest pub)] [∀ pub, Module B (Rest pub)]
  {G : PrefixGame B Stmt Wit HC Hd Pins TP TV CS Ab Pub Data}
  {O : OpeningLayout B Hd Pub Data Pads Words Pins Rest} {τ : Tapes HC TP TV CS}
  {Satisfies : Stmt → Wit → Prop} [Fintype Pads] [Fintype Pins]
  {good : Hd → Pins → Pub → Bool} {n : ℕ} {C M Z : Type*} [Fintype C] [Nonempty C] {ε : ℝ≥0∞}

/-- **The simulated law of a layout, blocks first.** Let the decoded challenges have exactly
the law of the coins of the staged game (`hdec`). Let the simulator's coins of the prefix be a
value from `μ` zipped with the verifier's coins (`hsim`), and let every view that the simulator
keeps record the coins it was run on (`hrec`). Then `Λ.simLaw x` is the law of this experiment:
draw `n` uniform challenges, uniform pins, a value from `μ` and uniform pads; decode the
challenges; run `simRun` on the decoded coins; keep the view by `doneView`; lift it with the
same challenges. No challenge is drawn in a fibre. -/
theorem DecodedLayout.simLaw_eq_blockFirst (Λ : DecodedLayout G O τ Satisfies good n C M Z ε)
    (x : Stmt) {R : Type*} (μ : PMF R) (zip : R → TV → CS)
    (hdec : (uniform (Fin n → C)).map (Λ.dec x) = prodLaw τ.header τ.verifier)
    (hsim : τ.sim = (prodLaw μ τ.verifier).map fun rv => zip rv.1 rv.2)
    (hrec : ∀ (k : HC × TV) (h : Pins) (r : R) (z : Pads) v,
      doneView (simRun G O (lateCheck good) x (k.1, h, zip r k.2, z)) = some v →
        Λ.coinsOf x v = k) :
    Λ.simLaw x =
      (prodLaw (uniform (Fin n → C)) (prodLaw (uniform Pins) (prodLaw μ (uniform Pads)))).map
        fun ρ => (doneView (simRun G O (lateCheck good) x
          ((Λ.dec x ρ.1).1, ρ.2.1, zip ρ.2.2.1 (Λ.dec x ρ.1).2, ρ.2.2.2))).map
            fun v => Λ.lift x v ρ.1 := by
  -- The attempt of the simulator on the coins `k` and the rest `ρ` of its randomness.
  let A : HC × TV → Pins × R × Pads → Option (View Hd Pins Ab fun pub => Option (Rest pub)) :=
    fun k ρ => doneView (simRun G O (lateCheck good) x (k.1, ρ.1, zip ρ.2.1 k.2, ρ.2.2))
  have hlaw : ((simulator G O τ (lateCheck good)).law x).map doneView =
      (prodLaw τ.header τ.verifier).bind fun k =>
        (prodLaw (uniform Pins) (prodLaw μ (uniform Pads))).map (A k) := by
    rw [Simulator.law, PMF.map_comp]
    change (prodLaw τ.header (prodLaw (uniform Pins) (prodLaw τ.sim (uniform Pads)))).map _ = _
    rw [hsim]
    exact map_prodLaw_zip _ _ _ _ _ zip _
  -- A kept view records its coins, so the fibre of `resample` is the fibre of the coins.
  have hres : ∀ k ρ, Rounds.resample (Λ.dec x) (Λ.coinsOf x) (Λ.lift x) (A k ρ) =
      (Rounds.fibreLaw (Λ.dec x) k).map fun cs => (A k ρ).map fun v => Λ.lift x v cs := by
    intro k ρ
    cases hA : A k ρ with
    | none => exact (PMF.map_const _ _).symm
    | some v => simp only [Rounds.resample, Option.map_some, hrec k ρ.1 ρ.2.1 ρ.2.2 v hA]
  have hstep : ∀ k, ((prodLaw (uniform Pins) (prodLaw μ (uniform Pads))).map (A k)).bind
        (Rounds.resample (Λ.dec x) (Λ.coinsOf x) (Λ.lift x)) =
      (prodLaw (uniform Pins) (prodLaw μ (uniform Pads))).bind fun ρ =>
        (Rounds.fibreLaw (Λ.dec x) k).map fun cs => (A k ρ).map fun v => Λ.lift x v cs :=
    fun k => (PMF.bind_map _ _ _).trans (congrArg _ (funext fun ρ => hres k ρ))
  rw [DecodedLayout.simLaw, hlaw, ← hdec, PMF.bind_bind, Schedule.map_prodLaw_swap,
    funext hstep, PMF.bind_comm]
  refine congrArg _ (funext fun ρ => ?_)
  exact (Rounds.map_uniform_fibre (Λ.dec x) fun k cs => (A k ρ).map fun v => Λ.lift x v cs).symm

omit [Fintype Pads] [Fintype Pins] in
/-- A view that `doneView` keeps of the simulator's run: the simulated prefix completed with a
final public state, the late check `good` passed, and the view holds the header, the pins,
that state and later rows. -/
theorem doneView_simRun_eq_some {x : Stmt} {c : HC × Pins × CS × Pads}
    {v : View Hd Pins Ab fun pub : Pub => Option (Rest pub)}
    (hv : doneView (simRun G O (lateCheck good) x c) = some v) :
    ∃ pub rest, G.sim x (G.header x c.1) c.2.1 c.2.2.1 = .done pub ∧
      good (G.header x c.1) c.2.1 pub = true ∧
      v = (G.header x c.1, some (c.2.1, .done ⟨pub, some rest⟩)) := by
  unfold simRun at hv
  cases hC : O.C (G.header x c.1) with
  | none =>
    rw [hC] at hv
    exact absurd hv (by simp [doneView])
  | some ci =>
    rw [hC, Option.map_some, simFinish] at hv
    cases hr : G.sim x (G.header x c.1) c.2.1 c.2.2.1 with
    | abort e =>
      rw [hr] at hv
      exact absurd hv (by simp [doneView])
    | done pub =>
      rw [hr] at hv
      by_cases hg : good (G.header x c.1) c.2.1 pub = true
      · simp only [Result.map_done, lateCheck, hg, ↓reduceIte, doneView, Option.some.injEq] at hv
        exact ⟨pub, _, rfl, hg, hv.symm⟩
      · rw [Bool.not_eq_true] at hg
        simp only [Result.map_done, lateCheck, hg, Bool.false_eq_true, ↓reduceIte, doneView] at hv
        cases hv

end BlockFirst

end Interactive

/-! ## The simulator's tape of a step list: values and the verifier's coins -/

namespace Schedule

variable {Φ Γ : Type}

namespace Kind

variable (𝔖 : Sorts Φ Γ)

/-- The values that the simulator draws for the messages of a step: what its coins `SimCoin`
hold besides the verifier's coins. A step that only draws coins, or sends nothing, has none. -/
abbrev SimMsg : Kind Φ Γ → Type
  | coins _ => Unit
  | free _ _ => Unit
  | mask φ n _ => Fin n → 𝔖.El φ
  | xor _ w _ => Xor.Words w
  | triple φ _ => (𝔖.El φ × 𝔖.El φ) × (𝔖.El φ × 𝔖.El φ)
  | trace n _ _ => (Fin n → 𝔖.B) × 𝔖.B

instance instFintypeSimMsg [𝔖.Finite] : (k : Kind Φ Γ) → Fintype (k.SimMsg 𝔖)
  | coins _ => inferInstanceAs (Fintype Unit)
  | free _ _ => inferInstanceAs (Fintype Unit)
  | mask φ n _ => inferInstanceAs (Fintype (Fin n → 𝔖.El φ))
  | xor _ w _ => inferInstanceAs (Fintype (Xor.Words w))
  | triple φ _ => inferInstanceAs (Fintype ((𝔖.El φ × 𝔖.El φ) × (𝔖.El φ × 𝔖.El φ)))
  | trace n _ _ => inferInstanceAs (Fintype ((Fin n → 𝔖.B) × 𝔖.B))

instance instNonemptySimMsg : (k : Kind Φ Γ) → Nonempty (k.SimMsg 𝔖)
  | coins _ => inferInstanceAs (Nonempty Unit)
  | free _ _ => inferInstanceAs (Nonempty Unit)
  | mask φ n _ => inferInstanceAs (Nonempty (Fin n → 𝔖.El φ))
  | xor _ w _ => inferInstanceAs (Nonempty (Xor.Words w))
  | triple φ _ => inferInstanceAs (Nonempty ((𝔖.El φ × 𝔖.El φ) × (𝔖.El φ × 𝔖.El φ)))
  | trace n _ _ => inferInstanceAs (Nonempty ((Fin n → 𝔖.B) × 𝔖.B))

variable {𝔖}

/-- The simulator's coins of a step, from the values of its messages and the verifier's
coins. -/
def simZip : (k : Kind Φ Γ) → k.SimMsg 𝔖 → k.VCoin 𝔖 → k.SimCoin 𝔖
  | coins _, _, c => c
  | free _ _, _, _ => ()
  | mask _ _ _, m, c => (m, c)
  | xor _ _ _, m, c => (m, c)
  | triple _ _, m, c => (m, c)
  | trace _ _ _, m, c => (m, c)

/-- The law of the simulator's coins of a step is that of uniform values zipped with the
verifier's coins of the step. -/
theorem simLaw_eq_map_simZip [𝔖.Finite] (ν : (c : Γ) → PMF (𝔖.Coin c)) (k : Kind Φ Γ) :
    k.simLaw ν = (prodLaw (uniform (k.SimMsg 𝔖)) (k.coinLaw ν)).map fun mv =>
      k.simZip mv.1 mv.2 := by
  cases k with
  | coins c =>
    change ν c = (prodLaw (uniform Unit) (ν c)).map fun mv => mv.2
    rw [prodLaw_map]
    change ν c = (uniform Unit).bind fun _ => (ν c).map id
    rw [PMF.bind_const, PMF.map_id]
  | free _ _ =>
    change PMF.pure () = (prodLaw (uniform Unit) (PMF.pure ())).map fun _ => ()
    exact (PMF.map_const _ _).symm
  | mask _ _ _ => exact (PMF.map_id _).symm
  | xor _ _ _ => exact (PMF.map_id _).symm
  | triple φ c =>
    change prodLaw (prodLaw (uniform (𝔖.El φ × 𝔖.El φ)) (uniform (𝔖.El φ × 𝔖.El φ))) (ν c) = _
    rw [prodLaw_uniform]
    exact (PMF.map_id _).symm
  | trace _ _ _ => exact (PMF.map_id _).symm

/-- **A completed simulated step records the verifier's coins that it was run on.** The step
appended one record to the log, and the coins of that record are the coins that were zipped
into the simulator's coins. -/
theorem sim_done_recCoin {Ev X Ctx Why : Type} {k : Kind Φ Γ} {rec : k.Record 𝔖 → Ev}
    {stop : k.Stopped 𝔖 Why → X} {rule : k.Rule 𝔖 (Log Ev Ctx) Why} {q q' : Log Ev Ctx}
    {m : k.SimMsg 𝔖} {c : k.VCoin 𝔖} (h : k.sim rec stop rule q (k.simZip m c) = .done q') :
    ∃ e, q' = q.push [rec e] ∧ k.recCoin e = c := by
  cases k with
  | coins _ =>
    simp only [Kind.sim, Kind.simZip] at h
    cases hr : rule q c with
    | some e => rw [hr] at h; cases h
    | none => rw [hr] at h; exact ⟨c, (Result.done.inj h).symm, rfl⟩
  | free _ _ => exact ⟨(), (Result.done.inj h).symm, rfl⟩
  | mask _ _ _ =>
    have h' := Result.mapAbort_eq_done.mp h
    simp only [Kind.simZip, Mask.simStage, Mask.advance, Mask.simulate] at h'
    cases hr : rule q m c with
    | some e => simp [hr, verdict] at h'
    | none =>
      simp only [hr, verdict] at h'
      exact ⟨(m, c), (Result.done.inj h').symm, rfl⟩
  | xor _ _ _ =>
    have h' := Result.mapAbort_eq_done.mp h
    simp only [Kind.simZip, Xor.simStage, Xor.advance] at h'
    cases hr : rule q m c with
    | some e => simp [hr, verdict] at h'
    | none =>
      simp only [hr, verdict] at h'
      exact ⟨(m, c), (Result.done.inj h').symm, rfl⟩
  | triple _ _ =>
    have h' := Result.mapAbort_eq_done.mp h
    simp only [Kind.simZip, Triple.simStage, Triple.advance] at h'
    split at h'
    · exact ⟨_, (Result.done.inj h').symm, rfl⟩
    · cases h'
  | trace _ _ _ =>
    have h' := Result.mapAbort_eq_done.mp h
    simp only [Kind.simZip, Trace.simStage, Trace.advance] at h'
    split at h'
    · exact ⟨_, (Result.done.inj h').symm, rfl⟩
    · cases h'

end Kind

section Tape

variable (𝔖 : Sorts Φ Γ) {L : Type} (kind : L → Kind Φ Γ)

/-- The values of the simulator of a step list: the values of the messages of each step, in
order. With the verifier's tape it makes the simulator's tape (`simTape`). -/
def MsgTape : List L → Type
  | [] => Unit
  | l :: r => (kind l).SimMsg 𝔖 × MsgTape r

instance MsgTape.instFintype [𝔖.Finite] : (sch : List L) → Fintype (MsgTape 𝔖 kind sch)
  | [] => inferInstanceAs (Fintype Unit)
  | l :: r =>
    haveI := MsgTape.instFintype r
    inferInstanceAs (Fintype ((kind l).SimMsg 𝔖 × MsgTape 𝔖 kind r))

instance MsgTape.instNonempty : (sch : List L) → Nonempty (MsgTape 𝔖 kind sch)
  | [] => inferInstanceAs (Nonempty Unit)
  | l :: r =>
    haveI := MsgTape.instNonempty r
    inferInstanceAs (Nonempty ((kind l).SimMsg 𝔖 × MsgTape 𝔖 kind r))

variable {𝔖 kind} {HC : Type}

/-- The simulator's tape of a step list, from the values of the messages and the verifier's
tape. -/
def simTape : (sch : List L) → MsgTape 𝔖 kind sch → VerifierTape 𝔖 kind sch →
    SimTape 𝔖 kind sch
  | [], _, _ => ()
  | l :: r, m, v => ((kind l).simZip m.1 v.1, simTape r m.2 v.2)

/-- **The simulator's tape is uniform values zipped with the verifier's tape.** So a simulator
may take the verifier's tape as an argument and draw only the values of its messages. -/
theorem simLaw_eq_map_simTape [𝔖.Finite] (ν : Laws 𝔖 HC) : ∀ sch : List L,
    simLaw ν sch = (prodLaw (uniform (MsgTape 𝔖 kind sch)) (verifierLaw ν sch)).map fun mv =>
      simTape sch mv.1 mv.2
  | [] => by
    change PMF.pure () = (prodLaw (uniform Unit) (PMF.pure ())).map fun _ => ()
    exact (PMF.map_const _ _).symm
  | l :: r => by
    change prodLaw ((kind l).simLaw ν.coin) (simLaw ν r) =
      (prodLaw (uniform ((kind l).SimMsg 𝔖 × MsgTape 𝔖 kind r))
        (prodLaw ((kind l).coinLaw ν.coin) (verifierLaw ν r))).map fun mv =>
          ((kind l).simZip mv.1.1 mv.2.1, simTape r mv.1.2 mv.2.2)
    rw [Kind.simLaw_eq_map_simZip, simLaw_eq_map_simTape ν r, ← prodLaw_uniform]
    simp only [prodLaw, ← PMF.bind_pure_comp, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    refine congrArg _ (funext fun m => ?_)
    exact PMF.bind_comm _ _ _

/-- The simulator's tape with independent coins of an opening next to it: the values are
uniform, and the verifier's tape and the coins of the opening have their laws. -/
theorem prodLaw_simLaw_eq_map [𝔖.Finite] (ν : Laws 𝔖 HC) (sch : List L) {OC : Type*}
    (ν' : PMF OC) :
    prodLaw (simLaw ν sch) ν' =
      (prodLaw (uniform (MsgTape 𝔖 kind sch)) (prodLaw (verifierLaw ν sch) ν')).map fun rv =>
        (simTape sch rv.1 rv.2.1, rv.2.2) := by
  rw [simLaw_eq_map_simTape]
  simp only [prodLaw, ← PMF.bind_pure_comp, PMF.bind_bind, PMF.pure_bind, Function.comp_def]

variable {Stmt Hd Pins Why Data : Type} [AddCommGroup Data] [Module 𝔖.B Data] [DecidableEq L]
  (dflt : (l : L) → (kind l).VCoin 𝔖)

/-- **The log of a completed simulated step list records the verifier's tape.** If the
simulator completes on the tape `simTape sch m v`, the events that it appended to the log give
back `v` by `recTape`. This is `run_done_events` for the simulator. -/
theorem simulate_done_recTape (R : Replay 𝔖 kind Stmt HC Hd Pins Why Data) :
    ∀ (sch : List L) {q q' : Pub 𝔖 kind Stmt Hd Pins} {m : MsgTape 𝔖 kind sch}
      {v : VerifierTape 𝔖 kind sch}, simulate R sch q (simTape sch m v) = .done q' →
        ∃ evs, q'.events = q.events ++ evs ∧ recTape dflt sch evs = v
  | [], q, q', _, _, h => by
    obtain rfl := Result.done.inj h
    exact ⟨[], (List.append_nil _).symm, rfl⟩
  | l :: r, q, q', m, v, h => by
    have h' : (simStep R l q ((kind l).simZip m.1 v.1)).bind
        (fun q₁ => simulate R r q₁ (simTape r m.2 v.2)) = .done q' := h
    cases h₁ : simStep R l q ((kind l).simZip m.1 v.1) with
    | abort e => rw [h₁] at h'; cases h'
    | done q₁ =>
      rw [h₁, Result.bind_done] at h'
      obtain ⟨e, rfl, he⟩ := Kind.sim_done_recCoin h₁
      obtain ⟨evs, hq, hrec⟩ := simulate_done_recTape R r h'
      refine ⟨⟨l, e⟩ :: evs, ?_, ?_⟩
      · rw [hq]
        simp [Log.push]
      · rw [recTape]
        simp only [↓reduceDIte]
        exact Prod.ext he hrec

end Tape

end Schedule

/-! ## The simulator of one attempt of the Recovery proof in rounds -/

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS

section Run

variable {Fp Fq2 : Type} [Field Fp] [DecidableEq Fp] [Field Fq2] [DecidableEq Fq2]
  {Stmt HC Hd : Type} {p : Profile} {G : Geometry} {S : Placement G} {C : Type} [Inhabited C]
  {header : Stmt → HC → Hd} (E : Decoder p Fp Fq2 Stmt HC Hd header G C) (Why : Type)
  {P : Compiled p Fp Fq2 Stmt Hd (Fin G.pins → F128)}
  (D : LayoutS.DataLayout S (DataIdx p P.witnessWords)) (piv : Fin G.pins → S.PadIdx)

variable (S) in
/-- The randomness of one simulated attempt: the challenge blocks of all rounds, the pins, the
values of the messages of the step list, and the pads. -/
abbrev SimRand : Type :=
  (Fin (E.nh + E.np + G.groups) → C) × (Fin G.pins → F128) ×
    MsgTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128)

/-- The coins that the challenge blocks give, as the verifier decodes them: the header coins
from the first `E.nh` blocks, the verifier's tape of the step list from the next `E.np`, and
the last `G.groups` blocks, which are the coins of the opening. -/
def simCoins (cs : Fin (E.nh + E.np + G.groups) → C) :
    HC × (VerifierTape (sorts Fp Fq2) (kind p) (schedule p) × (Fin G.groups → C)) :=
  (E.decH fun i : Fin E.nh => (List.ofFn cs).getD i default,
    (decTape E.cnt E.dec (schedule p)
        (List.ofFn fun i : Fin E.np => (List.ofFn cs).getD (E.nh + i) default),
      groupsOf G (E.nh + E.np) (List.ofFn cs)))

/-- Message `j` of the simulated transcript in rounds, from the parts of a passing view: the
pins at round `E.nh`, the chunk of the step list that the log shows (`evChunk`) under
`Decoder.sendMap` at the tape of the log, and the slice of the later rows that message
`j - (E.nh + E.np)` of the opening sends. With `Decoder.sendMap`, at a profile with the layers
of the product trees checked at one point the two evaluations at the point are sent as the
prover of `Decoder.rounds` sends them, the record times the weight of the last node; at a
profile without the flag the chunk is `evChunk` (`simMsg_of_not_pointTrees`). -/
def simMsg (hd : Hd) (h : Fin G.pins → F128)
    (pub : Pub (sorts Fp Fq2) (kind p) Stmt Hd (Fin G.pins → F128)) (oc : Fin G.groups → C)
    (rest : Fin G.laterCount → F128) (j : ℕ) :
    RoundMsg (Fin G.pins → F128) (Chunk (sorts Fp Fq2)) F128 :=
  { pins := if j = E.nh then some h else none
    pre := if E.nh ≤ j then
        E.sendMap (min (j - E.nh) E.np) (recTape E.dflt (schedule p) pub.events)
          (evChunk (kind p) E.cnt pub.events (min (j - E.nh) E.np))
      else default
    rows := if E.nh + E.np ≤ j then
        ((List.ofFn rest).drop ((List.range (j - (E.nh + E.np))).flatMap
          (stage (E.frame.coins hd oc)
            (D.extend ((replay (Why := Why) P header).query pub)))).length).take
          (stage (E.frame.coins hd oc) (D.extend ((replay (Why := Why) P header).query pub))
            (j - (E.nh + E.np))).length
      else [] }

/-- **Without the flag the simulated message is the chunk of the log**, the body of `simMsg`
before `Decoder.sendMap`. -/
theorem simMsg_of_not_pointTrees (hp : p.pointTrees = false) (hd : Hd) (h : Fin G.pins → F128)
    (pub : Pub (sorts Fp Fq2) (kind p) Stmt Hd (Fin G.pins → F128)) (oc : Fin G.groups → C)
    (rest : Fin G.laterCount → F128) (j : ℕ) :
    simMsg E Why D hd h pub oc rest j =
      { pins := if j = E.nh then some h else none
        pre := if E.nh ≤ j then evChunk (kind p) E.cnt pub.events (min (j - E.nh) E.np)
          else default
        rows := if E.nh + E.np ≤ j then
            ((List.ofFn rest).drop ((List.range (j - (E.nh + E.np))).flatMap
              (stage (E.frame.coins hd oc)
                (D.extend ((replay (Why := Why) P header).query pub)))).length).take
              (stage (E.frame.coins hd oc) (D.extend ((replay (Why := Why) P header).query pub))
                (j - (E.nh + E.np))).length
          else [] } := by
  simp only [simMsg, E.sendMap_of_not_pointTrees hp]

/-- The view in rounds of a passing simulated attempt, from its staged view and the blocks:
round `j` holds `simMsg` and block `j`, and the final response is the staged view. -/
def simLift
    (v : StagedView F128 G Hd
      (Schedule.Halt (sorts Fp Fq2) (kind p) Stmt Hd (Fin G.pins → F128) Why)
      (Pub (sorts Fp Fq2) (kind p) Stmt Hd (Fin G.pins → F128)) C)
    (cs : Fin (E.nh + E.np + G.groups) → C) :
    Rounds.View (RoundMsg (Fin G.pins → F128) (Chunk (sorts Fp Fq2)) F128) C
      (Option (StagedView F128 G Hd
        (Schedule.Halt (sorts Fp Fq2) (kind p) Stmt Hd (Fin G.pins → F128) Why)
        (Pub (sorts Fp Fq2) (kind p) Stmt Hd (Fin G.pins → F128)) C)) :=
  match viewParts v with
  | some (hd, h, pub, oc, rest) =>
      (List.ofFn fun j : Fin (E.nh + E.np + G.groups) =>
        (simMsg E Why D hd h pub oc rest j, cs j), some v)
  | none => ([], none)

variable [chk : PublicCheck S] in
/-- `simAttempt` with `Decoder.goodChk`, the check of a `PublicCheck`, in place of `Decoder.good`.
`simAttempt` is the case `PublicCheck.pruned`. -/
def simAttemptChk (x : Stmt) (ρ : SimRand S E) :
    Option (Rounds.View (RoundMsg (Fin G.pins → F128) (Chunk (sorts Fp Fq2)) F128) C
      (Option (StagedView F128 G Hd
        (Schedule.Halt (sorts Fp Fq2) (kind p) Stmt Hd (Fin G.pins → F128) Why)
        (Pub (sorts Fp Fq2) (kind p) Stmt Hd (Fin G.pins → F128)) C))) :=
  (doneView (attemptSimRun (replay (Why := Why) P header) D E.frame piv (E.goodChk (Why := Why) D)
    x ((simCoins E ρ.1).1, ρ.2.1,
      (simTape (schedule p) ρ.2.2.1 (simCoins E ρ.1).2.1, (simCoins E ρ.1).2.2),
      ρ.2.2.2))).map fun v => simLift E Why D v ρ.1

/-- The simulator of one attempt, blocks first. A function of the public parameters, the
statement and the randomness `ρ`. It decodes the blocks `ρ.1` to coins (`simCoins`), runs
`attemptSimRun` on these coins with the pins `ρ.2.1`, the values `ρ.2.2.1` zipped with the
decoded verifier's tape, and the pads `ρ.2.2.2`. If the attempt passes the pin solve, the step
list and the check, it returns the view in rounds with the blocks `ρ.1` as its challenges
(`simLift`), and `none` otherwise. It takes no witness, prover model, relation or law. -/
def simAttempt (x : Stmt) (ρ : SimRand S E) :
    Option (Rounds.View (RoundMsg (Fin G.pins → F128) (Chunk (sorts Fp Fq2)) F128) C
      (Option (StagedView F128 G Hd
        (Schedule.Halt (sorts Fp Fq2) (kind p) Stmt Hd (Fin G.pins → F128) Why)
        (Pub (sorts Fp Fq2) (kind p) Stmt Hd (Fin G.pins → F128)) C))) :=
  simAttemptChk (chk := PublicCheck.pruned S) E Why D piv x ρ

end Run

section Law

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd : Type} {p : Profile} {G : Geometry} {S : Placement G}
  {C : Type} [Fintype C] [Inhabited C] {header : Stmt → HC → Hd}
  (E : Decoder p Fp Fq2 Stmt HC Hd header G C) {Why : Type}
  {P : Compiled p Fp Fq2 Stmt Hd (Fin G.pins → F128)}
  (D : LayoutS.DataLayout S (DataIdx p P.witnessWords)) (piv : Fin G.pins → S.PadIdx)
  (M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin G.pins → F128)
    (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)

variable [chk : PublicCheck S] in
/-- `romLayout_lift` for the check of a `PublicCheck`: the same statement with `Decoder.goodChk` in
place of `Decoder.good`. `romLayout_lift` is the case `PublicCheck.pruned`. -/
theorem romLayout_lift_chk (x : Stmt) :
    (romLayoutChk (Why := Why) E D M piv Sat).lift x = simLift E Why D := by
  funext v f
  change liftView (game M (replay (Why := Why) P header) (schedule p))
    (E.rounds (Why := Why) M) D E.frame x v f = simLift E Why D v f
  unfold liftView simLift
  cases viewParts v with
  | none => rfl
  | some t =>
    obtain ⟨hd, h, pub, oc, rest⟩ := t
    rfl

/-- The lift of the layout in rounds is `simLift`. It does not read the statement or the
prover model. -/
theorem romLayout_lift (x : Stmt) :
    (romLayout (Why := Why) E D M piv Sat).lift x = simLift E Why D :=
  romLayout_lift_chk (chk := PublicCheck.pruned S) E D piv M Sat x

variable [chk : PublicCheck S] in
/-- `romLayout_dec_exact` for the check of a `PublicCheck`: the same statement with
`Decoder.goodChk` in place of `Decoder.good`. `romLayout_dec_exact` is the case
`PublicCheck.pruned`. -/
theorem romLayout_dec_exact_chk (x : Stmt) :
    (uniform (Fin (E.nh + E.np + G.groups) → C)).map
        ((romLayoutChk (Why := Why) E D M piv Sat).dec x) =
      prodLaw E.laws.header
        (prodLaw (verifierLaw E.laws (schedule p)) (uniform (Fin G.groups → C))) :=
  eventClose_zero_iff.mp
    (((romLayoutChk (Why := Why) E D M piv Sat).dec_close x).mono
      (by rw [tapeErr_zero, add_zero]))

/-- For the laws of the decoded challenges, the decoding of the layout in rounds is exact. -/
theorem romLayout_dec_exact (x : Stmt) :
    (uniform (Fin (E.nh + E.np + G.groups) → C)).map
        ((romLayout (Why := Why) E D M piv Sat).dec x) =
      prodLaw E.laws.header
        (prodLaw (verifierLaw E.laws (schedule p)) (uniform (Fin G.groups → C))) :=
  romLayout_dec_exact_chk (chk := PublicCheck.pruned S) E D piv M Sat x

variable [chk : PublicCheck S] in
/-- `romLayout_coinsOf_simRun` for the check of a `PublicCheck`: the same statement with
`Decoder.goodChk` in place of `Decoder.good`. `romLayout_coinsOf_simRun` is the case
`PublicCheck.pruned`. -/
theorem romLayout_coinsOf_simRun_chk (x : Stmt)
    (k : HC × (VerifierTape (sorts Fp Fq2) (kind p) (schedule p) × (Fin G.groups → C)))
    (h : Fin G.pins → F128) (m : MsgTape (sorts Fp Fq2) (kind p) (schedule p))
    (z : S.PadIdx → F128)
    (v : StagedView F128 G Hd
      (Schedule.Halt (sorts Fp Fq2) (kind p) Stmt Hd (Fin G.pins → F128) Why)
      (Pub (sorts Fp Fq2) (kind p) Stmt Hd (Fin G.pins → F128)) C)
    (hv : doneView (attemptSimRun (replay (Why := Why) P header) D E.frame piv
      (E.goodChk (Why := Why) D) x (k.1, h, (simTape (schedule p) m k.2.1, k.2.2), z)) = some v) :
    (romLayoutChk (Why := Why) E D M piv Sat).coinsOf x v = k := by
  obtain ⟨pub', rest, hsim, -, rfl⟩ := doneView_simRun_eq_some hv
  change (simulate (replay (Why := Why) P header) (schedule p)
    (start (sorts Fp Fq2) (kind p) x (header x k.1) h) (simTape (schedule p) m k.2.1)).map
      (fun pub => (header x k.1, pub, k.2.2)) = .done pub' at hsim
  cases hr : simulate (replay (Why := Why) P header) (schedule p)
      (start (sorts Fp Fq2) (kind p) x (header x k.1) h) (simTape (schedule p) m k.2.1) with
  | abort e =>
    rw [hr] at hsim
    cases hsim
  | done pub =>
    rw [hr] at hsim
    obtain rfl := Result.done.inj hsim
    obtain ⟨evs, hq, hrec⟩ := simulate_done_recTape E.dflt _ (schedule p) hr
    change (E.recH x (header x k.1), (recTape E.dflt (schedule p) pub.events, k.2.2)) = k
    rw [E.recH_header, hq]
    exact Prod.ext rfl (Prod.ext hrec rfl)

/-- A view that the simulator of one attempt keeps records the coins that it was run on: the
header coins by `E.recH`, the verifier's tape by `recTape` of the log, and the coins of the
opening. -/
theorem romLayout_coinsOf_simRun (x : Stmt)
    (k : HC × (VerifierTape (sorts Fp Fq2) (kind p) (schedule p) × (Fin G.groups → C)))
    (h : Fin G.pins → F128) (m : MsgTape (sorts Fp Fq2) (kind p) (schedule p))
    (z : S.PadIdx → F128)
    (v : StagedView F128 G Hd
      (Schedule.Halt (sorts Fp Fq2) (kind p) Stmt Hd (Fin G.pins → F128) Why)
      (Pub (sorts Fp Fq2) (kind p) Stmt Hd (Fin G.pins → F128)) C)
    (hv : doneView (attemptSimRun (replay (Why := Why) P header) D E.frame piv
      (E.good (Why := Why) D) x (k.1, h, (simTape (schedule p) m k.2.1, k.2.2), z)) = some v) :
    (romLayout (Why := Why) E D M piv Sat).coinsOf x v = k :=
  romLayout_coinsOf_simRun_chk (chk := PublicCheck.pruned S) E D piv M Sat x k h m z v hv

variable [chk : PublicCheck S] in
/-- `romLayout_simLaw_eq_simAttempt` for the check of a `PublicCheck`: the same statement with
`Decoder.goodChk` in place of `Decoder.good`. `romLayout_simLaw_eq_simAttempt` is the case
`PublicCheck.pruned`. -/
theorem romLayout_simLaw_eq_simAttempt_chk (x : Stmt) :
    (romLayoutChk (Why := Why) E D M piv Sat).simLaw x =
      (uniform (SimRand S E)).map (simAttemptChk E Why D piv x) := by
  have h := (romLayoutChk (Why := Why) E D M piv Sat).simLaw_eq_blockFirst x
    (uniform (MsgTape (sorts Fp Fq2) (kind p) (schedule p)))
    (fun m tv => (simTape (schedule p) m tv.1, tv.2))
    (romLayout_dec_exact_chk E D piv M Sat x)
    (prodLaw_simLaw_eq_map E.laws (schedule p) (uniform (Fin G.groups → C)))
    (fun k h m z v hv => romLayout_coinsOf_simRun_chk E D piv M Sat x k h m z v hv)
  rw [h, prodLaw_uniform, prodLaw_uniform, prodLaw_uniform]
  refine congrArg (PMF.map · _) (funext fun ρ => ?_)
  rw [romLayout_lift_chk]
  rfl

/-- **The simulated law of one attempt is the law of an algorithm.** For every prover model
`M` and relation `Sat`, the law `simLaw x` of the layout in rounds is the image of the uniform
law on `SimRand S E` under the function `simAttempt`: draw the challenge blocks, the pins, the
values of the messages and the pads, uniformly and independently, and run `simAttempt`. No
block is drawn in a fibre of the decoding, and nothing is assumed: the laws of the coins of
`romLayout` are `Decoder.laws`, the laws of the coins decoded from uniform blocks. -/
theorem romLayout_simLaw_eq_simAttempt (x : Stmt) :
    (romLayout (Why := Why) E D M piv Sat).simLaw x =
      (uniform (SimRand S E)).map (simAttempt E Why D piv x) :=
  romLayout_simLaw_eq_simAttempt_chk (chk := PublicCheck.pruned S) E D piv M Sat x

/-- If the simulated law of one attempt is not the constant `none`, the function `simAttempt`
returns a view on some randomness. -/
theorem exists_simAttempt_isSome (x : Stmt)
    (h : (romLayout (Why := Why) E D M piv Sat).simLaw x ≠ PMF.pure none) :
    ∃ ρ, (simAttempt E Why D piv x ρ).isSome = true := by
  by_contra hne
  refine h ?_
  have hfun : simAttempt E Why D piv x = fun _ => none := funext fun ρ => by
    cases hs : simAttempt E Why D piv x ρ with
    | none => rfl
    | some V => exact absurd ⟨ρ, by rw [hs]; rfl⟩ hne
  rw [romLayout_simLaw_eq_simAttempt, hfun]
  exact PMF.map_const _ _

end Law

end Recovery

end PQZcash.Hinoki.ZK
