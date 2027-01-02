module

public import PQZcash.Hinoki.ZK.Blake2sBridge

@[expose] public section

/-!
# A game in rounds whose failed attempts show the witness

A protocol of three rounds in the format of BLAKE2s in which every hypothesis of `Rounds.lean`,
`FiatShamirBridge.lean` and `Blake2sBridge.lean` is proved. Its failed attempts have sent the
witness in the clear before they are rejected. So no simulator produces the whole view, the
success-only statement holds exactly, and the retry theorem applies.

## The protocol

The witness is a bit `w`. The prover's coins are two bits `(r, s)`. `bad` is any public test of
a block: the analogue of a zero challenge.

* The commitment has two columns: the shares `w + s` and `s` of the witness.
* Round 0: no message. The verifier sends the block `b₀`.
* Round 1: the prover sends `w + r` if `b₀` is not bad, and `w` if `b₀` is bad. This is a
  masked response whose mask is scaled by the challenge: a bad challenge removes the mask. The
  verifier sends `b₁`.
* The run stops before round 2 if `b₀` is bad (`halt`). The stop comes one round late: the
  response has been sent, and hashed into the query for `b₁`.
* Round 2: no message. The verifier sends `b₂`. The prover opens the one column at the position
  `pos` of the blocks.
* `good` holds of a view whose first block is not bad.

## Results

* `toy_hgood`: a view that passes `good` belongs to a run that did not stop.
* `toy_halted_shows_witness`: a stopped attempt has the transcript `[([], b₀), ([w], b₁)]`.
* `toy_interleaved_ne`, `toy_no_whole_view_simulator`: if some block is bad, the law of the
  interleaved outcome depends on the witness. No law without a witness equals it for both
  witnesses.
* `toy_interleaved_successOnly_eq`: what is kept of an interleaved attempt has the law `toySim`,
  for every witness. `toySim` is computed from the simulator's two bits and the blocks alone.
* `toy_interleaved_successOnly_hvzk_capstone`: the interleaved prover that retries and publishes
  the first passing attempt is perfect HVZK, whatever a failed attempt shows.
* `toy_fiatShamir_halt_forget_error_bound`: the hashed prover with retries is within
  `blake2sForgetBound 1 3 c q₁ q₃ 0` of the forgetting simulator on `toySim`, for every observer
  within the budgets. No hypothesis is left besides the budgets.
-/

namespace PQZcash.Hinoki.ZK.RoundsToy

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp PQZcash.Fields CompPoly
open PQZcash.Hinoki.ZK.Rounds
open scoped ENNReal

/-- A bit as a message of one byte. -/
def byte (b : Bool) : List UInt8 := [if b then 1 else 0]

/-- The two bits have different messages. -/
theorem byte_false_ne_true : byte false ≠ byte true := by decide

/-- A bit as a column of one field element. -/
def fieldRow (b : Bool) : List F128 := [if b then 1 else 0]

/-- Two independent draws commute, under a function of both. If for every second draw the two
functions of the first draw have the same law, the two experiments have the same law. -/
theorem bind_map_congr_swap {α β γ : Type*} (p : PMF α) (q : PMF β) (f g : α → β → γ)
    (h : ∀ b, p.map (f · b) = p.map (g · b)) :
    (p.bind fun a => q.map (f a)) = p.bind fun a => q.map (g a) := by
  have swap : ∀ k : α → β → γ, (p.bind fun a => q.map (k a)) = q.bind fun b => p.map (k · b) := by
    intro k
    simp only [← PMF.bind_pure_comp, Function.comp_def]
    exact PMF.bind_comm p q _
  rw [swap f, swap g]
  exact congrArg _ (funext h)

/-- A tape of three blocks is a list of three blocks. -/
theorem ofFn_three (cs : Fin 3 → Block) : ∃ a b c, List.ofFn cs = [a, b, c] :=
  ⟨cs 0, cs 1, cs 2, by simp [List.ofFn_succ]⟩

section Protocol

variable (bad : Block → Bool) (pos : List Block → Fin (2 ^ 1))

/-- The messages of the prover with the witness `w` and the coins `ω = (r, s)`. After one block
`b` it sends `w + r`, or `w` if `b` is bad. Before the other rounds it sends nothing. -/
def msg (w : Bool) (ω : Bool × Bool) : List Block → List UInt8
  | [b] => byte (xor w (!bad b && ω.1))
  | _ => []

/-- The committed columns: the shares `w + s` and `s` of the witness. -/
def rows (w : Bool) (ω : Bool × Bool) (j : Fin (2 ^ 1)) : List F128 :=
  if j = 0 then fieldRow (xor w ω.2) else fieldRow ω.2

/-- The opened positions: the one position `pos` of the blocks. -/
def opened (bs : List Block) : Finset (Fin (2 ^ 1)) := {pos bs}

/-- The game in rounds of the prover with the witness `w`. -/
def prover (w : Bool) : Prover (Bool × Bool) Block (List UInt8) (Blake2sFinal 1) :=
  blake2sRounds (rows w) (msg bad w) fun _ => opened pos

/-- The stop, on the blocks so far: after two rounds, if the first block is bad. -/
def haltAt : List Block → Bool
  | [b, _] => bad b
  | _ => false

/-- The public stop. It reads the blocks of the transcript only. -/
def halt (tr : List (List UInt8 × Block)) : Bool := haltAt bad (tr.map Prod.snd)

/-- The public test, on the blocks: the first block is not bad. -/
def goodAt : List Block → Bool
  | b :: _ => !bad b
  | [] => true

/-- The public test of a view of the format. It reads the coins of the view only. -/
def good (v : Blake2sView 1) : Bool := goodAt bad v.coins

/-- The public test of a view in rounds. It is `good` of the view of the format. -/
def goodR (v : View (List UInt8) Block (Blake2sFinal 1)) : Bool := goodAt bad (v.1.map Prod.snd)

/-! ## The stop and the test -/

/-- If the first block is not bad, no prefix of the blocks stops the run. -/
theorem haltAt_take (cs : List Block) (i : ℕ) (h : goodAt bad cs = true) :
    haltAt bad (cs.take i) = false := by
  cases cs with
  | nil => simp [haltAt]
  | cons b t =>
    have hb : bad b = false := by simpa [goodAt] using h
    cases i with
    | zero => simp [haltAt]
    | succ i =>
      rw [List.take_succ_cons]
      rcases t.take i with _ | ⟨x, _ | ⟨y, l⟩⟩ <;> simp [haltAt, hb]

/-- **A view that passes belongs to a run that did not stop.** -/
theorem toy_hgood (w : Bool) (ω : Bool × Bool) (cs : List Block)
    (hg : goodR bad ((prover bad pos w).view ω cs) = true) (i : ℕ) (_ : i < cs.length) :
    halt bad ((prover bad pos w).rounds ω [] (cs.take i)) = false := by
  rw [goodR, Prover.view, Prover.map_snd_rounds] at hg
  rw [halt, Prover.map_snd_rounds]
  exact haltAt_take bad cs i hg

/-! ## A failed attempt -/

/-- The outcome of a run on three blocks. If the first block is bad, the run stops after the
response of round 1, and that response is the witness. -/
theorem truncate_view (w : Bool) (ω : Bool × Bool) (a b c : Block) :
    truncate (halt bad) ((prover bad pos w).view ω [a, b, c]) =
      if bad a then .abort [([], a), (byte w, b)]
      else .done ((prover bad pos w).view ω [a, b, c]) := by
  rw [← Prover.replay_eq_truncate]
  by_cases h : bad a = true <;>
    simp [Prover.replay, Prover.view, Prover.rounds, halt, haltAt, prover, blake2sRounds, msg, h]

/-- **A stopped attempt shows the witness.** On a tape whose first block is bad, the interleaved
run stops with the transcript of two rounds, and the message of the second is the witness. -/
theorem toy_halted_shows_witness (w : Bool) (ω : Bool × Bool) {a : Block} (b c : Block)
    (ha : bad a = true) :
    (prover bad pos w).replay (halt bad) ω [] [a, b, c] = .abort [([], a), (byte w, b)] := by
  rw [Prover.replay_eq_truncate, truncate_view]
  simp only [ha, ↓reduceIte]

/-- **The outcome of an attempt depends on the witness.** If some block is bad, the interleaved
outcome has different laws for the two witnesses: only the witness `true` has a stopped attempt
that shows `true`. -/
theorem toy_interleaved_ne {b₀ : Block} (hb : bad b₀ = true) :
    (prover bad pos true).interleaved (halt bad) 3 (uniform (Bool × Bool)) ≠
      (prover bad pos false).interleaved (halt bad) 3 (uniform (Bool × Bool)) := by
  intro heq
  have hmem : (Result.abort [([], b₀), (byte true, b₀)] :
      Outcome (List UInt8) Block (Blake2sFinal 1)) ∈
      ((prover bad pos true).interleaved (halt bad) 3 (uniform (Bool × Bool))).support := by
    rw [Prover.interleaved_eq_coinsFirst, PMF.mem_support_map_iff]
    refine ⟨(prover bad pos true).view (false, false) [b₀, b₀, b₀], ?_, by
      simp only [truncate_view, hb, ↓reduceIte]⟩
    rw [Prover.coinsFirst, PMF.mem_support_bind_iff]
    exact ⟨(false, false), mem_support_uniform _, (PMF.mem_support_map_iff _ _ _).mpr
      ⟨fun _ => b₀, mem_support_uniform _, by simp [List.ofFn_succ]⟩⟩
  rw [heq, Prover.interleaved_eq_coinsFirst, PMF.mem_support_map_iff] at hmem
  obtain ⟨v, hv, htr⟩ := hmem
  rw [Prover.coinsFirst, PMF.mem_support_bind_iff] at hv
  obtain ⟨ω, -, hv⟩ := hv
  obtain ⟨cs, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hv
  obtain ⟨a, b, c, hl⟩ := ofFn_three cs
  rw [hl, truncate_view] at htr
  split_ifs at htr with h
  simp only [Result.abort.injEq, List.cons.injEq, Prod.mk.injEq, true_and, and_true] at htr
  exact byte_false_ne_true htr.2.1

/-- **No simulator of the whole view.** If some block is bad, no law equals the law of the
interleaved outcome for both witnesses. -/
theorem toy_no_whole_view_simulator {b₀ : Block} (hb : bad b₀ = true) :
    ¬∃ sim, ∀ w, (prover bad pos w).interleaved (halt bad) 3 (uniform (Bool × Bool)) = sim :=
  fun ⟨_, h⟩ => toy_interleaved_ne bad pos hb ((h true).trans (h false).symm)

/-! ## The attempts that pass -/

/-- The messages of the simulator with the coins `ω = (u, t)`: the bit `u` after one block. -/
def simMsg (ω : Bool × Bool) : List Block → List UInt8
  | [_] => byte ω.1
  | _ => []

/-- The simulator as a game in rounds. Its message is its first bit and its opened column is its
second bit. It has no witness. -/
def simProver : Prover (Bool × Bool) Block (List UInt8) (Blake2sFinal 1) :=
  blake2sRounds (fun ω _ => fieldRow ω.2) simMsg fun _ => opened pos

/-- The simulated law of what is kept of one attempt: the simulator's view on uniform bits and
uniform blocks, if its first block is not bad. -/
noncomputable def toySim : PMF (Option (View (List UInt8) Block (Blake2sFinal 1))) :=
  ((simProver pos).coinsFirst 3 (uniform (Bool × Bool))).map (pass (goodR bad))

/-- The change of coins between the prover with the witness `w` and the simulator, for the
blocks `l`: the mask `r` becomes the message `w + r`, and the share `s` becomes the opened
column. -/
def shift (w : Bool) (l : List Block) (ω : Bool × Bool) : Bool × Bool :=
  (xor w ω.1, if pos l = 0 then xor w ω.2 else ω.2)

/-- The change of coins is its own inverse. -/
theorem shift_involutive (w : Bool) (l : List Block) : Function.Involutive (shift pos w l) := by
  rintro ⟨r, s⟩
  by_cases h : pos l = 0 <;> cases w <;> simp [shift, h]

/-- On three blocks, what is kept of the prover's view is what is kept of the simulator's view
on the changed coins. If the first block is bad, nothing is kept of either. -/
theorem pass_view (w : Bool) (ω : Bool × Bool) (a b c : Block) :
    pass (goodR bad) ((prover bad pos w).view ω [a, b, c]) =
      pass (goodR bad) ((simProver pos).view (shift pos w [a, b, c] ω) [a, b, c]) := by
  by_cases h : bad a = true
  · have hg (v : List UInt8 × Block) (l : List (List UInt8 × Block))
        (z : Blake2sFinal 1) : goodR bad ((v.1, a) :: l, z) = false := by
      simp [goodR, goodAt, h]
    simp only [Rounds.pass, Prover.view, Prover.rounds, hg (_, a)]
    rfl
  · have hview : (prover bad pos w).view ω [a, b, c] =
        (simProver pos).view (shift pos w [a, b, c] ω) [a, b, c] := by
      refine Prod.ext ?_ ?_
      · simp [Prover.view, Prover.rounds, prover, simProver, blake2sRounds, msg, simMsg, shift, h]
      · change (⟨opened pos [a, b, c], fun j _ => rows w ω j⟩ : Blake2sFinal 1) =
          ⟨opened pos [a, b, c], fun j _ => fieldRow (shift pos w [a, b, c] ω).2⟩
        refine congrArg (Blake2sFinal.mk _) (funext₂ fun j hj => ?_)
        obtain rfl := Finset.mem_singleton.mp hj
        simp only [rows, shift]
        split_ifs <;> rfl
    rw [hview]

/-- **The passing views are simulated, coins first.** For every witness, what is kept of a
coins-first attempt has the law `toySim`. -/
theorem coinsFirst_pass_eq (w : Bool) :
    ((prover bad pos w).coinsFirst 3 (uniform (Bool × Bool))).map (pass (goodR bad)) =
      toySim bad pos := by
  unfold toySim Prover.coinsFirst
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
  refine bind_map_congr_swap _ _ _ _ fun cs => ?_
  obtain ⟨a, b, c, hl⟩ := ofFn_three cs
  have hfun : (fun ω => pass (goodR bad) ((prover bad pos w).view ω [a, b, c])) =
      (fun ω => pass (goodR bad) ((simProver pos).view ω [a, b, c])) ∘
        (shift_involutive pos w [a, b, c]).toPerm :=
    funext fun ω => pass_view bad pos w ω a b c
  rw [hl, hfun, ← PMF.map_comp, map_uniform_equiv]

/-- **Success only, for the interleaved game.** For every witness, what a success-only
publication keeps of one interleaved attempt with the stop `halt` has the law `toySim`. -/
theorem toy_interleaved_successOnly_eq (w : Bool) :
    ((prover bad pos w).interleaved (halt bad) 3 (uniform (Bool × Bool))).map
        (passed (goodR bad)) = toySim bad pos := by
  rw [Prover.interleaved_passed _ _ _ (toy_hgood bad pos w), coinsFirst_pass_eq]

/-- The simulator of one attempt, with its coins: two bits and three blocks. -/
noncomputable def toySimulator :
    Simulator Unit ((Bool × Bool) × (Fin 3 → Block))
      (View (List UInt8) Block (Blake2sFinal 1)) where
  coins := prodLaw (uniform (Bool × Bool)) (uniform (Fin 3 → Block))
  run _ c := (simProver pos).view c.1 (List.ofFn c.2)

/-- **Perfect success-only HVZK of the interleaved toy with retries.** The interleaved prover
that retries up to `c` times and publishes the first passing attempt has the law of the retrying
simulator. A failed attempt is recorded with its whole outcome, which shows the witness when it
stopped, and the publication drops it. -/
theorem toy_interleaved_successOnly_hvzk_capstone (c : ℕ) :
    PerfectHVZK (fun (_ : Unit) (_ : Bool) => True)
      (fun _ w => (Retry.law c (((prover bad pos w).interleaved (halt bad) 3
        (uniform (Bool × Bool))).map (classify (goodR bad) id))).map Retry.successOnly)
      (Retry.simulator (toySimulator pos) (Retry.splitBy fun v => !goodR bad v) c
        Retry.successOnly) := by
  refine interleaved_successOnly_hvzk_capstone (fun _ w => prover bad pos w)
    (fun _ _ => uniform (Bool × Bool)) 3 (fun _ => goodR bad) (fun _ => halt bad)
    (fun _ w => toy_hgood bad pos w) id _ (fun _ w _ => ?_) c
  have h := congrArg (PMF.map ofOption) (coinsFirst_pass_eq bad pos w)
  have e : (Retry.forget ∘ Retry.splitBy fun v => !goodR bad v) = ofOption ∘ pass (goodR bad) :=
    funext (forget_splitBy (goodR bad))
  rw [PMF.map_comp, PMF.map_comp, e, ← PMF.map_comp, h, toySim, PMF.map_comp, ← e]
  refine congrArg (PMF.map _) ?_
  rw [Simulator.law, toySimulator, prodLaw_map]
  rfl

end Protocol

/-! ## The hashed protocol -/

section Hashed

variable (bad : Block → Bool) (pos : List Block → Fin (2 ^ 1)) (ctx : Context)
  (paths : List (List Digest) → Finset (Fin (2 ^ 1)) → List Digest) {Aux β : Type}

/-- **Zero knowledge of the hashed toy with retries, in the random-oracle model.** For every
witness `w` and every observer within the budgets `q₁` and `q₃`, the hashed prover that stops
when `halt` holds and retries up to `c` times is within `blake2sForgetBound 1 3 c q₁ q₃ 0` of the
forgetting simulator on `toySim`, which has no witness. The stopped attempts of this prover have
hashed the witness (`toy_halted_shows_witness`). -/
theorem toy_fiatShamir_halt_forget_error_bound (w : Bool) (c : ℕ) {q₁ q₃ : Blake2sOracle → ℕ}
    {pre : Blake2sComp Aux} {post : Option Blake2sProof → Aux → Blake2sComp β}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃) :
    EventClose
      (fsHaltRealGame (blake2sProver ctx 1 paths (rows w) (msg bad w) fun _ => opened pos) 3 c
        (uniform (Bool × Bool)) (good bad)
        ((blake2sRoundProver ctx 1 paths (rows w) (msg bad w) fun _ => opened pos).fsHalt
          (halt bad)) pre post)
      (fsForgetSimGame (blake2sFormat ctx 1 paths) c
        ((toySim bad pos).map (Option.map (blake2sReading ctx 1 paths).toView)) pre post)
      (blake2sForgetBound 1 3 c q₁ q₃ 0) := by
  refine blake2s_rounds_fiatShamir_halt_forget_error_bound ctx paths (rows w) (msg bad w)
    (fun _ => opened pos) (fun ω bs => ?_) 3 c (uniform (Bool × Bool)) (toySim bad pos) (good bad)
    (halt bad) (toy_hgood bad pos w) ?_ hpre hpost
  · unfold msg
    split <;> simp [byte]
  · exact (eventClose_zero_iff.mpr (toy_interleaved_successOnly_eq bad pos w))

end Hashed

/-! ## A bad block exists -/

/-- A test of a block: its first byte is zero. -/
def zeroByte (b : Block) : Bool := b[0] == 0

/-- With the test `zeroByte`, the outcome of an attempt of the toy depends on the witness. -/
theorem toy_zeroByte_interleaved_ne (pos : List Block → Fin (2 ^ 1)) :
    (prover zeroByte pos true).interleaved (halt zeroByte) 3 (uniform (Bool × Bool)) ≠
      (prover zeroByte pos false).interleaved (halt zeroByte) 3 (uniform (Bool × Bool)) :=
  toy_interleaved_ne zeroByte pos (b₀ := Vector.replicate 32 0) (by decide)

end PQZcash.Hinoki.ZK.RoundsToy
