module

public import PQZcash.Hinoki.ZK.RecoveryRomRetry

@[expose] public section

/-!
# Tapes on which the step list of the Recovery proof completes

The random-oracle endpoints compare two games that both publish nothing when every attempt
fails. For parameters on which every attempt fails such a statement holds and says nothing: for
example pivots that repeat a pad, for which the pin solve never succeeds. This file gives a tape
on which the step list completes. `RecoveryRomRustPass.lean` derives from it that one simulated
attempt keeps something with positive probability.

## Results

* `Schedule.Kind.sim_isDone`, `Schedule.simulate_isDone`: the simulator of a step list completes
  on a tape on which no rule stops (`Schedule.TapeContinues`).
-/

namespace PQZcash.Hinoki.ZK

open scoped ENNReal

namespace Schedule

section Continues

variable {Φ Γ : Type} {𝔖 : Sorts Φ Γ}

/-- The rule of a step does not stop the simulated step on the simulator's coins `c` from the
public state `q`. For a product the challenge is not zero. For trace packing both rules
answer. -/
def Kind.Continues {Q Why : Type} : (k : Kind Φ Γ) → k.Rule 𝔖 Q Why → Q → k.SimCoin 𝔖 → Prop
  | .coins _, rule, q, c => rule q c = none
  | .free _ _, _, _, _ => True
  | .mask _ _ _, rule, q, c => rule q c.1 c.2 = none
  | .xor _ _ _, rule, q, c => rule q c.1 c.2 = none
  | .triple _ _, rule, q, c => rule q c.1.1 c.2 ≠ 0
  | .trace _ _ _, rule, q, c =>
      ∃ δ η, rule.1 q (fun i => Trace.hilbert (c.1.1 i)) c.2.1 = .done δ ∧
        rule.2 q (fun i => Trace.hilbert (c.1.1 i)) δ c.1.2 c.2.2 = .done η

/-- A simulated step whose rule does not stop completes. -/
theorem Kind.sim_isDone {Ev X Ctx Why : Type} {k : Kind Φ Γ} {rec : k.Record 𝔖 → Ev}
    {stop : k.Stopped 𝔖 Why → X} {rule : k.Rule 𝔖 (Log Ev Ctx) Why} {q : Log Ev Ctx}
    {c : k.SimCoin 𝔖} (h : k.Continues rule q c) :
    ∃ q', k.sim rec stop rule q c = .done q' := by
  cases k with
  | coins _ =>
    change rule q c = none at h
    refine ⟨q.push [rec c], ?_⟩
    simp only [Kind.sim, h]
  | free _ _ => exact ⟨_, rfl⟩
  | mask _ _ _ =>
    change rule q c.1 c.2 = none at h
    refine ⟨q.push [rec (c.1, c.2)], Result.mapAbort_eq_done.mpr ?_⟩
    simp only [Mask.simStage, Mask.advance, Mask.simulate, h, verdict]
  | xor _ _ _ =>
    change rule q c.1 c.2 = none at h
    refine ⟨q.push [rec (c.1, c.2)], Result.mapAbort_eq_done.mpr ?_⟩
    simp only [Xor.simStage, Xor.advance, h, verdict]
  | triple _ _ =>
    change rule q c.1.1 c.2 ≠ 0 at h
    refine ⟨q.push [rec (c.1.1, rule q c.1.1 c.2, c.1.2, c.2)], Result.mapAbort_eq_done.mpr ?_⟩
    simp only [Triple.simStage, Triple.advance, Triple.simulate, Triple.reply, h, ↓reduceIte]
  | trace _ _ _ =>
    obtain ⟨δ, η, h₁, h₂⟩ := h
    refine ⟨q.push [rec (⟨fun i => Trace.hilbert (c.1.1 i), δ, c.1.2, η⟩, c.2)],
      Result.mapAbort_eq_done.mpr ?_⟩
    simp only [Trace.simStage, Trace.advance, Trace.simulate, Trace.settle, Trace.close, h₁, h₂]

variable {L : Type} {kind : L → Kind Φ Γ} {Stmt HC Hd Pins Why Data : Type} [AddCommGroup Data]
  [Module 𝔖.B Data]

/-- No rule of the replay `R` stops on the simulator's tape `c`, from any public state. -/
def TapeContinues (R : Replay 𝔖 kind Stmt HC Hd Pins Why Data) :
    (sch : List L) → SimTape 𝔖 kind sch → Prop
  | [], _ => True
  | l :: r, c => (∀ q, (kind l).Continues (R.rule l) q c.1) ∧ TapeContinues R r c.2

/-- The simulator of a step list completes on a tape on which no rule stops. -/
theorem simulate_isDone (R : Replay 𝔖 kind Stmt HC Hd Pins Why Data) :
    ∀ (sch : List L) (q : Pub 𝔖 kind Stmt Hd Pins) (c : SimTape 𝔖 kind sch),
      TapeContinues R sch c → ∃ q', simulate R sch q c = .done q'
  | [], q, _, _ => ⟨q, rfl⟩
  | l :: r, q, c, h => by
    obtain ⟨q₁, h₁⟩ : ∃ q₁, simStep R l q c.1 = .done q₁ := Kind.sim_isDone (h.1 q)
    obtain ⟨q', h₂⟩ := simulate_isDone R r q₁ c.2 h.2
    refine ⟨q', ?_⟩
    change (simStep R l q c.1).bind (fun q₁ => simulate R r q₁ c.2) = .done q'
    rw [h₁, Result.bind_done]
    exact h₂

/-- If every step has possible coins of the simulator on which its rule does not stop, the
step list has a possible tape on which no rule stops. -/
theorem exists_tapeContinues [𝔖.Finite] (R : Replay 𝔖 kind Stmt HC Hd Pins Why Data)
    (ν : Laws 𝔖 HC)
    (h : ∀ l, ∃ s ∈ ((kind l).simLaw ν.coin).support, ∀ q, (kind l).Continues (R.rule l) q s) :
    ∀ sch : List L, ∃ t ∈ (simLaw ν sch).support, TapeContinues R sch t
  | [] => ⟨(), (PMF.mem_support_pure_iff _ _).mpr rfl, trivial⟩
  | l :: r => by
    obtain ⟨s, hs, hc⟩ := h l
    obtain ⟨t, ht, htc⟩ := exists_tapeContinues R ν h r
    exact ⟨(s, t), mem_support_prodLaw.mpr ⟨hs, ht⟩, hc, htc⟩

/-! ### Possible coins on which a step does not stop, by kind -/

section Exists

variable [𝔖.Finite] {Q Why : Type} (ν : (c : Γ) → PMF (𝔖.Coin c))

/-- A coin step continues on a possible coin `s` at which its rule never stops. Each lemma of
this section supplies, for one kind of step, the hypothesis of `exists_tapeContinues`, and the
`RecoveryRomRustPass` applies them step by step. -/
theorem Kind.exists_coins (c : Γ) (rule : (Kind.coins c : Kind Φ Γ).Rule 𝔖 Q Why)
    (s : 𝔖.Coin c) (hs : s ∈ (ν c).support) (h : ∀ q, rule q s = none) :
    ∃ t ∈ ((Kind.coins c : Kind Φ Γ).simLaw ν).support,
      ∀ q, (Kind.coins c : Kind Φ Γ).Continues rule q t :=
  ⟨s, hs, h⟩

/-- A free step has no rule that can stop it, so its trivial simulated coin continues. -/
theorem Kind.exists_free (n : ℕ) (w : Fin n → ℕ)
    (rule : (Kind.free n w : Kind Φ Γ).Rule 𝔖 Q Why) :
    ∃ t ∈ ((Kind.free n w : Kind Φ Γ).simLaw ν).support,
      ∀ q : Q, (Kind.free n w : Kind Φ Γ).Continues rule q t :=
  ⟨(), (PMF.mem_support_pure_iff _ _).mpr rfl, fun _ => trivial⟩

/-- A mask step continues on a possible coin `s` at which its rule never stops; the mask part of
the simulated coin is taken to be zero, a possible value of the uniform mask. -/
theorem Kind.exists_mask (φ : Φ) (n : ℕ) (c : Γ)
    (rule : (Kind.mask φ n c : Kind Φ Γ).Rule 𝔖 Q Why) (s : 𝔖.Coin c)
    (hs : s ∈ (ν c).support) (h : ∀ q m, rule q m s = none) :
    ∃ t ∈ ((Kind.mask φ n c : Kind Φ Γ).simLaw ν).support,
      ∀ q, (Kind.mask φ n c : Kind Φ Γ).Continues rule q t :=
  ⟨(0, s), mem_support_prodLaw.mpr ⟨mem_support_uniform _, hs⟩, fun q => h q 0⟩

/-- The same as `Kind.exists_mask` for an xor step, with the zero mask words. -/
theorem Kind.exists_xor (n : ℕ) (w : Fin n → ℕ) (c : Γ)
    (rule : (Kind.xor n w c : Kind Φ Γ).Rule 𝔖 Q Why) (s : 𝔖.Coin c)
    (hs : s ∈ (ν c).support) (h : ∀ q m, rule q m s = none) :
    ∃ t ∈ ((Kind.xor n w c : Kind Φ Γ).simLaw ν).support,
      ∀ q, (Kind.xor n w c : Kind Φ Γ).Continues rule q t :=
  ⟨(fun _ => 0, s), mem_support_prodLaw.mpr ⟨mem_support_uniform _, hs⟩, fun q => h q _⟩

/-- A product step continues on a possible coin `s` at which its challenge is never zero; the
uniform parts of the simulated coin are taken to be zero. -/
theorem Kind.exists_triple (φ : Φ) (c : Γ)
    (rule : (Kind.triple φ c : Kind Φ Γ).Rule 𝔖 Q Why) (s : 𝔖.Coin c)
    (hs : s ∈ (ν c).support) (h : ∀ q m, rule q m s ≠ 0) :
    ∃ t ∈ ((Kind.triple φ c : Kind Φ Γ).simLaw ν).support,
      ∀ q, (Kind.triple φ c : Kind Φ Γ).Continues rule q t :=
  ⟨(((0, 0), (0, 0)), s), mem_support_prodLaw.mpr
    ⟨mem_support_prodLaw.mpr ⟨mem_support_uniform _, mem_support_uniform _⟩, hs⟩,
    fun q => h q _⟩

/-- A trace-packing step continues on possible coins `s₁`, `s₂` at which both of its rules
answer, from every public state and every input; the uniform part of the simulated coin is taken
to be zero. -/
theorem Kind.exists_trace (n : ℕ) (c₁ c₂ : Γ)
    (rule : (Kind.trace n c₁ c₂ : Kind Φ Γ).Rule 𝔖 Q Why) (s₁ : 𝔖.Coin c₁) (s₂ : 𝔖.Coin c₂)
    (hs₁ : s₁ ∈ (ν c₁).support) (hs₂ : s₂ ∈ (ν c₂).support)
    (h : ∀ q u, ∃ δ, rule.1 q u s₁ = .done δ ∧ ∀ a, ∃ η, rule.2 q u δ a s₂ = .done η) :
    ∃ t ∈ ((Kind.trace n c₁ c₂ : Kind Φ Γ).simLaw ν).support,
      ∀ q, (Kind.trace n c₁ c₂ : Kind Φ Γ).Continues rule q t := by
  refine ⟨((0, 0), (s₁, s₂)), mem_support_prodLaw.mpr
    ⟨mem_support_uniform _, mem_support_prodLaw.mpr ⟨hs₁, hs₂⟩⟩, fun q => ?_⟩
  obtain ⟨δ, h₁, h₂⟩ := h q fun i => Trace.hilbert ((0 : Fin n → 𝔖.B) i)
  obtain ⟨η, h₃⟩ := h₂ 0
  exact ⟨δ, η, h₁, h₃⟩

end Exists

end Continues

end Schedule

end PQZcash.Hinoki.ZK
