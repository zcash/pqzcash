module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.RingSwitch.ReplayLeads
public import PQZcash.Hinoki.Soundness.BinaryGates.Bindings

@[expose] public section

/-!
# Replaying the weights of the bound bits, with answers that solve the target

The leads of the scalar of the batch and of the opening (`betaLead`, and `openingRoundLead`,
`deltaLead`, `etaLead` through `firstLead`) run the step of the weights of the bound bits
(`bindingStep`), whose weights are answers of the oracle `bindingWeights` that a history does
not hold, and then absorb the target of the binary claim, `S + c.boundConstant weights`. Nothing
after asks more of the weights.

Every vector of weights is the expansion of some answers: `weightTables hist f` answers the
transcript as `canon hist` and each block of the keyed expansion with the bytes of the weights
`f` (`weightsFrom_weightTables`). So a run leaves a state exactly if some weights solve the one
equation of the target. `boundConstant` is the sum of the weights at the bits bound to a set bit
of a constant (`boundConstant_eq`): with no such bit it is zero whatever the weights
(`boundConstant_of_none`); with one, the weights that are zero but at the first such bit, where
the weight is the value asked for, give it (`boundConstant_solve`).

* `weightTables`, `weightBlock`: the oracles with the answers of the weights `f`.
* `bindingStep_weightTables`: an accepted run of the step of the weights from an ordinary
  context is, against `weightTables`, the run that gives the weights of `f`, and leaves the same.
* `solveWeights c v`: the weights that give `c.boundConstant` the value `v`, if any do.
-/

namespace PQZcash.Hinoki.Composition.RingSwitchTie

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec
open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.RingSwitch PQZcash.Hinoki.RingSwitch.Join
open Bitz (fieldBytes)
open PQZcash.Hinoki.RingSwitch.Gates

/-! ## The oracles of a history with the answers of given weights -/

/-- The block of the keyed expansion that holds the weights `4 * block` to `4 * block + 3` of
`f`, 16 bytes each. -/
def weightBlock (f : ℕ → F128) (block : ℕ) : Block :=
  Vector.ofFn fun i : Fin 64 => (fieldBytes (f (4 * block + i.val / 16))).getD (i.val % 16) 0

/-- **The oracles of a history, with the answers of the weights `f`**: the transcript as
`canon hist`, each block of the keyed expansion of any seed with the bytes of `f`. -/
def weightTables (hist : List Transcript.Entry) (f : ℕ → F128) : blake3.Tables
  | .bindingWeights => fun query => weightBlock f query.2
  | .transcript => canon hist .transcript
  | .merkleLeaf => canon hist .merkleLeaf
  | .merkleSaltedLeaf => canon hist .merkleSaltedLeaf
  | .merkleNode => canon hist .merkleNode

/-- The oracles with the answers of weights answer the transcript as those of the history. -/
theorem weightTables_transcript (hist : List Transcript.Entry) (f : ℕ → F128) :
    weightTables hist f .transcript = canon hist .transcript := rfl

/-- A weight read from the oracles with the answers of `f` is that of `f`. -/
theorem bindingWeight_weightTables (hist : List Transcript.Entry) (f : ℕ → F128) (seed : Digest)
    (k : ℕ) :
    Bitz.fieldOfBytes ((bindingWeightBytes seed k).runTables (weightTables hist f)).toList
      = f k := by
  have hrun : (bindingWeightBytes seed k).runTables (weightTables hist f)
      = Vector.ofFn fun i : Fin 16 =>
        (weightBlock f (k / 4))[16 * (k % 4) + i.val]'(by have := i.isLt; omega) := rfl
  have hlist : ((bindingWeightBytes seed k).runTables (weightTables hist f)).toList
      = fieldBytes (f k) := by
    rw [hrun, Vector.toList_ofFn]
    apply List.ext_getElem
    · rw [List.length_ofFn, Bitz.length_fieldBytes]
    · intro i hi _
      rw [List.getElem_ofFn]
      simp only [weightBlock, Vector.getElem_ofFn]
      rw [List.length_ofFn] at hi
      have hdiv : (16 * (k % 4) + i) / 16 = k % 4 := by omega
      have hmod : (16 * (k % 4) + i) % 16 = i := by omega
      have hk : 4 * (k / 4) + k % 4 = k := by omega
      rw [hdiv, hmod, hk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]
      rfl
  rw [hlist, Bitz.fieldOfBytes_fieldBytes]

/-- **The weights read from the oracles with the answers of `f` are those of `f`.** -/
theorem weightsFrom_weightTables (hist : List Transcript.Entry) (f : ℕ → F128) (seed : Digest)
    (count : ℕ) : ∀ (index : ℕ) (found : Array F128),
      (weightsFrom seed count index found).runTables (weightTables hist f)
        = found ++ ((List.range' index count).map f).toArray := by
  induction count with
  | zero => intro index found; simp [weightsFrom]
  | succ count ih =>
    intro index found
    rw [weightsFrom, runTables_bind, ih, bindingWeight_weightTables]
    apply Array.ext'
    simp [List.range'_succ]

/-- The weights of a circuit from the answers of `f`: those of its bound bits, for a circuit that
is placed apart, and none if not. -/
def boundWeights (c : Circuit) (f : ℕ → F128) : Array F128 :=
  match c.placement with
  | some _ => ((List.range c.boundBits).map f).toArray
  | none => #[]

/-! ## The step of the weights against those oracles -/

/-- What the exchange of the weights does, against any oracles. -/
theorem result_bindingExchange (count : ℕ) (O : blake3.Tables) (e : Bitz.Exchange) :
    (bindingExchange count).result O e
      = .ok ({ seed := Transcript.half (O .transcript
                 ((e.transcript.absorb bindingTag).sampleQuery 32))
               weights := (weightsFrom (Transcript.half (O .transcript
                 ((e.transcript.absorb bindingTag).sampleQuery 32))) count 0
                 (Array.mkEmpty count)).runTables O },
        { e with transcript := (((e.transcript.absorb bindingTag).sample 32).runTables O).2 }) := by
  unfold bindingExchange
  have h₁ : (RingSwitch.absorb "Halo2 BitZ binary cell bindings v1".toUTF8.toList).result O e
      = .ok ((), { e with transcript := e.transcript.absorb bindingTag }) := rfl
  have h₂ : sampleContext.result O { e with transcript := e.transcript.absorb bindingTag }
      = .ok (Transcript.half (O .transcript
          ((e.transcript.absorb bindingTag).sampleQuery 32)),
        { e with transcript :=
          (((e.transcript.absorb bindingTag).sample 32).runTables O).2 }) := rfl
  rw [Step.result_bind, h₁]
  dsimp only
  rw [Step.result_bind, h₂]
  dsimp only
  rw [Step.result_bind, result_lift]
  dsimp only
  rw [Step.result_pure]

/-- **The step of the weights, against the oracles with the answers of `f`**: an accepted run
from an ordinary context is the run that gives the weights of `f` and leaves the same, with any
stream, which it does not read. -/
theorem bindingStep_weightTables {c : Circuit} {O : blake3.Tables} {e last : Bitz.Exchange}
    {w : Array F128} (h : (bindingStep c).result O e = .ok (w, last))
    (hctx : OrdinaryContext e.transcript.context) {hist : List Transcript.Entry}
    (hprefix : last.transcript.history <+: hist) (f : ℕ → F128) (bytes : List UInt8) :
    last.bytes = e.bytes ∧ last.compactWork = e.compactWork
      ∧ (bindingStep c).result (weightTables hist f) { e with bytes := bytes }
        = .ok (boundWeights c f, { last with bytes := bytes }) := by
  unfold bindingStep at h ⊢
  unfold boundWeights
  split at h
  · rename_i placement hplacement
    rw [hplacement]
    obtain ⟨bindings, state, hbindings, h⟩ := Step.of_result_bind h
    rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [result_bindingExchange, Except.ok.injEq, Prod.mk.injEq] at hbindings
    obtain ⟨rfl, rfl⟩ := hbindings
    refine ⟨rfl, rfl, ?_⟩
    have hsample : ((e.transcript.absorb bindingTag).sample 32).runTables (weightTables hist f)
        = ((e.transcript.absorb bindingTag).sample 32).runTables O := by
      rw [runTables_sample_congr (weightTables_transcript hist f)]
      exact runTables_sample_canon (O := O) (t := e.transcript.absorb bindingTag) (n := 32)
        (out := (((e.transcript.absorb bindingTag).sample 32).runTables O).1)
        (t' := (((e.transcript.absorb bindingTag).sample 32).runTables O).2) (hist := hist)
        (by decide) hctx rfl hprefix
    rw [Step.result_bind, result_bindingExchange]
    dsimp only
    rw [Step.result_pure, weightsFrom_weightTables]
    have hafter : (((({ e with bytes := bytes } : Bitz.Exchange).transcript.absorb
        bindingTag).sample 32).runTables (weightTables hist f)).2
        = (((e.transcript.absorb bindingTag).sample 32).runTables O).2 := by
      rw [← hsample]
    rw [hafter]
    congr 2
    apply Array.ext'
    simp [List.range'_eq_map_range]
  · rename_i hplacement
    rw [hplacement]
    rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rfl⟩

/-! ## Solving the target -/

/-- The first bound bit of a circuit that is bound to a set bit of a constant. -/
def firstConstant (c : Circuit) : Option ℕ :=
  (boundList c).findIdx? fun bound => decide (bound.constant = 1)

/-- **The weights that give `c.boundConstant` the value `v`**, if any do: zero but at the first
bit bound to a set bit of a constant, where the weight is `v`. -/
def solveWeights (c : Circuit) (v : F128) : ℕ → F128 :=
  match firstConstant c with
  | some k => fun i => if i = k then v else 0
  | none => fun _ => 0

/-- The constant of a bound bit is zero or one. -/
theorem constant_eq_zero_of_ne_one (bound : BoundBit) (h : bound.constant ≠ 1) :
    bound.constant = 0 := by
  unfold BoundBit.constant at h ⊢
  split
  · rfl
  · split
    · simp_all
    · rfl

/-- With no bit bound to a set bit of a constant, the constant of the bindings is zero. -/
theorem boundConstant_of_none {c : Circuit} (h : firstConstant c = none) (w : Array F128) :
    c.boundConstant w = 0 := by
  rw [boundConstant_eq]
  unfold firstConstant at h
  rw [List.findIdx?_eq_none_iff] at h
  have hsum : ∀ (l : List BoundBit) (k : ℕ), (∀ b ∈ l, decide (b.constant = 1) = false) →
      sumFrom (fun index bound => w.getD index 0 * bound.constant) l k = 0 := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons b l ih =>
      intro k hl
      rw [sumFrom, ih (k + 1) fun b' hb' => hl b' (List.mem_cons_of_mem _ hb'),
        constant_eq_zero_of_ne_one b (by simpa using hl b List.mem_cons_self)]
      simp
  exact hsum _ 0 h

/-- **The solved weights give the constant of the bindings the value `v`**, for a circuit with a
bit bound to a set bit of a constant. -/
theorem boundConstant_solve {c : Circuit} {k : ℕ} (h : firstConstant c = some k) (v : F128)
    (w : Array F128) (hw : ∀ i < (boundList c).length, w.getD i 0 = solveWeights c v i) :
    c.boundConstant w = v := by
  have hsolve : solveWeights c v = fun i => if i = k then v else 0 := by
    unfold solveWeights
    rw [h]
  rw [boundConstant_eq]
  unfold firstConstant at h
  rw [List.findIdx?_eq_some_iff_getElem] at h
  obtain ⟨hk, hconst, -⟩ := h
  have hone : (boundList c)[k].constant = 1 := by simpa using hconst
  rw [sumFrom_eq_sum_fin, Finset.sum_eq_single (⟨k, hk⟩ : Fin (boundList c).length)]
  · simp only [Nat.zero_add, List.get_eq_getElem]
    rw [hw k hk, hone, mul_one, hsolve]
    simp
  · intro t _ htk
    simp only [Nat.zero_add, List.get_eq_getElem]
    rw [hw t t.isLt, hsolve]
    have : (t : ℕ) ≠ k := fun heq => htk (Fin.ext heq)
    simp [this]
  · simp

end PQZcash.Hinoki.Composition.RingSwitchTie
