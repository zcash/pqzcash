module

public import Mathlib.Algebra.Field.Basic
public import PQZcash.Hinoki.ZK.Stage

@[expose] public section

/-!
# A masked multiplication checked by a sacrificed triple

The prover proves a product `l * r` of two private operands without sending them. It holds two
committed triples `(a, b, a * b)` and `(a', b', a' * b')`. It sends the masked operands
`X = l + a` and `Y = r + b`. After the verifier's challenge `τ ≠ 0` it sends `d = a - τ * a'` and
`e = b - b'`. This file proves that the verifier's view of that exchange can be produced without
the operands or the triples.

## Setting

`K` is a finite field. The private state `s : σ` is arbitrary and frozen. It may hold the witness
and every pad used so far, so the operands `l r : σ → K` may depend on earlier masks. Only the four
factors `a, b, a', b'` are fresh uniform draws. The products are derived from them. The verifier is
a kernel `chal` that returns `τ` from the public prefix and the announced pair, with any law. A zero
`τ` is a public abort in both worlds.

## The two experiments

* `real` draws the four factors, announces `(X, Y)`, runs the verifier, and on `τ ≠ 0` sends
  `(d, e)`. It returns the view and the factors.
* `simLaw` draws `(X, Y)` uniformly, runs the verifier, and draws `(d, e)` uniformly. It has no
  private state among its arguments.

## Results

* `real_eq_bind_recover`: the joint law of the view and the factors is a simulated view with the
  factors recovered by `recover`: `a = X - l`, `b = Y - r`, `a' = (a - d) / τ`, `b' = b - e`. On an
  abort the two alternate factors stay fresh.
* `triple_hvzk_capstone`: the view of `real` has the law `simLaw`, for every private state.
* `stage_hvzk` and `triple_stage_hvzk_capstone`: the exchange as a `Stage`, simulated by a function
  on explicit coins when the challenge is a function of verifier coins.

## The two branches of the Rust

`proof/reductions/masked_pallas.rs` checks each product in one of two ways.

* Below four products, `Exchange::mul` sends the masked operands and runs `sacrifice` at once. Each
  product is one `stage`.
* From four products on, `mul` sends only the masked operands. A product sumcheck with fresh masked
  coefficient pairs follows. It ends in one terminal product whose operands are linear in the
  earlier factors `a_i, b_i`. That product with its sacrifice is again one `stage`: its operands are
  a function of the frozen private state, and its triple has not been read before.

So the lemma here covers the products of both branches. The rounds of the sumcheck are not in this
file.
-/

namespace PQZcash.Hinoki.ZK.Triple

open PQZcash.Oracle

variable {α β γ : Type*}

/-- Drawing from `p` and mapping through `f a`, after drawing `a`, is drawing from `q` and mapping
over `p`, when `q` does not read `a`. -/
theorem bind_map_comm (p : PMF α) (q : PMF β) (f : α → β → γ) :
    (p.bind fun a => q.map (f a)) = q.bind fun b => p.map fun a => f a b := by
  simp only [← PMF.bind_pure_comp]
  exact PMF.bind_comm _ _ _

/-- The image of any law under a constant function is that constant. -/
theorem map_fun_const (p : PMF α) (b : β) : p.map (fun _ => b) = PMF.pure b :=
  PMF.map_const p b

/-- A continuation that returns `f a` at once is the image under `f`. -/
theorem bind_pure_fun (p : PMF α) (f : α → β) : (p.bind fun a => PMF.pure (f a)) = p.map f := by
  rw [← PMF.bind_pure_comp]
  rfl

/-! ## The checked identities -/

section Identities

variable {K : Type*} [CommRing K]

/-- The check of a masked operand, as `masked_product` records it: the announced value minus its
pad minus the clear operand. -/
def operandCheck (X a l : K) : K := X - a - l

/-- The product as an affine expression in the committed words `a, b, c`: `X Y - Y a - X b + c`.
With `c = a * b` it is `(X - a) * (Y - b)`. -/
def productClaim (X Y a b c : K) : K := X * Y - Y * a - X * b + c

/-- The check of the first sacrifice difference: `d - a + τ a'`. -/
def dCheck (τ d a a' : K) : K := d - a + τ * a'

/-- The check of the second sacrifice difference: `e - b + b'`. -/
def eCheck (e b b' : K) : K := e - b + b'

/-- The sacrifice check, affine in the committed words `c, a', b', c'`:
`d e - c + τ c' + τ e a' + d b'`. -/
def sacrificeCheck (τ d e c a' b' c' : K) : K := d * e - c + τ * c' + τ * e * a' + d * b'

/-- **The sacrifice identity.** When the two differences are honest, the sacrifice check is the
error of the checked triple minus `τ` times the error of the sacrificed one. So it vanishes on two
honest triples, and on two dishonest ones only if `a b - c = τ (a' b' - c')`. -/
theorem sacrificeCheck_eq (τ a b c a' b' c' : K) :
    sacrificeCheck τ (a - τ * a') (b - b') c a' b' c' = (a * b - c) - τ * (a' * b' - c') := by
  simp only [sacrificeCheck]
  ring

/-- **The honest words pass every check.** For honest messages and derived products, both operand
checks and both difference checks vanish, the product claim is `l * r`, and the sacrifice check
vanishes. -/
theorem checks_of_honest (l r a b a' b' τ : K) :
    operandCheck (l + a) a l = 0 ∧ operandCheck (r + b) b r = 0 ∧
      productClaim (l + a) (r + b) a b (a * b) = l * r ∧
      dCheck τ (a - τ * a') a a' = 0 ∧ eCheck (b - b') b b' = 0 ∧
      sacrificeCheck τ (a - τ * a') (b - b') (a * b) a' b' (a' * b') = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [operandCheck]; ring
  · simp only [operandCheck]; ring
  · simp only [productClaim]; ring
  · simp only [dCheck]; ring
  · simp only [eCheck]; ring
  · rw [sacrificeCheck_eq]; ring

end Identities

/-! ## The view and the two experiments -/

variable {K : Type*} [Field K] [DecidableEq K] {σ σ' Pref V E : Type*}

/-- The four fresh factors: `(a, b)` of the checked triple and `(a', b')` of the sacrificed one. -/
abbrev Factors (K : Type*) := (K × K) × (K × K)

/-- The verifier's view of the exchange: the announced pair `(X, Y)`, then either the challenge
`τ` with the differences `(d, e)` or a public abort on `τ = 0`. -/
@[ext]
structure View (K : Type*) where
  /-- The masked operands `(X, Y)`. -/
  announced : K × K
  /-- The challenge and the two differences, or the abort on a zero challenge. -/
  outcome : Result Unit (K × (K × K))
  deriving DecidableEq

/-- The verifier's side of the exchange, shared by both worlds. From the announced pair `m`, the
challenge `τ` and the differences `de` it forms the view. On `τ = 0` the differences are not sent. -/
def reply (m : K × K) (τ : K) (de : K × K) : View K :=
  ⟨m, if τ = 0 then .abort () else .done (τ, de)⟩

/-- The honest masked operands: the clear operands plus the factors `a, b`. -/
def announce (l r : σ → K) (s : σ) (w : Factors K) : K × K :=
  (l s + w.1.1, r s + w.1.2)

/-- The honest differences after the challenge `τ`: `d = a - τ a'` and `e = b - b'`. -/
def respond (τ : K) (w : Factors K) : K × K :=
  (w.1.1 - τ * w.2.1, w.1.2 - w.2.2)

/-- The factors recovered from a view: `a = X - l`, `b = Y - r`, and on `τ ≠ 0`
`a' = (a - d) / τ`, `b' = b - e`. On `τ = 0` the alternate factors are the extra draw `alt`. Only
the proof runs it. -/
def recover (l r : σ → K) (s : σ) (m : K × K) (τ : K) (de alt : K × K) : Factors K :=
  ((m.1 - l s, m.2 - r s),
    if τ = 0 then alt else ((m.1 - l s - de.1) / τ, m.2 - r s - de.2))

section Experiments

variable [Fintype K]

/-- The real exchange. It draws the four factors, announces the masked operands, runs the verifier
`chal` on the prefix and that pair, and replies with the differences. It returns the view and the
factors, which stay private. -/
noncomputable def real (chal : Pref → K × K → PMF K) (l r : σ → K) (pre : Pref) (s : σ) :
    PMF (View K × Factors K) :=
  (uniform (Factors K)).bind fun w =>
    (chal pre (announce l r s w)).map fun τ => (reply (announce l r s w) τ (respond τ w), w)

/-- The verifier's view of the real exchange. -/
noncomputable def realView (chal : Pref → K × K → PMF K) (l r : σ → K) (pre : Pref) (s : σ) :
    PMF (View K) :=
  (real chal l r pre s).map Prod.fst

/-- The simulated exchange. It draws the announced pair uniformly, runs the verifier, and draws the
differences uniformly. Its arguments are public. -/
noncomputable def simLaw (chal : Pref → K × K → PMF K) (pre : Pref) : PMF (View K) :=
  (uniform (K × K)).bind fun m => (chal pre m).bind fun τ => (uniform (K × K)).map (reply m τ)

/-- On a nonzero challenge, the alternate factors `(a', b')` and the differences `(d, e)`
correspond one to one, for fixed `(a, b)`. -/
def diffEquiv (ab : K × K) {τ : K} (hτ : τ ≠ 0) : (K × K) ≃ (K × K) where
  toFun alt := (ab.1 - τ * alt.1, ab.2 - alt.2)
  invFun de := ((ab.1 - de.1) / τ, ab.2 - de.2)
  left_inv alt := by
    simp only [sub_sub_cancel]
    rw [mul_div_cancel_left₀ _ hτ]
  right_inv de := by
    simp only [sub_sub_cancel]
    rw [mul_div_cancel₀ _ hτ, sub_sub_cancel]

/-- The change of variables for the alternate factors. For fixed `(a, b)`, announced pair `m` and
challenge `τ`, drawing `(a', b')` and replying is drawing `(d, e)` and then recovering `(a', b')`,
or keeping a fresh draw on `τ = 0`. -/
theorem map_reply_alt (m ab : K × K) (τ : K) :
    (uniform (K × K)).map (fun alt => (reply m τ (respond τ (ab, alt)), (ab, alt))) =
      (uniform (K × K)).bind fun de => (uniform (K × K)).map fun alt =>
        (reply m τ de, (ab, if τ = 0 then alt else ((ab.1 - de.1) / τ, ab.2 - de.2))) := by
  by_cases hτ : τ = 0
  · -- On a zero challenge the reply reads no difference, so the draw of `(d, e)` is unused.
    subst hτ
    simp only [reply, ↓reduceIte]
    rw [PMF.bind_const]
  · -- On a nonzero challenge the reply reads `diffEquiv` of the alternate factors.
    simp only [hτ, ↓reduceIte, map_fun_const, bind_pure_fun]
    let e := diffEquiv ab hτ
    have h : (fun alt => (reply m τ (respond τ (ab, alt)), (ab, alt))) =
        (fun de => (reply m τ de, (ab, ((ab.1 - de.1) / τ, ab.2 - de.2)))) ∘ e := by
      funext alt
      simp only [Function.comp_apply]
      rw [show ((ab.1 - (e alt).1) / τ, ab.2 - (e alt).2) = e.symm (e alt) from rfl,
        e.symm_apply_apply]
      rfl
    rw [h, ← PMF.map_comp, map_uniform_equiv]

/-- **The real exchange is a simulated one with the factors recovered.** The joint law of the view
and the four factors in `real` is a simulated view followed by `recover`, which reads one more
uniform pair for the alternate factors in case of an abort. The proof translates `(a, b)` by the
clear operands and changes variables from `(a', b')` to `(d, e)`. -/
theorem real_eq_bind_recover (chal : Pref → K × K → PMF K) (l r : σ → K) (pre : Pref) (s : σ) :
    real chal l r pre s =
      (uniform (K × K)).bind fun m => (chal pre m).bind fun τ =>
        (uniform (K × K)).bind fun de => (uniform (K × K)).map fun alt =>
          (reply m τ de, recover l r s m τ de alt) := by
  rw [real, bind_uniform_prod]
  -- Draw the alternate factors after the challenge, which does not read them.
  simp only [show ∀ ab alt, announce l r s (ab, alt) = (l s, r s) + ab from fun _ _ => rfl,
    bind_map_comm _ (chal pre _) _, map_reply_alt]
  -- Translate `(a, b)` by the clear operands: it becomes the announced pair minus them.
  exact bind_uniform_add_left_hidden (l s, r s) fun m ab => (chal pre m).bind fun τ =>
    (uniform (K × K)).bind fun de => (uniform (K × K)).map fun alt =>
      (reply m τ de, (ab, if τ = 0 then alt else ((ab.1 - de.1) / τ, ab.2 - de.2)))

/-- **Perfect HVZK of the sacrificed multiplication.** For every private state, every pair of
operand functions, every verifier kernel and prefix, the view of the real exchange has the law of
the simulated one. The view holds `(X, Y)`, then `τ` with `(d, e)` or the abort on `τ = 0`. -/
theorem triple_hvzk_capstone (chal : Pref → K × K → PMF K) (l r : σ → K) (pre : Pref) (s : σ) :
    realView chal l r pre s = simLaw chal pre := by
  rw [realView, real_eq_bind_recover, simLaw]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, map_fun_const, bind_pure_fun]

/-- Every outcome of `real` is the reply to the honest masked operands with some challenge in the
support of the verifier. -/
theorem exists_reply_of_mem_support_real {chal : Pref → K × K → PMF K} {l r : σ → K} {pre : Pref}
    {s : σ} {view : View K} {w : Factors K} (h : (view, w) ∈ (real chal l r pre s).support) :
    ∃ τ, view = reply (announce l r s w) τ (respond τ w) := by
  rw [real, PMF.mem_support_bind_iff] at h
  obtain ⟨w', -, h⟩ := h
  rw [PMF.mem_support_map_iff] at h
  obtain ⟨τ, -, h⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  exact ⟨τ, rfl⟩

end Experiments

/-! ## A verifier with a tape of coins -/

/-- The simulator of the exchange as a function on explicit coins, for a verifier that computes
`τ` as `challenge pre m v` from a tape `v`. The coins are the announced pair, the verifier's tape
and the differences. -/
def simulate (challenge : Pref → K × K → V → K) (pre : Pref) (coins : (K × K) × (V × (K × K))) :
    View K :=
  reply coins.1 (challenge pre coins.1 coins.2.1) coins.2.2

section PublicCoin

variable [Fintype K]

/-- The kernel of a verifier that draws a tape with law `vcoins` and computes `τ` from it. -/
noncomputable def publicCoin (vcoins : PMF V) (challenge : Pref → K × K → V → K) :
    Pref → K × K → PMF K :=
  fun pre m => vcoins.map (challenge pre m)

/-- The law of the simulator's coins: a uniform pair, the verifier's tape, and an independent
uniform pair. -/
noncomputable def coins (vcoins : PMF V) : PMF ((K × K) × (V × (K × K))) :=
  prodLaw (uniform (K × K)) (prodLaw vcoins (uniform (K × K)))

/-- For a verifier with a tape, `simLaw` is the law of `simulate` on `coins`. -/
theorem simLaw_publicCoin (vcoins : PMF V) (challenge : Pref → K × K → V → K) (pre : Pref) :
    simLaw (publicCoin vcoins challenge) pre = (coins vcoins).map (simulate challenge pre) := by
  simp only [simLaw, publicCoin, coins, prodLaw_map, PMF.bind_map, Function.comp_def]
  rfl

end PublicCoin

/-! ## The exchange as a stage -/

/-- What is public about an aborted exchange: the public state when it began and the announced
pair. The reason, a zero challenge, is implied. -/
abbrev Abort (Pref K : Type*) := Pref × (K × K)

/-- The public state after the exchange. On a completed view the prefix grows by `extend` with the
announced pair, `τ` and the differences. On an abort the result is the abort. -/
def advance (extend : Pref → K × K → K → K × K → Pref) (pre : Pref) (view : View K) :
    Result (Abort Pref K) Pref :=
  match view.outcome with
  | .done (τ, de) => .done (extend pre view.announced τ de)
  | .abort _ => .abort (pre, view.announced)

/-- The end of a real exchange: `advance` on the public side, and the private state updated by
`next` from the old state, the factors and the challenge. -/
def finish (extend : Pref → K × K → K → K × K → Pref) (next : σ → Factors K → K → σ')
    (pre : Pref) (s : σ) (x : View K × Factors K) : Result (Abort Pref K) (Pref × σ') :=
  match x.1.outcome with
  | .done (τ, de) => .done (extend pre x.1.announced τ de, next s x.2 τ)
  | .abort _ => .abort (pre, x.1.announced)

omit [Field K] [DecidableEq K] in
/-- The public part of `finish` is `advance`. -/
theorem map_fst_finish (extend : Pref → K × K → K → K × K → Pref) (next : σ → Factors K → K → σ')
    (pre : Pref) (s : σ) (x : View K × Factors K) :
    (finish extend next pre s x).map Prod.fst = advance extend pre x.1 := by
  obtain ⟨⟨m, outcome⟩, w⟩ := x
  cases outcome <;> rfl

/-- The simulated exchange as a stage on explicit coins: `simulate` followed by `advance`. -/
def simStage (challenge : Pref → K × K → V → K) (extend : Pref → K × K → K → K × K → Pref) :
    SimStage Pref ((K × K) × (V × (K × K))) (Abort Pref K) Pref :=
  fun pre c => advance extend pre (simulate challenge pre c)

section StageSection

variable [Fintype K]

/-- The real exchange as a stage. The private state `s` gives the operands `l s` and `r s`. After
a challenge `τ` the private state is `next s w τ`, which may record the factors `w`. -/
noncomputable def stage (chal : Pref → K × K → PMF K) (extend : Pref → K × K → K → K × K → Pref)
    (l r : σ → K) (next : σ → Factors K → K → σ') : Stage Pref σ (Abort Pref K) Pref σ' :=
  fun pre s => (real chal l r pre s).map (finish extend next pre s)

/-- The law of the simulated exchange as a stage: `simLaw` followed by `advance`. -/
noncomputable def simStageLaw (chal : Pref → K × K → PMF K)
    (extend : Pref → K × K → K → K × K → Pref) : SimLaw Pref (Abort Pref K) Pref :=
  fun pre => (simLaw chal pre).map (advance extend pre)

/-- For a verifier with a tape, `simStageLaw` is the law of `simStage` on `coins`. -/
theorem simStage_law (vcoins : PMF V) (challenge : Pref → K × K → V → K)
    (extend : Pref → K × K → K → K × K → Pref) :
    (simStage challenge extend).law (coins vcoins) =
      simStageLaw (publicCoin vcoins challenge) extend := by
  funext pre
  rw [simStageLaw, simLaw_publicCoin, PMF.map_comp]
  rfl

/-- Every completed outcome of the real stage comes from some factors `w` and a challenge `τ ≠ 0`:
the next public state extends the prefix by the honest messages, and the next private state is
`next s w τ`. -/
theorem exists_of_done_mem_support_stage {chal : Pref → K × K → PMF K}
    {extend : Pref → K × K → K → K × K → Pref} {l r : σ → K} {next : σ → Factors K → K → σ'}
    {pre pre' : Pref} {s : σ} {s' : σ'}
    (h : .done (pre', s') ∈ (stage chal extend l r next pre s).support) :
    ∃ (w : Factors K) (τ : K), τ ≠ 0 ∧ s' = next s w τ ∧
      pre' = extend pre (announce l r s w) τ (respond τ w) := by
  rw [stage, PMF.mem_support_map_iff] at h
  obtain ⟨⟨view, w⟩, hmem, hfin⟩ := h
  obtain ⟨τ, rfl⟩ := exists_reply_of_mem_support_real hmem
  by_cases hτ : τ = 0
  · simp [finish, reply, hτ] at hfin
  · simp only [finish, reply, hτ, ↓reduceIte, Result.done.injEq, Prod.mk.injEq] at hfin
    obtain ⟨rfl, rfl⟩ := hfin
    exact ⟨w, τ, hτ, rfl, rfl⟩

/-- **The sacrificed multiplication is a simulated stage.** Its view has the law `simStageLaw` for
every private state. The invariants are arbitrary, provided one completed real step takes `Inv`
to `Inv'` (`hstep`). -/
theorem stage_hvzk (chal : Pref → K × K → PMF K) (extend : Pref → K × K → K → K × K → Pref)
    (l r : σ → K) (next : σ → Factors K → K → σ') {Inv : Pref → σ → Prop}
    {Inv' : Pref → σ' → Prop}
    (hstep : ∀ pre s, Inv pre s → ∀ (w : Factors K) (τ : K), τ ≠ 0 →
      Inv' (extend pre (announce l r s w) τ (respond τ w)) (next s w τ)) :
    StageHVZK Inv (stage chal extend l r next) (simStageLaw chal extend) Inv' where
  view_eq pre s _ := by
    rw [Stage.view, stage, PMF.map_comp, simStageLaw, ← triple_hvzk_capstone chal l r pre s,
      realView, PMF.map_comp]
    exact congrArg (fun f => PMF.map f _) (funext fun x => map_fst_finish extend next pre s x)
  inv pre s hp pre' s' hmem := by
    obtain ⟨w, τ, hτ, rfl, rfl⟩ := exists_of_done_mem_support_stage hmem
    exact hstep pre s hp w τ hτ

/-- **The sacrificed multiplication as a stage, on coins.** For a verifier with a tape, the real
stage is simulated by `simStage` on `coins`, between any invariants that one completed real step
preserves. -/
theorem triple_stage_hvzk_capstone (vcoins : PMF V) (challenge : Pref → K × K → V → K)
    (extend : Pref → K × K → K → K × K → Pref) (l r : σ → K) (next : σ → Factors K → K → σ')
    {Inv : Pref → σ → Prop} {Inv' : Pref → σ' → Prop}
    (hstep : ∀ pre s, Inv pre s → ∀ (w : Factors K) (τ : K), τ ≠ 0 →
      Inv' (extend pre (announce l r s w) τ (respond τ w)) (next s w τ)) :
    StageHVZK Inv (stage (publicCoin vcoins challenge) extend l r next)
      ((simStage challenge extend).law (coins vcoins)) Inv' := by
  rw [simStage_law]
  exact stage_hvzk _ extend l r next hstep

end StageSection

end PQZcash.Hinoki.ZK.Triple
