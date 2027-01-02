module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import PQZcash.Hinoki.ZK.Triple

@[expose] public section

/-!
# Messages hidden by a fresh additive pad

Most messages of the prover have one shape: a clear value computed from the private state, plus a
fresh uniform pad. This file proves once that such a message can be simulated, for a value in any
finite commutative group. It then instantiates the result at the sumcheck rounds of the protocol.

## The generic stage

`G` is a finite commutative group, for example a tuple of field elements. The private state `s : σ`
is arbitrary and frozen: it may hold the witness and every pad used so far. The clear message is a
function `clear p s` of the public and the private state.

* `real` draws a pad `u` uniformly from a finite group `U`, announces `clear p s + φ u` for a
  surjective homomorphism `φ : U →+ G`, and runs the verifier. The plain pad has `φ = id`. Other
  choices of `φ` cover a pad scaled by a public unit or sent through a public linear map.
* `simLaw` draws the announced message uniformly and runs the verifier. It has no private state
  among its arguments.

The verifier is a kernel `chal`: from the public state and the announced message it returns a reply
or a public abort, with any law.

* `mask_hvzk_capstone`: the view of `real` has the law `simLaw`, for every private state.
* `stage_hvzk` and `mask_stage_hvzk_capstone`: the message as a `Stage`, the second simulated by a
  function on explicit coins.

## Sumcheck rounds

In every sumcheck round of the protocol the next claim is linear in the old claim and the sent
coefficients, with public weights (`linUpdate`). So the difference between the public and the clear
claim, called the correction, is the same combination of the old difference and the pads. Three
updates occur in the Rust:

* `gateUpdate`: `d` coefficients, constant first and the linear one omitted
  (`proof/reductions/pallas_gate_sumcheck/mod.rs`, `reduce_masked`). `gateReplay` is the loop of the
  Rust, and `gateUpdate_eq_eval` relates the update to the round polynomial.
* `binaryUpdate`: the same with two coefficients in characteristic two, as in
  `pcs/ring_switch/mod.rs`, `message_round`. `maskWeights` are the weights of
  `sumcheck_mask_weights`.
* `gkrUpdate`: a round of the GKR reduction, where the old claim is `(1 + y) q(0) + y q(1)` and the
  prover sends one endpoint and the leading coefficient (`pcs/gkr/mod.rs`, `reduce_round`).

The child values and sacrifice differences at the end of a GKR layer are one `Triple.stage`.
`product_checks_charTwo` matches the signs of the Rust with that file.

## Scope

The pad is drawn inside the stage, or on a tape that no other stage reads. A prover that sent a
commitment to its pads earlier needs a separate argument that the commitment hides them. Exact
uniformity of the pads is an assumption on the sampler. The sacrifice differences reuse pads that
an earlier message has read, so they are not an instance of this file.
-/

namespace PQZcash.Hinoki.ZK.Mask

open PQZcash.Oracle

variable {G U R E P P' σ σ' V γ : Type*}

/-! ## The two experiments -/

/-- The verifier's view of one masked message: the announced value, then the verifier's reply or a
public abort. -/
@[ext]
structure View (G E R : Type*) where
  /-- The announced message. -/
  announced : G
  /-- The verifier's reply, or the abort. -/
  outcome : Result E R
  deriving DecidableEq

section Experiments

variable [AddCommGroup G] [AddCommGroup U]

/-- The honest message: the clear message plus the image of the pad. -/
def announce (φ : U →+ G) (clear : P → σ → G) (p : P) (s : σ) (u : U) : G :=
  clear p s + φ u

/-- The simulated message. It draws the announced value uniformly and runs the verifier `chal`. Its
arguments are public. -/
noncomputable def simLaw [Fintype G] (chal : P → G → PMF (Result E R)) (p : P) :
    PMF (View G E R) :=
  (uniform G).bind fun m => (chal p m).map (View.mk m)

variable [Fintype U]

/-- The real message. It draws the pad, announces the masked value, and runs the verifier `chal`.
It returns the view and the pad, which stays private. -/
noncomputable def real (chal : P → G → PMF (Result E R)) (φ : U →+ G) (clear : P → σ → G) (p : P)
    (s : σ) : PMF (View G E R × U) :=
  (uniform U).bind fun u =>
    (chal p (announce φ clear p s u)).map fun res => (⟨announce φ clear p s u, res⟩, u)

/-- The verifier's view of the real message. -/
noncomputable def realView (chal : P → G → PMF (Result E R)) (φ : U →+ G) (clear : P → σ → G)
    (p : P) (s : σ) : PMF (View G E R) :=
  (real chal φ clear p s).map Prod.fst

variable [Fintype G]

/-- **Perfect HVZK of a masked message.** For every private state, every clear message function,
every verifier kernel and public state, the view of the real message has the law of the simulated
one. The view holds the announced value and the verifier's reply or abort. -/
theorem mask_hvzk_capstone (chal : P → G → PMF (Result E R)) (φ : U →+ G)
    (hφ : Function.Surjective φ) (clear : P → σ → G) (p : P) (s : σ) :
    realView chal φ clear p s = simLaw chal p := by
  -- The view reads the pad only through `φ u`, which is uniform, and then through a translation.
  rw [simLaw, ← bind_uniform_add_left (clear p s) fun m => (chal p m).map (View.mk m),
    ← map_uniform_addMonoidHom φ hφ, PMF.bind_map]
  simp only [realView, real, announce, PMF.map_bind, PMF.map_comp]
  rfl

omit [Fintype G] in
/-- Every outcome of `real` holds the honest message for its pad, and some reply of the
verifier. -/
theorem exists_of_mem_support_real {chal : P → G → PMF (Result E R)} {φ : U →+ G}
    {clear : P → σ → G} {p : P} {s : σ} {view : View G E R} {u : U}
    (h : (view, u) ∈ (real chal φ clear p s).support) :
    ∃ res ∈ (chal p (announce φ clear p s u)).support, view = ⟨announce φ clear p s u, res⟩ := by
  rw [real, PMF.mem_support_bind_iff] at h
  obtain ⟨u', -, h⟩ := h
  rw [PMF.mem_support_map_iff] at h
  obtain ⟨res, hres, h⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  exact ⟨res, hres, rfl⟩

end Experiments

/-! ## A verifier with a tape of coins -/

/-- The simulator of a masked message as a function on explicit coins, for a verifier that computes
its reply as `challenge p m v` from a tape `v`. The coins are the announced value and the tape. -/
def simulate (challenge : P → G → V → Result E R) (p : P) (coins : G × V) : View G E R :=
  ⟨coins.1, challenge p coins.1 coins.2⟩

/-- The kernel of a verifier that draws a tape with law `vcoins` and computes its reply from it. -/
noncomputable def publicCoin (vcoins : PMF V) (challenge : P → G → V → Result E R) :
    P → G → PMF (Result E R) :=
  fun p m => vcoins.map (challenge p m)

section PublicCoin

variable [AddCommGroup G] [Fintype G]

/-- For a verifier with a tape, `simLaw` is the law of `simulate` on a uniform value and an
independent tape. -/
theorem simLaw_publicCoin (vcoins : PMF V) (challenge : P → G → V → Result E R) (p : P) :
    simLaw (publicCoin vcoins challenge) p =
      (prodLaw (uniform G) vcoins).map (simulate challenge p) := by
  simp only [simLaw, publicCoin, prodLaw_map, PMF.map_comp]
  rfl

end PublicCoin

/-! ## The message as a stage -/

/-- What is public about an aborted stage: the public state when it began, the announced value, and
the verifier's reason. -/
abbrev Abort (P G E : Type*) := P × G × E

/-- The public state after the message: `step` of the old state, the announced value and the reply,
or the abort. -/
def advance (step : P → G → R → P') (p : P) (view : View G E R) : Result (Abort P G E) P' :=
  match view.outcome with
  | .done r => .done (step p view.announced r)
  | .abort e => .abort (p, view.announced, e)

/-- The end of a real stage: `advance` on the public side, and the private state updated by `next`
from the old state, the pad and the reply. -/
def finish (step : P → G → R → P') (next : σ → U → R → σ') (p : P) (s : σ)
    (x : View G E R × U) : Result (Abort P G E) (P' × σ') :=
  match x.1.outcome with
  | .done r => .done (step p x.1.announced r, next s x.2 r)
  | .abort e => .abort (p, x.1.announced, e)

/-- The public part of `finish` is `advance`. -/
theorem map_fst_finish (step : P → G → R → P') (next : σ → U → R → σ') (p : P) (s : σ)
    (x : View G E R × U) : (finish step next p s x).map Prod.fst = advance step p x.1 := by
  obtain ⟨⟨m, outcome⟩, u⟩ := x
  cases outcome <;> rfl

/-- The simulated stage on explicit coins: `simulate` followed by the public step `advance`. -/
def simStage (challenge : P → G → V → Result E R) (step : P → G → R → P') :
    SimStage P (G × V) (Abort P G E) P' :=
  fun p coins => advance step p (simulate challenge p coins)

section StageSection

variable [AddCommGroup G] [AddCommGroup U]

/-- The real stage on explicit coins, for a verifier with a tape. The coins are the pad and the
tape. -/
def coinStage (challenge : P → G → V → Result E R) (φ : U →+ G) (clear : P → σ → G)
    (step : P → G → R → P') (next : σ → U → R → σ') :
    CoinStage P σ (U × V) (Abort P G E) P' σ' :=
  fun p s coins => finish step next p s
    (⟨announce φ clear p s coins.1, challenge p (announce φ clear p s coins.1) coins.2⟩, coins.1)

/-- The law of the simulated stage: `simLaw` followed by `advance`. -/
noncomputable def simStageLaw [Fintype G] (chal : P → G → PMF (Result E R))
    (step : P → G → R → P') : SimLaw P (Abort P G E) P' :=
  fun p => (simLaw chal p).map (advance step p)

/-- For a verifier with a tape, `simStageLaw` is the law of `simStage` on a uniform value and an
independent tape. -/
theorem simStage_law [Fintype G] (vcoins : PMF V) (challenge : P → G → V → Result E R)
    (step : P → G → R → P') :
    (simStage challenge step).law (prodLaw (uniform G) vcoins) =
      simStageLaw (publicCoin vcoins challenge) step := by
  funext p
  rw [simStageLaw, simLaw_publicCoin, PMF.map_comp]
  rfl

variable [Fintype U]

/-- The real message as a stage. After a reply `r` the private state is `next s u r`, which may
record the pad `u`. -/
noncomputable def stage (chal : P → G → PMF (Result E R)) (φ : U →+ G) (clear : P → σ → G)
    (step : P → G → R → P') (next : σ → U → R → σ') : Stage P σ (Abort P G E) P' σ' :=
  fun p s => (real chal φ clear p s).map (finish step next p s)

/-- For a verifier with a tape, `stage` is the law of `coinStage` on a uniform pad and an
independent tape. -/
theorem coinStage_law (vcoins : PMF V) (challenge : P → G → V → Result E R) (φ : U →+ G)
    (clear : P → σ → G) (step : P → G → R → P') (next : σ → U → R → σ') :
    (coinStage challenge φ clear step next).law (prodLaw (uniform U) vcoins) =
      stage (publicCoin vcoins challenge) φ clear step next := by
  funext p s
  simp only [CoinStage.law, stage, real, publicCoin, prodLaw_map, PMF.map_bind, PMF.map_comp]
  rfl

/-- Every completed outcome of the real stage comes from some pad `u` and a reply `r` of the
verifier: the next public state is `step` of the honest message, and the next private state is
`next s u r`. -/
theorem exists_of_done_mem_support_stage {chal : P → G → PMF (Result E R)} {φ : U →+ G}
    {clear : P → σ → G} {step : P → G → R → P'} {next : σ → U → R → σ'} {p : P} {p' : P'} {s : σ}
    {s' : σ'} (h : .done (p', s') ∈ (stage chal φ clear step next p s).support) :
    ∃ (u : U) (r : R), .done r ∈ (chal p (announce φ clear p s u)).support ∧
      p' = step p (announce φ clear p s u) r ∧ s' = next s u r := by
  rw [stage, PMF.mem_support_map_iff] at h
  obtain ⟨⟨view, u⟩, hmem, hfin⟩ := h
  obtain ⟨res, hres, rfl⟩ := exists_of_mem_support_real hmem
  cases res with
  | abort e => simp [finish] at hfin
  | done r =>
    simp only [finish, Result.done.injEq, Prod.mk.injEq] at hfin
    obtain ⟨rfl, rfl⟩ := hfin
    exact ⟨u, r, hres, rfl, rfl⟩

variable [Fintype G]

/-- **A masked message is a simulated stage.** Its view has the law `simStageLaw` for every private
state. The invariants are arbitrary, provided one completed real step takes `Inv` to `Inv'`
(`hstep`). -/
theorem stage_hvzk (chal : P → G → PMF (Result E R)) (φ : U →+ G) (hφ : Function.Surjective φ)
    (clear : P → σ → G) (step : P → G → R → P') (next : σ → U → R → σ') {Inv : P → σ → Prop}
    {Inv' : P' → σ' → Prop}
    (hstep : ∀ p s, Inv p s → ∀ (u : U) (r : R),
      .done r ∈ (chal p (announce φ clear p s u)).support →
        Inv' (step p (announce φ clear p s u) r) (next s u r)) :
    StageHVZK Inv (stage chal φ clear step next) (simStageLaw chal step) Inv' where
  view_eq p s _ := by
    rw [Stage.view, stage, PMF.map_comp, simStageLaw, ← mask_hvzk_capstone chal φ hφ clear p s,
      realView, PMF.map_comp]
    exact congrArg (fun f => PMF.map f _) (funext fun x => map_fst_finish step next p s x)
  inv p s hp p' s' hmem := by
    obtain ⟨u, r, hr, rfl, rfl⟩ := exists_of_done_mem_support_stage hmem
    exact hstep p s hp u r hr

/-- **A masked message as a stage, on coins.** For a verifier with a tape, the real stage is
simulated by `simStage` on a uniform value and an independent tape, between any invariants that one
real step preserves. -/
theorem mask_stage_hvzk_capstone (vcoins : PMF V) (challenge : P → G → V → Result E R)
    (φ : U →+ G) (hφ : Function.Surjective φ) (clear : P → σ → G) (step : P → G → R → P')
    (next : σ → U → R → σ') {Inv : P → σ → Prop} {Inv' : P' → σ' → Prop}
    (hstep : ∀ p s, Inv p s → ∀ (u : U) (r : R),
      Inv' (step p (announce φ clear p s u) r) (next s u r)) :
    StageHVZK Inv (stage (publicCoin vcoins challenge) φ clear step next)
      ((simStage challenge step).law (prodLaw (uniform G) vcoins)) Inv' := by
  rw [simStage_law]
  exact stage_hvzk _ φ hφ clear step next fun p s hp u r _ => hstep p s hp u r

end StageSection

/-! ## Rounds with a linear claim update -/

section Linear

variable {K ι Pref : Type*} [CommRing K] [Fintype ι]

/-- A claim update that is linear in the old claim `C` and the sent coefficients `m`, with public
weights `α` and `β`. -/
def linUpdate (α : K) (β : ι → K) (C : K) (m : ι → K) : K :=
  α * C + ∑ k, β k * m k

end Linear

/-! ## The sumcheck round of degree `d` -/

section Gate

variable {K Pref : Type*} [CommRing K]

/-- The weight of sent coefficient `k` in the next claim, at the challenge `r`. Coefficient `0` is
the constant one, and coefficient `k ≥ 1` belongs to `X ^ (k + 1)`. The linear one is not sent. -/
def gateWeight (r : K) : ℕ → K
  | 0 => 1 - 2 * r
  | k + 1 => r ^ (k + 2) - r

/-- The next claim of a round of degree `d`, from the claim `c` and the `d` sent coefficients. -/
def gateUpdate {d : ℕ} (r c : K) (m : Fin d → K) : K :=
  linUpdate r (fun k : Fin d => gateWeight r k) c m

/-- The claim update as the Rust loop computes it: scale the claim by `r`, add the constant
coefficient with weight `1 - (r + r)`, then add the others with a running power of `r` that starts
at `r * r`. Mirrors `proof/reductions/pallas_gate_sumcheck/mod.rs`, `reduce_masked`. -/
def gateReplay (r c : K) : List K → K
  | [] => r * c
  | c₀ :: cs =>
    (cs.foldl (fun acc coefficient => (acc.1 + (acc.2 - r) * coefficient, acc.2 * r))
      (r * c + (1 - (r + r)) * c₀, r * r)).1

/-- The coefficients that a round of degree `d + 1` sends for the round polynomial `g`: the
constant one, then those of `X ^ 2` and above. -/
def sent (d : ℕ) (g : Polynomial K) : Fin (d + 1) → K :=
  Fin.cons (g.coeff 0) fun k => g.coeff (k + 2)

/-- **The update evaluates the round polynomial.** For a polynomial `g` of degree at most `d + 1`,
the update of the claim `g(0) + g(1)` by the sent coefficients of `g` is `g(r)`. -/
theorem gateUpdate_eq_eval {d : ℕ} (r : K) (g : Polynomial K) (hg : g.natDegree ≤ d + 1) :
    gateUpdate r (g.eval 0 + g.eval 1) (sent d g) = g.eval r := by
  have heval : ∀ x : K, g.eval x =
      g.coeff 0 + g.coeff 1 * x + ∑ k : Fin d, g.coeff (k + 2) * x ^ ((k : ℕ) + 2) := fun x => by
    rw [Polynomial.eval_eq_sum_range' (n := d + 2) (by omega), Finset.sum_range,
      Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp [add_assoc]
  have hsum : ∑ k : Fin d, (r ^ ((k : ℕ) + 2) - r) * g.coeff (k + 2) =
      (∑ k : Fin d, g.coeff (k + 2) * r ^ ((k : ℕ) + 2)) - r * ∑ k : Fin d, g.coeff (k + 2) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [gateUpdate, linUpdate, sent, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.val_zero, Fin.val_succ, gateWeight, hsum]
  rw [heval 0, heval 1, heval r]
  simp only [one_pow, mul_one, mul_zero, add_zero, ne_eq, Nat.add_eq_zero_iff,
    OfNat.ofNat_ne_zero, and_false, not_false_eq_true, zero_pow, Finset.sum_const_zero]
  ring

end Gate

/-! ## The binary field: characteristic two -/

section Binary

variable {K Pref : Type*}

/-- The claim update of the binary sumchecks, as `pcs/ring_switch/mod.rs`, `message_round`,
computes it. The masked gate sumcheck of `proof/reductions/binary_sumcheck.rs`, `masked_circuit`,
computes the same value (`binaryUpdate_eq`). -/
def binaryUpdate [CommRing K] (x c c₀ c₂ : K) : K :=
  c₀ + x * (c + (x + 1) * c₂)

/-- The update as a sum with the weights `x`, `1` and `x * (1 + x)`. -/
theorem binaryUpdate_eq [CommRing K] (x c c₀ c₂ : K) :
    binaryUpdate x c c₀ c₂ = x * c + c₀ + x * (1 + x) * c₂ := by
  simp only [binaryUpdate]
  ring

section CommRing

variable [CommRing K] [CharP K 2]

/-- The weights of the round pads in the final claim, as `pcs/ring_switch/mod.rs`,
`sumcheck_mask_weights`, computes them: from the last round to the first, with a running product of
challenges. The second part of the result is that product over all rounds. -/
def maskWeights : List K → List (K × K) × K
  | [] => ([], 1)
  | x :: xs =>
    let rest := maskWeights xs
    ((rest.2, rest.2 * (x * x + x)) :: rest.1, rest.2 * x)

end CommRing

/-! ### The GKR round -/

variable [Field K] [DecidableEq K]

/-- The weight of the old claim in a GKR round, at the address coordinate `y` and the challenge
`x`. -/
def gkrClaimWeight (y x : K) : K :=
  if y = 0 then 1 + x else x * y⁻¹

/-- The weights of the two sent coefficients in a GKR round: the endpoint, then the leading
coefficient. -/
def gkrWeight (y x : K) : Fin 2 → K :=
  ![if y = 0 then x else 1 + x + (1 + y) * (x * y⁻¹), x * (1 + x)]

/-- The next claim of a GKR round, as `pcs/gkr/mod.rs`, `reduce_round`, computes it. -/
def gkrUpdate (y x c : K) (m : Fin 2 → K) : K :=
  linUpdate (gkrClaimWeight y x) (gkrWeight y x) c m

/-- The coefficients that a GKR round sends for `q(X) = q₀ + q₁ X + q₂ X²`: the value `q(0)`, or
`q(1)` when `y = 0`, and then `q₂`. The choice depends on the public coordinate `y` only. -/
def gkrSent (y q₀ q₁ q₂ : K) : Fin 2 → K :=
  ![if y = 0 then q₀ + q₁ + q₂ else q₀, q₂]

/-- **The GKR update evaluates the round polynomial.** In characteristic two, for
`q(X) = q₀ + q₁ X + q₂ X²`, the update of the claim `(1 + y) q(0) + y q(1)` by the sent coefficients
is `q(x)`. -/
theorem gkrUpdate_eq_eval [CharP K 2] (y x q₀ q₁ q₂ : K) :
    gkrUpdate y x ((1 + y) * q₀ + y * (q₀ + q₁ + q₂)) (gkrSent y q₀ q₁ q₂) =
      q₀ + q₁ * x + q₂ * x ^ 2 := by
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  by_cases hy : y = 0
  · subst hy
    simp only [gkrUpdate, linUpdate, gkrClaimWeight, gkrWeight, gkrSent, ↓reduceIte,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (x * q₀ + x * q₂) * h2
  · simp only [gkrUpdate, linUpdate, gkrClaimWeight, gkrWeight, gkrSent, hy, ↓reduceIte,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    linear_combination (x * q₀ + 2 * x * y * q₀ + x * y * q₂) * h2

omit [DecidableEq K] in
/-- The sacrifice messages and checks of `pcs/gkr/transcript_masks.rs`, `product`, are written with
`+`. In characteristic two they are the differences and checks of `Triple.lean`. -/
theorem product_checks_charTwo [CharP K 2] (τ X Y d e a b c a' b' c' : K) :
    Triple.respond τ ((a, b), (a', b')) = (a + τ * a', b + b') ∧
      X * Y + Y * a + X * b + c = Triple.productClaim X Y a b c ∧
      d + a + τ * a' = Triple.dCheck τ d a a' ∧ e + b + b' = Triple.eCheck e b b' ∧
      d * e + c + τ * c' + τ * e * a' + d * b' = Triple.sacrificeCheck τ d e c a' b' c' := by
  simp only [Triple.respond, Triple.productClaim, Triple.dCheck, Triple.eCheck,
    Triple.sacrificeCheck, CharTwo.sub_eq_add, and_self]

end Binary

end PQZcash.Hinoki.ZK.Mask
