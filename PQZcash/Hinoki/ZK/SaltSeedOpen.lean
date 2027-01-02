module

public import PQZcash.Hinoki.ZK.SaltSeed
public import PQZcash.Hinoki.ZK.FiatShamirOpen

@[expose] public section

/-!
# Derived salts in the game with an early opening

`SaltSeed.lean` shows that an attempt may derive its salts from a fresh secret seed through a
stream oracle, for any attempt that takes its salts as an argument and does not ask the stream
oracle (`seed_salts_error_bound`), and applies it to the game with two trees. This file applies
it to the game with an early opening of `FiatShamirOpen.lean`.

* `lift_honestLoop₃_eq_retryLoop`: the honest loop with an early opening is `retryLoop` over
  `honestTry₃`.
* `fsOpenSeededGame_error_bound`: the game with derived salts and `fsOpenRealGame` are within
  the bound of `seed_salts_error_bound`.

The seed is not published, the simulator draws no seed, and the first opening reveals salts
and not the seed, as in the Rust (`pcs/commitment.rs:538-552`, `pcs/beep/mod.rs:953`).
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open MeasureTheory
open scoped ENNReal

universe uι ud

section Trees

variable {ι : Type uι} {spec : OracleSpec.{uι, ud, 0} ι} {ℓ : ι} {Salt Row Mid Mid₂ Msg : Type}
  {m₁ m₂ : ℕ} (enc : Salt → Row → spec.domain ℓ)

/-- The honest loop with an early opening is `retryLoop` over `honestTry₃`, which stops at the
first attempt that returns a proof. -/
theorem lift_honestLoop₃_eq_retryLoop :
    ∀ (c : ℕ) (rows : Fin c → Fin m₁ → Row) (ch₁ : Fin c → Choose₁ spec ℓ Row Mid m₁ m₂)
      (ch₂ : Fin c → Choose₂ spec ℓ Mid Mid₂ m₁ m₂)
      (ch₃ : Fin c → Choose₃ spec Salt Mid₂ Msg (m₁ + m₂)) (S : Fin c → Fin (m₁ + m₂) → Salt),
      ProgComp.lift (honestLoop₃ enc c rows ch₁ ch₂ ch₃ S) =
        retryLoop Option.isSome c (fun k =>
          ProgComp.lift (honestTry₃ enc (rows k) (ch₁ k) (ch₂ k) (ch₃ k) (S k))) >>=
            fun r => ProgComp.pure r.join
  | 0, _, _, _, _, _ => rfl
  | c + 1, rows, ch₁, ch₂, ch₃, S => by
    have ih := lift_honestLoop₃_eq_retryLoop c (fun k => rows k.succ) (fun k => ch₁ k.succ)
      (fun k => ch₂ k.succ) (fun k => ch₃ k.succ) fun k => S k.succ
    rw [honestLoop₃, retryLoop_succ_bind, ProgComp.lift_bind]
    refine congrArg _ (funext fun o => ?_)
    cases o with
    | none => exact ih
    | some out => rfl

variable [Fintype Salt] [Nonempty Salt] [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)]
  [∀ i, Fintype (spec.range i)] [∀ i, Nonempty (spec.range i)] {Ω Aux β : Type}

/-- **The honest loop with an early opening is a game with uniform salts.** The two-phase
experiment of `honestLoop₃` on uniform salts, drawn before the loop, is `uniformSaltGame` of the
attempts `honestTry₃`. So `seed_salts_error_bound` applies to it. -/
theorem honestLoop₃_twoPhase_eq_uniformSaltGame (c : ℕ) (μ : PMF Ω) (rows : Ω → Fin m₁ → Row)
    (ch₁ : Ω → Choose₁ spec ℓ Row Mid m₁ m₂) (ch₂ : Ω → Choose₂ spec ℓ Mid Mid₂ m₁ m₂)
    (ch₃ : Ω → Choose₃ spec Salt Mid₂ Msg (m₁ + m₂)) (pre : MultiOracleComp spec Aux)
    (post : Option (LeafOut spec ℓ Salt Msg (m₁ + m₂)) → Aux → MultiOracleComp spec β) :
    ((piLaw c fun _ => μ).bind fun ωs =>
      (uniform (Fin c → Fin (m₁ + m₂) → Salt)).bind fun S =>
        twoPhase pre (ProgComp.lift (honestLoop₃ enc c (fun k => rows (ωs k))
          (fun k => ch₁ (ωs k)) (fun k => ch₂ (ωs k)) (fun k => ch₃ (ωs k)) S)) post) =
      uniformSaltGame (fun ω => honestTry₃ enc (rows ω) (ch₁ ω) (ch₂ ω) (ch₃ ω)) Option.isSome c
        μ pre fun o aux => post o.join aux := by
  rw [uniformSaltGame_eq]
  refine congrArg _ (funext fun ωs => congrArg _ (funext fun S => ?_))
  rw [lift_honestLoop₃_eq_retryLoop, twoPhase_map]

end Trees

/-! ## Derived salts in the game with an early opening -/

section Open

variable {ι : Type uι} {spec : OracleSpec.{uι, ud, 0} ι} {τ ℓ κ : ι}
  {Salt Row V Tr₁ Tr₂ R₁ R₂ Out : Type} {m₁ m₂ : ℕ}
  {F : FSFormat₃ spec τ ℓ Salt Row V Tr₁ Tr₂ R₁ R₂ Out m₁ m₂} {Ω Sd Aux β : Type}
  [Fintype Salt] [Nonempty Salt] [Fintype Sd] [Nonempty Sd] [DecidableEq ι]
  [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)]

/-- The real game of `FiatShamirOpen.lean` with derived salts. Each attempt draws a seed, asks
the stream oracle `κ` for `nb` blocks, and runs the honest attempt with the salts `expand` of
the blocks. The seed is not published. -/
noncomputable def fsOpenSeededGame (kin : Sd → ℕ → spec.domain κ) (nb : ℕ)
    (expand : List (spec.range κ) → Fin (m₁ + m₂) → Salt) (P : FSProver₃ F Ω)
    (S : OpenRules Ω (spec.range τ)) (c : ℕ) (μ : PMF Ω) (good : V → Bool)
    (pre : MultiOracleComp spec Aux) (post : Option Out → Aux → MultiOracleComp spec β) :
    PMF (Option β) :=
  seededGame kin nb expand
    (fun ω => honestTry₃ F.enc (P.rows₁ ω) (fsOpenChoose₁ P S ω) (fsOpenChoose₂ P S ω)
      (fsOpenChoose₃ P S good ω))
    Option.isSome c μ pre fun o aux => post (o.join.map F.output) aux

variable {kin : Sd → ℕ → spec.domain κ} {nb : ℕ}
  {expand : List (spec.range κ) → Fin (m₁ + m₂) → Salt} {δ δ₂ : ℝ≥0∞}

/-- **Derived salts in the real game with an early opening.** The game with derived salts and
the real game `fsOpenRealGame` with uniform salts are within the bound of
`seed_salts_error_bound`. The stream oracle `κ` is neither the transcript oracle nor the leaf
oracle, and the trees do not ask it. -/
theorem fsOpenSeededGame_error_bound (P : FSProver₃ F Ω) (S : OpenRules Ω (spec.range τ))
    (c : ℕ) (μ : PMF Ω) (good : V → Bool)
    (hinj : (uniform Sd).toOuterMeasure {s | ¬ Function.Injective (kin s)} ≤ δ₂)
    (hδ : ∀ t, (uniform Sd).toOuterMeasure {s | ∃ i, kin s i = t} ≤ δ)
    (hexp : (uniform (Fin nb → spec.range κ)).map (fun t => expand (List.ofFn t)) =
      uniform (Fin (m₁ + m₂) → Salt))
    (hκτ : κ ≠ τ) (hκℓ : κ ≠ ℓ) {qT₁ qT₂ : ι → ℕ}
    (hT₁ : ∀ d, (F.tree₁ d).QueryBound qT₁) (hTκ₁ : qT₁ κ = 0)
    (hT₂ : ∀ d, (F.tree₂ d).QueryBound qT₂) (hTκ₂ : qT₂ κ = 0) {q₁ q₃ : ι → ℕ}
    {pre : MultiOracleComp spec Aux} {post : Option Out → Aux → MultiOracleComp spec β}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃) :
    EventClose (fsOpenSeededGame kin nb expand P S c μ good pre post)
      (fsOpenRealGame P S c μ good pre post)
      (c * (((q₁ κ + (c - 1) * nb : ℕ) : ℝ≥0∞) * δ + δ₂) +
        (c * (((q₁ κ + (c - 1) * nb : ℕ) : ℝ≥0∞) * δ + δ₂) + 0 +
          c * (((q₁ κ + q₃ κ : ℕ) : ℝ≥0∞) * δ))) := by
  have hreal : fsOpenRealGame P S c μ good pre post =
      uniformSaltGame (fun ω => honestTry₃ F.enc (P.rows₁ ω) (fsOpenChoose₁ P S ω)
        (fsOpenChoose₂ P S ω) (fsOpenChoose₃ P S good ω)) Option.isSome c μ pre
        fun o aux => post (o.join.map F.output) aux :=
    honestLoop₃_twoPhase_eq_uniformSaltGame F.enc c μ _ _ _ _ pre
      fun o aux => post (o.map F.output) aux
  rw [hreal]
  exact seed_salts_error_bound hinj hδ hexp
    (fun ω Sl => honestTry₃_queryBound F.enc
      (fun d => fsOpenChoose₁_queryBound P S ω hT₁ d)
      (fun d a => fsOpenChoose₂_queryBound P S ω hT₂ d a)
      (fun σ a => fsOpenChoose₃_queryBound P S good ω σ a) (P.rows₁ ω) Sl)
    (by simp [Function.update_of_ne hκℓ, Function.update_of_ne hκτ, hTκ₁, hTκ₂])
    hpre fun o aux => hpost _ aux

end Open

end PQZcash.Hinoki.ZK
