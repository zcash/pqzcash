module

public import PQZcash.Hinoki.ZK.PositionsLoop
public import PQZcash.Hinoki.ZK.SaltSeedOpen

@[expose] public section

/-!
# The real game reads a prover on reachable runs only

The hashed prover of `PositionsLoop.lean` and `RecoveryRomSqueeze.lean` has uniform shadow blocks in
its state, for what a round or a loop does not squeeze. On blocks that no run produces its messages
do read them: after a second stage whose blocks neither stop the loop nor fill the tape, the
messages of the third stage are computed from the shadow tape. So "the game does not read the
shadows" is not an equality of the fields of the prover, and it needs a statement about the runs
that the game reaches. This file has that statement for any prover with an early opening. It proves
the hypothesis `SameRuns` for no prover. For the prover of the Recovery proof with searches it is
proved in `ShadowFreeWork.lean` (`Recovery.workProver₃_sameRuns_rust`).

## Results

* `Post`, `Post.bind`, `bind_congr_of_post`: a postcondition of an oracle computation, for all
  answers of the oracles; two continuations that agree on the results of a computation give
  the same sequence.
* `fsRoundsHalt_post`, `fsRoundsHalt_congr`: a chain with a stop ends at its first stop or
  after all its rounds, and it reads its inputs and its stop rule before that only.
* `OpenRules.Reach₁`, `OpenRules.Reach₂`, `OpenRules.End₃`: the blocks with which an attempt
  reaches its second stage, its first opening, and the end of its third chain.
* `SameRuns`: two provers, each in one state, have the same fields on these blocks.
* `honestTry₃_congr`: then the honest attempts are the same oracle computation.
* `fsOpenSeededGame_congr`, `fsOpenSeededGame_shadow_free`: the same for the game with salts
  derived from a seed, which is the game of the assembled endpoint.

All are exact equalities. No hypothesis is about a law.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open scoped ENNReal

universe uι ud

/-! ## Postconditions of an oracle computation -/

section Post

variable {ι : Type uι} {spec : OracleSpec.{uι, ud, 0} ι} {α β : Type}

/-- Every result of the computation, for all answers of the oracles, satisfies `Q`. -/
def Post : MultiOracleComp spec α → (α → Prop) → Prop
  | .pure a, Q => Q a
  | .query _ _ k, Q => ∀ r, Post (k r) Q

/-- A postcondition can be weakened. -/
theorem Post.mono {A : MultiOracleComp spec α} {Q Q' : α → Prop} (h : Post A Q)
    (hQ : ∀ a, Q a → Q' a) : Post A Q' := by
  induction A with
  | pure a => exact hQ a h
  | query i t k ih => exact fun r => ih r (h r)

/-- A postcondition of a sequence, from one of its first part. -/
theorem Post.bind {A : MultiOracleComp spec α} {f : α → MultiOracleComp spec β}
    {Q : α → Prop} {Q' : β → Prop} (h : Post A Q) (hf : ∀ a, Q a → Post (f a) Q') :
    Post (A >>= f) Q' := by
  induction A with
  | pure a => exact hf a h
  | query i t k ih => exact fun r => ih r (h r)

/-- **Two continuations that agree on the results of a computation give the same sequence.** -/
theorem bind_congr_of_post {A : MultiOracleComp spec α} {f g : α → MultiOracleComp spec β}
    {Q : α → Prop} (h : Post A Q) (hfg : ∀ a, Q a → f a = g a) : A >>= f = A >>= g := by
  induction A with
  | pure a => exact hfg a h
  | query i t k ih =>
    change MultiOracleComp.query i t (fun r => k r >>= f) =
      MultiOracleComp.query i t fun r => k r >>= g
    exact congrArg _ (funext fun r => ih r (h r))

/-- Every computation has the trivial postcondition. -/
theorem post_true (A : MultiOracleComp spec α) : Post A fun _ => True := by
  induction A with
  | pure a => trivial
  | query i t k ih => exact fun r => ih r

variable {τ : ι}

/-- No proper prefix of the blocks `bs` is a stop of `halt`. The blocks of a chain that began
with none have this property as long as the chain runs. -/
def Unstopped {B : Type*} (halt : List B → Bool) (bs : List B) : Prop :=
  ∀ i < bs.length, halt (bs.take i) = false

/-- The empty list of blocks has no proper prefix, so it is `Unstopped` for every stop rule. Every
chain starts here: the rounds of each stage are run from `[]` (`fsRoundsHalt_post`,
`ShadowFreeWork.lean`). -/
theorem unstopped_nil {B : Type*} (halt : List B → Bool) : Unstopped halt [] :=
  fun _ hi => absurd hi (Nat.not_lt_zero _)

/-- Blocks that are not a stop stay without a stopped proper prefix after one more block. -/
theorem Unstopped.snoc {B : Type*} {halt : List B → Bool} {bs : List B}
    (h : Unstopped halt bs) (hs : halt bs = false) (b : B) : Unstopped halt (bs ++ [b]) := by
  intro i hi
  rw [List.length_append, List.length_singleton] at hi
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
  · rw [List.take_append_of_le_length hlt.le]
    exact h i hlt
  · rwa [List.take_left']

/-- **The blocks of a chain with a stop.** The chain returns blocks that end at a stop or
after all its rounds, and no proper prefix of them is a stop. -/
theorem fsRoundsHalt_post (next : List (spec.range τ) → spec.domain τ)
    (halt : List (spec.range τ) → Bool) (k : ℕ) (bs : List (spec.range τ))
    (hbs : Unstopped halt bs) :
    Post (fsRoundsHalt τ next halt k bs) fun out =>
      Unstopped halt out ∧ (halt out = true ∨ out.length = bs.length + k) := by
  induction k generalizing bs with
  | zero => exact ⟨hbs, Or.inr rfl⟩
  | succ k ih =>
    rw [fsRoundsHalt]
    split_ifs with hh
    · exact ⟨hbs, Or.inl hh⟩
    · intro b
      refine (ih (bs ++ [b]) (hbs.snoc (by simpa using hh) b)).mono fun out ho =>
        ⟨ho.1, ho.2.imp_right fun hl => ?_⟩
      rw [hl, List.length_append, List.length_singleton]
      omega

/-- **A chain with a stop reads its inputs and its stop rule where it runs.** Two chains are
the same computation if their stop rules agree on blocks with no stopped proper prefix, and
their inputs agree on such blocks that are not a stop. -/
theorem fsRoundsHalt_congr {next next' : List (spec.range τ) → spec.domain τ}
    {halt halt' : List (spec.range τ) → Bool}
    (hn : ∀ bs, Unstopped halt bs → halt bs = false → next bs = next' bs)
    (hh : ∀ bs, Unstopped halt bs → halt bs = halt' bs) (k : ℕ) (bs : List (spec.range τ))
    (hbs : Unstopped halt bs) :
    fsRoundsHalt τ next halt k bs = fsRoundsHalt τ next' halt' k bs := by
  induction k generalizing bs with
  | zero => rfl
  | succ k ih =>
    rw [fsRoundsHalt, fsRoundsHalt, ← hh bs hbs]
    split_ifs with hs
    · rfl
    · have hs' : halt bs = false := by simpa using hs
      rw [hn bs hbs hs']
      exact congrArg _ (funext fun b => ih _ (hbs.snoc hs' b))

end Post

/-! ## The runs that an attempt reaches -/

namespace OpenRules

variable {Ω B : Type} (S : OpenRules Ω B)

/-- The blocks `b₁` end the first chain: at its first stop, or after all its rounds with no
stop before. -/
def End₁ (ω : Ω) (b₁ : List B) : Prop :=
  Unstopped (S.stop₁ ω) b₁ ∧ (S.stop₁ ω b₁ = true ∨ b₁.length = S.N₁)

/-- The blocks `b₁` end the first chain and the attempt goes on. -/
def Reach₁ (ω : Ω) (b₁ : List B) : Prop := S.End₁ ω b₁ ∧ S.go₁ ω b₁ = true

/-- The blocks `b₂` end the second chain, after `b₁`. -/
def End₂ (ω : Ω) (b₁ b₂ : List B) : Prop :=
  Unstopped (S.stop₂ ω b₁) b₂ ∧ (S.stop₂ ω b₁ b₂ = true ∨ b₂.length = S.N₂)

/-- The attempt reaches the first opening with the blocks `b₁` and `b₂`. -/
def Reach₂ (ω : Ω) (b₁ b₂ : List B) : Prop :=
  S.Reach₁ ω b₁ ∧ S.End₂ ω b₁ b₂ ∧ S.go₂ ω b₁ b₂ = true

/-- The blocks `b₃` end the third chain, after `b₁` and `b₂`. -/
def End₃ (ω : Ω) (b₁ b₂ b₃ : List B) : Prop :=
  Unstopped (S.stop₃ ω b₁ b₂) b₃ ∧ (S.stop₃ ω b₁ b₂ b₃ = true ∨ b₃.length = S.N₃)

end OpenRules

section Game

variable {ι : Type uι} {spec : OracleSpec.{uι, ud, 0} ι} {τ ℓ : ι}
  {Salt Row V Tr₁ Tr₂ R₁ R₂ Out : Type} {m₁ m₂ : ℕ}
  {F : FSFormat₃ spec τ ℓ Salt Row V Tr₁ Tr₂ R₁ R₂ Out m₁ m₂} {Ω Ω' : Type}

/-- **Two provers with the same runs.** The prover `P` with the rules `S` in the state `ω` and
the prover `P'` with the rules `S'` in the state `ω'` have the same tape lengths and the same
columns of the first tree. They have the same inputs and stop rule of the first chain as long as it
runs, and the same columns of the second tree and decision to go on at its end. On a run that
reaches the second chain they have the same inputs and stop rule of that chain as long as it runs,
and the same decision at its end. On a run that reaches the first opening they have the same
positions of that opening, and the same inputs and stop rule of the third chain as long as it runs.
At the end of the third chain their views pass `good` together and are equal when they pass. Nothing
is asked of blocks that no run of the attempt produces. -/
structure SameRuns (P : FSProver₃ F Ω) (S : OpenRules Ω (spec.range τ)) (P' : FSProver₃ F Ω')
    (S' : OpenRules Ω' (spec.range τ)) (good : V → Bool) (ω : Ω) (ω' : Ω') : Prop where
  N₁ : S.N₁ = S'.N₁
  N₂ : S.N₂ = S'.N₂
  N₃ : S.N₃ = S'.N₃
  rows₁ : P.rows₁ ω = P'.rows₁ ω'
  next₁ : ∀ r₁ bs, Unstopped (S.stop₁ ω) bs → S.stop₁ ω bs = false →
    P.next₁ ω r₁ bs = P'.next₁ ω' r₁ bs
  stop₁ : ∀ bs, Unstopped (S.stop₁ ω) bs → S.stop₁ ω bs = S'.stop₁ ω' bs
  rows₂ : ∀ b₁, S.End₁ ω b₁ → P.rows₂ ω b₁ = P'.rows₂ ω' b₁
  go₁ : ∀ b₁, S.End₁ ω b₁ → S.go₁ ω b₁ = S'.go₁ ω' b₁
  next₂ : ∀ b₁, S.Reach₁ ω b₁ → ∀ r₁ r₂ bs, Unstopped (S.stop₂ ω b₁) bs →
    S.stop₂ ω b₁ bs = false → P.next₂ ω r₁ r₂ b₁ bs = P'.next₂ ω' r₁ r₂ b₁ bs
  stop₂ : ∀ b₁, S.Reach₁ ω b₁ → ∀ bs, Unstopped (S.stop₂ ω b₁) bs →
    S.stop₂ ω b₁ bs = S'.stop₂ ω' b₁ bs
  go₂ : ∀ b₁ b₂, S.Reach₁ ω b₁ → S.End₂ ω b₁ b₂ → S.go₂ ω b₁ b₂ = S'.go₂ ω' b₁ b₂
  opened₁ : ∀ b₁ b₂, S.Reach₂ ω b₁ b₂ →
    F.opened₁ (P.view ω b₁ b₂ []) = F.opened₁ (P'.view ω' b₁ b₂ [])
  next₃ : ∀ b₁ b₂, S.Reach₂ ω b₁ b₂ → ∀ t₁ t₂ σ bs, Unstopped (S.stop₃ ω b₁ b₂) bs →
    S.stop₃ ω b₁ b₂ bs = false → P.next₃ ω t₁ t₂ σ b₁ b₂ bs = P'.next₃ ω' t₁ t₂ σ b₁ b₂ bs
  stop₃ : ∀ b₁ b₂, S.Reach₂ ω b₁ b₂ → ∀ bs, Unstopped (S.stop₃ ω b₁ b₂) bs →
    S.stop₃ ω b₁ b₂ bs = S'.stop₃ ω' b₁ b₂ bs
  view : ∀ b₁ b₂ b₃, S.Reach₂ ω b₁ b₂ → S.End₃ ω b₁ b₂ b₃ →
    good (P.view ω b₁ b₂ b₃) = good (P'.view ω' b₁ b₂ b₃) ∧
      (good (P.view ω b₁ b₂ b₃) = true → P.view ω b₁ b₂ b₃ = P'.view ω' b₁ b₂ b₃)

variable {P : FSProver₃ F Ω} {S : OpenRules Ω (spec.range τ)} {P' : FSProver₃ F Ω'}
  {S' : OpenRules Ω' (spec.range τ)} {good : V → Bool} {ω : Ω} {ω' : Ω'}

/-- The first stage of an attempt is the same for two provers with the same runs. -/
theorem fsOpenChoose₁_congr (h : SameRuns P S P' S' good ω ω') :
    fsOpenChoose₁ P S ω = fsOpenChoose₁ P' S' ω' := by
  funext d₁
  unfold fsOpenChoose₁
  refine congrArg (F.tree₁ d₁ >>= ·) (funext fun t₁ => ?_)
  rw [← h.N₁, ← fsRoundsHalt_congr (h.next₁ (F.root₁ t₁)) h.stop₁ _ _ (unstopped_nil _)]
  refine bind_congr_of_post (fsRoundsHalt_post _ _ _ _ (unstopped_nil _)) fun b₁ hb => ?_
  have he : S.End₁ ω b₁ := ⟨hb.1, hb.2.imp_right fun hl => by simpa using hl⟩
  rw [h.rows₂ b₁ he, h.go₁ b₁ he]

/-- A result of the first stage that goes on holds blocks that end the first chain. -/
theorem fsOpenChoose₁_post (P : FSProver₃ F Ω) (S : OpenRules Ω (spec.range τ)) (ω : Ω)
    (d₁ : Fin m₁ → spec.range ℓ) :
    Post (fsOpenChoose₁ P S ω d₁) fun y => ∀ a, y.2 = some a → S.Reach₁ ω a.2 := by
  unfold fsOpenChoose₁
  refine Post.bind (Q := fun _ => True) ?_ fun t₁ _ => ?_
  · exact post_true _
  · refine Post.bind (fsRoundsHalt_post _ _ _ _ (unstopped_nil _)) fun b₁ hb => ?_
    intro a ha
    have he : S.End₁ ω b₁ := ⟨hb.1, hb.2.imp_right fun hl => by simpa using hl⟩
    by_cases hg : S.go₁ ω b₁ = true
    · rw [show (P.rows₂ ω b₁, if S.go₁ ω b₁ = true then some (t₁, b₁) else none).2 =
        some (t₁, b₁) from ite_eq_left hg] at ha
      obtain rfl := Option.some.inj ha
      exact ⟨he, hg⟩
    · rw [show (P.rows₂ ω b₁, if S.go₁ ω b₁ = true then some (t₁, b₁) else none).2 =
        none from ite_eq_right hg] at ha
      cases ha

/-- The second stage of an attempt is the same for two provers with the same runs, on a run
that reaches it. -/
theorem fsOpenChoose₂_congr (h : SameRuns P S P' S' good ω ω') (d₂ : Fin m₂ → spec.range ℓ)
    (a : Tr₁ × List (spec.range τ)) (ha : S.Reach₁ ω a.2) :
    fsOpenChoose₂ P S ω d₂ a = fsOpenChoose₂ P' S' ω' d₂ a := by
  unfold fsOpenChoose₂
  refine congrArg (F.tree₂ d₂ >>= ·) (funext fun t₂ => ?_)
  rw [← h.N₂, ← fsRoundsHalt_congr (h.next₂ a.2 ha (F.root₁ a.1) (F.root₂ t₂)) (h.stop₂ a.2 ha)
    _ _ (unstopped_nil _)]
  refine bind_congr_of_post (fsRoundsHalt_post _ _ _ _ (unstopped_nil _)) fun b₂ hb => ?_
  have he : S.End₂ ω a.2 b₂ := ⟨hb.1, hb.2.imp_right fun hl => by simpa using hl⟩
  rw [← h.go₂ a.2 b₂ ha he]
  by_cases hg : S.go₂ ω a.2 b₂ = true
  · rw [ite_eq_left hg, ite_eq_left hg, h.opened₁ a.2 b₂ ⟨ha, he, hg⟩]
  · rw [ite_eq_right hg, ite_eq_right hg]

/-- A result of the second stage that goes on holds blocks with which the attempt reaches the
first opening. -/
theorem fsOpenChoose₂_post (P : FSProver₃ F Ω) (S : OpenRules Ω (spec.range τ)) (ω : Ω)
    (d₂ : Fin m₂ → spec.range ℓ) (a : Tr₁ × List (spec.range τ)) (ha : S.Reach₁ ω a.2) :
    Post (fsOpenChoose₂ P S ω d₂ a) fun r =>
      ∀ Ia, r = some Ia → S.Reach₂ ω Ia.2.2.1 Ia.2.2.2 := by
  unfold fsOpenChoose₂
  refine Post.bind (post_true _) fun t₂ _ => ?_
  refine Post.bind (fsRoundsHalt_post _ _ _ _ (unstopped_nil _)) fun b₂ hb => ?_
  intro Ia hIa
  have he : S.End₂ ω a.2 b₂ := ⟨hb.1, hb.2.imp_right fun hl => by simpa using hl⟩
  by_cases hg : S.go₂ ω a.2 b₂ = true
  · rw [ite_eq_left hg] at hIa
    obtain rfl := Option.some.inj hIa
    exact ⟨ha, he, hg⟩
  · rw [ite_eq_right hg] at hIa
    cases hIa

/-- The third stage of an attempt is the same for two provers with the same runs, on a run
that reaches the first opening. -/
theorem fsOpenChoose₃_congr (h : SameRuns P S P' S' good ω ω')
    (σ : Fin (m₁ + m₂) → Option Salt)
    (a : (Tr₁ × Tr₂) × List (spec.range τ) × List (spec.range τ))
    (ha : S.Reach₂ ω a.2.1 a.2.2) :
    fsOpenChoose₃ P S good ω σ a = fsOpenChoose₃ P' S' good ω' σ a := by
  unfold fsOpenChoose₃
  rw [← h.N₃, ← fsRoundsHalt_congr (h.next₃ a.2.1 a.2.2 ha a.1.1 a.1.2 σ)
    (h.stop₃ a.2.1 a.2.2 ha) _ _ (unstopped_nil _)]
  refine bind_congr_of_post (fsRoundsHalt_post _ _ _ _ (unstopped_nil _)) fun b₃ hb => ?_
  have he : S.End₃ ω a.2.1 a.2.2 b₃ := ⟨hb.1, hb.2.imp_right fun hl => by simpa using hl⟩
  obtain ⟨hgd, hv⟩ := h.view a.2.1 a.2.2 b₃ ha he
  rw [← hgd]
  by_cases hg : good (P.view ω a.2.1 a.2.2 b₃) = true
  · rw [ite_eq_left hg, ite_eq_left hg, hv hg]
  · rw [ite_eq_right hg, ite_eq_right hg]

/-- **One honest attempt is the same computation for two provers with the same runs.** -/
theorem honestTry₃_congr (h : SameRuns P S P' S' good ω ω') (s : Fin (m₁ + m₂) → Salt) :
    honestTry₃ F.enc (P.rows₁ ω) (fsOpenChoose₁ P S ω) (fsOpenChoose₂ P S ω)
        (fsOpenChoose₃ P S good ω) s =
      honestTry₃ F.enc (P'.rows₁ ω') (fsOpenChoose₁ P' S' ω') (fsOpenChoose₂ P' S' ω')
        (fsOpenChoose₃ P' S' good ω') s := by
  unfold honestTry₃
  rw [← h.rows₁, ← fsOpenChoose₁_congr h]
  refine congrArg (askAll ℓ m₁ _ >>= ·) (funext fun d₁ => ?_)
  refine bind_congr_of_post (fsOpenChoose₁_post P S ω d₁) fun y hy => ?_
  rcases y with ⟨rows, _ | a⟩
  · rfl
  · have ha : S.Reach₁ ω a.2 := hy a rfl
    change (askAll ℓ m₂ _ >>= fun d₂ => fsOpenChoose₂ P S ω d₂ a >>= _) =
      (askAll ℓ m₂ _ >>= fun d₂ => fsOpenChoose₂ P' S' ω' d₂ a >>= _)
    refine congrArg (askAll ℓ m₂ _ >>= ·) (funext fun d₂ => ?_)
    rw [← fsOpenChoose₂_congr h d₂ a ha]
    refine bind_congr_of_post (fsOpenChoose₂_post P S ω d₂ a ha) fun r hr => ?_
    rcases r with _ | Ia
    · rfl
    · change (fsOpenChoose₃ P S good ω (reveal Ia.1 s) Ia.2 >>= _) =
        (fsOpenChoose₃ P' S' good ω' (reveal Ia.1 s) Ia.2 >>= _)
      rw [fsOpenChoose₃_congr h _ Ia.2 (hr Ia rfl)]

variable [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] [Fintype Salt] [Nonempty Salt]
  [∀ i, Fintype (spec.range i)] [∀ i, Nonempty (spec.range i)] {Aux β : Type}

/-- A state drawn from `loopState` with a second uniform part, with its three shadows replaced
by constants, is the first part with the constants. -/
theorem loopState_map_const {Ω₀ A Ω' : Type} [Fintype A] [Nonempty A] {n₂ n₃ : ℕ}
    (μ : PMF Ω₀) (f : Ω₀ → Ω') :
    (loopState (prodLaw μ (uniform A)) n₂ n₃).map (fun ω => f ω.1.1) = μ.map f := by
  unfold loopState prodLaw
  simp only [PMF.map_bind, PMF.map_comp, PMF.bind_bind, PMF.bind_map, Function.comp_def,
    PMF.bind_const]
  refine (congrArg μ.bind (funext fun ω => ?_)).trans (PMF.bind_pure_comp f μ)
  exact PMF.map_const _ _

variable {κ : ι} {Sd : Type} [Fintype Sd] [Nonempty Sd]

omit [Fintype Salt] [Nonempty Salt] in
/-- **The real game with derived salts reads a prover on the runs that it reaches only.** Each
attempt derives its salts from a seed. The equality is exact. -/
theorem fsOpenSeededGame_congr (kin : Sd → ℕ → spec.domain κ) (nb : ℕ)
    (expand : List (spec.range κ) → Fin (m₁ + m₂) → Salt) (π : Ω → Ω')
    (h : ∀ ω, SameRuns P S P' S' good ω (π ω)) (c : ℕ) (μ : PMF Ω)
    (pre : MultiOracleComp spec Aux) (post : Option Out → Aux → MultiOracleComp spec β) :
    fsOpenSeededGame kin nb expand P S c μ good pre post =
      fsOpenSeededGame kin nb expand P' S' c (μ.map π) good pre post := by
  unfold fsOpenSeededGame seededGame
  rw [← Retry.piLaw_const_map π c μ, PMF.bind_map]
  refine congrArg _ (funext fun ωs => ?_)
  have hA (k : Fin c) : (fun s => honestTry₃ F.enc (P.rows₁ (ωs k)) (fsOpenChoose₁ P S (ωs k))
      (fsOpenChoose₂ P S (ωs k)) (fsOpenChoose₃ P S good (ωs k)) s) =
      fun s => honestTry₃ F.enc (P'.rows₁ (π (ωs k))) (fsOpenChoose₁ P' S' (π (ωs k)))
        (fsOpenChoose₂ P' S' (π (ωs k))) (fsOpenChoose₃ P' S' good (π (ωs k))) s :=
    funext fun s => honestTry₃_congr (h (ωs k)) s
  simp only [Function.comp_def, hA]

omit [Fintype Salt] [Nonempty Salt] in
/-- **The real game with derived salts does not read shadow blocks that no reachable run reads.** -/
theorem fsOpenSeededGame_shadow_free {Ω₀ A : Type} [Fintype A] [Nonempty A] {n₂ n₃ : ℕ}
    {P : FSProver₃ F ((Ω₀ × A) × (Fin n₂ → Block) × (Fin n₃ → Block))}
    {S : OpenRules ((Ω₀ × A) × (Fin n₂ → Block) × (Fin n₃ → Block)) (spec.range τ)}
    (kin : Sd → ℕ → spec.domain κ) (nb : ℕ)
    (expand : List (spec.range κ) → Fin (m₁ + m₂) → Salt)
    (a₀ : A) (s₂ : Fin n₂ → Block) (s₃ : Fin n₃ → Block)
    (h : ∀ ω a t₂ t₃, SameRuns P S P S good ((ω, a), t₂, t₃) ((ω, a₀), s₂, s₃)) (c : ℕ)
    (μ : PMF Ω₀) (pre : MultiOracleComp spec Aux)
    (post : Option Out → Aux → MultiOracleComp spec β) :
    fsOpenSeededGame kin nb expand P S c (loopState (prodLaw μ (uniform A)) n₂ n₃) good pre
        post =
      fsOpenSeededGame kin nb expand P S c (μ.map fun ω => ((ω, a₀), s₂, s₃)) good pre post := by
  rw [fsOpenSeededGame_congr kin nb expand (fun ω => ((ω.1.1, a₀), s₂, s₃))
    (fun ω => h ω.1.1 ω.1.2 ω.2.1 ω.2.2), loopState_map_const μ fun ω => ((ω, a₀), s₂, s₃)]

end Game

end PQZcash.Hinoki.ZK
