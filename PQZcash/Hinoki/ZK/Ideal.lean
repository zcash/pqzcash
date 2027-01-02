module

public import PQZcash.Hinoki.ZK.JointView
public import PQZcash.Hinoki.ZK.Stage

@[expose] public section

/-!
# Prefix games: stages on tapes before an ideal opening

The masked reductions end in one linear claim about committed data. In the ideal-opening game the
commitment is an opaque handle, the two early evaluations (the *pins*) are uniform and independent
of everything, and an ideal service checks the final claim on the real data. This file states the
part of that game before the opening, for an arbitrary schedule of stages, and what a simulator of
it has to satisfy.

## The game

* The public header is `header x hc`, computed from the statement and public coins. It holds the
  handle and the policy. The witness is not among its arguments. The pins `h` are uniform.
* The stages run from the public state `start x hd h` and the private state `init x w`. An abort of
  a stage ends the run, with the abort data as the view.
* The final public state `pub` fixes a query `query pub`, a linear functional on the data, and a
  target `target pub`. The claim is `query pub D = target pub` for the real data `D`. The query and
  the target are functions of the final public state.

## Stages on tapes

A real prover commits to every mask before the pins exist. `PrefixGame` is the form for that: the
real prefix is a function of the prover's tape and the verifier's coins, and the data are a function
of the witness and the tape. `PrefixGame.Simulated` is what `Interactive.lean` needs from it.
`PrefixGame.Simulated.pinsPrefixLaw_eq` is the prefix hypothesis of the opening layer.

## Which stage reads which tape

`PrefixGame.ofStage` is the game of one stage that is composed of the stages of a schedule, each
with its own region of the prover's tape and of the verifier's coins. `CoinStage.law_compTapes`
shows for two stages, whose state types may differ, that on tapes drawn first the composed stage has
the law of the two in sequence. A later stage may use an old mask as a value that the private state
holds and the invariant describes. It may not read it as fresh coins, and no stage reads the region
of another.

The pins are not a tape region. The stages read them as public data, and in this game they are
independent of the tape. The opening layer has to earn that independence.

## What is not here

No commitment, no row access, and no stage of Hinoki. A stage has to be supplied with its
`StageHVZK` proof, and the public state has to record every message and every coin that the
verifier sees.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle

/-! ## Laws of independent tapes -/

section Laws

variable {α β γ δ : Type*}

/-- A pair is possible for two independent draws exactly when each part is possible. -/
theorem mem_support_prodLaw {p : PMF α} {q : PMF β} {a : α} {b : β} :
    (a, b) ∈ (prodLaw p q).support ↔ a ∈ p.support ∧ b ∈ q.support := by
  rw [PMF.mem_support_iff, prodLaw_apply, PMF.mem_support_iff, PMF.mem_support_iff,
    mul_ne_zero_iff]

/-- Four independent draws may be paired either way: as `((a, b), (c, d))` or, after exchanging
the two middle draws, as `((a, c), (b, d))`. -/
theorem prodLaw_interchange (a : PMF α) (b : PMF β) (c : PMF γ) (d : PMF δ) :
    (prodLaw (prodLaw a b) (prodLaw c d)).map (fun x => ((x.1.1, x.2.1), (x.1.2, x.2.2))) =
      prodLaw (prodLaw a c) (prodLaw b d) := by
  have hR : prodLaw (prodLaw a c) (prodLaw b d) =
      a.bind fun x => c.bind fun z => b.bind fun y => d.map fun w => ((x, z), (y, w)) := by
    rw [prodLaw, prodLaw_bind]
    simp only [prodLaw_map]
  rw [hR, prodLaw_map, prodLaw_bind]
  simp only [prodLaw_map]
  exact congrArg _ (funext fun x => PMF.bind_comm b c _)

end Laws

/-! ## Real stages on two tapes

A real stage reads a region of the prover's tape and a region of the verifier's coins. The prover
draws its whole tape before the first stage. The lemmas here say that a schedule on tapes drawn
first has the law of the schedule in which each stage draws its own coins, so `StageHVZK` can be
proved stage by stage with fresh coins. -/

section TwoTapes

variable {P P' P'' S S' S'' E C C₁ C₂ D₁ D₂ K K₁ K₂ : Type*}

/-- Two real stages in sequence on two pairs of tapes. The first stage reads the first part of
each pair, the second stage the second part. The state types of the two stages may differ. -/
def CoinStage.compTapes (f₁ : CoinStage P S (C₁ × D₁) E P' S')
    (f₂ : CoinStage P' S' (C₂ × D₂) E P'' S'') :
    CoinStage P S ((C₁ × C₂) × (D₁ × D₂)) E P'' S'' :=
  fun p s c => (f₁ p s (c.1.1, c.2.1)).bind fun y => f₂ y.1 y.2 (c.1.2, c.2.2)

/-- On tapes drawn first, `compTapes` has the law of the two stages in sequence, each drawing its
own pair of tapes. -/
theorem CoinStage.law_compTapes (f₁ : CoinStage P S (C₁ × D₁) E P' S')
    (f₂ : CoinStage P' S' (C₂ × D₂) E P'' S'') (μ₁ : PMF C₁) (μ₂ : PMF C₂) (ν₁ : PMF D₁)
    (ν₂ : PMF D₂) :
    (f₁.compTapes f₂).law (prodLaw (prodLaw μ₁ μ₂) (prodLaw ν₁ ν₂)) =
      (f₁.law (prodLaw μ₁ ν₁)).comp (f₂.law (prodLaw μ₂ ν₂)) := by
  funext p s
  have h := congrFun (SimStage.law_comp (fun x : P × S => f₁ x.1 x.2)
    (fun x : P' × S' => f₂ x.1 x.2) (prodLaw μ₁ ν₁) (prodLaw μ₂ ν₂)) (p, s)
  rw [SimStage.law, ← prodLaw_interchange, PMF.map_comp] at h
  exact h

/-- Two simulated stages on tapes compose. Their state types may differ. -/
theorem StageHVZK.compTapes {Inv : P → S → Prop} {Inv' : P' → S' → Prop}
    {Inv'' : P'' → S'' → Prop} {f₁ : CoinStage P S (C₁ × D₁) E P' S'}
    {f₂ : CoinStage P' S' (C₂ × D₂) E P'' S''} {sim₁ : SimStage P K₁ E P'}
    {sim₂ : SimStage P' K₂ E P''} {μ₁ : PMF C₁} {μ₂ : PMF C₂} {ν₁ : PMF D₁} {ν₂ : PMF D₂}
    {κ₁ : PMF K₁} {κ₂ : PMF K₂}
    (h₁ : StageHVZK Inv (f₁.law (prodLaw μ₁ ν₁)) (sim₁.law κ₁) Inv')
    (h₂ : StageHVZK Inv' (f₂.law (prodLaw μ₂ ν₂)) (sim₂.law κ₂) Inv'') :
    StageHVZK Inv ((f₁.compTapes f₂).law (prodLaw (prodLaw μ₁ μ₂) (prodLaw ν₁ ν₂)))
      ((sim₁.comp sim₂).law (prodLaw κ₁ κ₂)) Inv'' := by
  rw [CoinStage.law_compTapes]
  exact stage_comp_hvzk_capstone h₁ h₂

end TwoTapes

section Ideal

variable {B Stmt Wit HC Hd Pins TP TV CS Ab Pub₀ Priv₀ Pub Priv Data : Type*}

variable [CommRing B] [AddCommGroup Data] [Module B Data]

/-! ## Stages on tapes: the prefix game -/

/-- A prefix game. Everything before the opening, with the real prover on explicit tapes.

The real prover draws its whole tape `s : TP` before the header and the pins exist. The committed
data `data x w s` are a function of the witness and that tape. The real prefix reads the header and
the pins as public data, the tape, and the verifier's coins `v : TV`. It returns the final public
state or a public abort. The simulated prefix reads public data and its own coins. The final public
state gives the query and the target of the claim. -/
structure PrefixGame (B Stmt Wit HC Hd Pins TP TV CS Ab Pub Data : Type*) [CommRing B]
    [AddCommGroup Data] [Module B Data] where
  /-- The public header, from the statement and public coins. -/
  header : Stmt → HC → Hd
  /-- The real prefix: statement, witness, header, pins, prover's tape, verifier's coins. -/
  real : Stmt → Wit → Hd → Pins → TP → TV → Result Ab Pub
  /-- The simulated prefix: statement, header, pins, simulator's coins. -/
  sim : Stmt → Hd → Pins → CS → Result Ab Pub
  /-- The committed data: witness words, masks, and words derived from them. -/
  data : Stmt → Wit → TP → Data
  /-- The query of the final claim, by public replay. -/
  query : Pub → Data →ₗ[B] B
  /-- The target of the final claim, by public replay. -/
  target : Pub → B

/-- The laws of the coins of a prefix game: header coins, the prover's tape, the verifier's coins
and the simulator's coins. They are independent and do not depend on the statement. -/
structure Tapes (HC TP TV CS : Type*) where
  /-- The law of the header coins. Both worlds share it. -/
  header : PMF HC
  /-- The law of the prover's tape. -/
  prover : PMF TP
  /-- The law of the verifier's coins in the real prefix. -/
  verifier : PMF TV
  /-- The law of the simulator's coins in the simulated prefix. -/
  sim : PMF CS

namespace PrefixGame

variable (G : PrefixGame B Stmt Wit HC Hd Pins TP TV CS Ab Pub Data) (τ : Tapes HC TP TV CS)

/-- The prefix is simulated. Two facts about a prefix game, for every satisfying witness, every
header and all pins:

* `prefix_eq`: averaged over the prover's tape and the verifier's coins, the real prefix has the
  law of the simulated prefix;
* `claim`: on every completed real prefix, the committed data satisfy the public claim.

The first cannot hold for each tape: a real message is a function of the masks. -/
structure Simulated (Satisfies : Stmt → Wit → Prop) : Prop where
  /-- The real prefix, averaged over tape and coins, has the simulated law. -/
  prefix_eq : ∀ x w, Satisfies x w → ∀ hd h,
    (τ.prover.bind fun s => τ.verifier.map (G.real x w hd h s)) = τ.sim.map (G.sim x hd h)
  /-- On a completed real prefix the committed data satisfy the claim. -/
  claim : ∀ x w, Satisfies x w → ∀ hd h, ∀ s ∈ τ.prover.support, ∀ v ∈ τ.verifier.support,
    ∀ pub, G.real x w hd h s v = .done pub → G.query pub (G.data x w s) = G.target pub

/-- A completed real prefix that can occur: a possible header, a possible tape `s`, and possible
coins of the verifier that lead from the pins `h` to the public state `pub`. -/
def RealReachable (x : Stmt) (w : Wit) (hd : Hd) (h : Pins) (s : TP) (pub : Pub) : Prop :=
  (∃ hc ∈ τ.header.support, G.header x hc = hd) ∧ s ∈ τ.prover.support ∧
    ∃ v ∈ τ.verifier.support, G.real x w hd h s v = .done pub

/-- A completed simulated prefix that can occur: a possible header and possible coins of the
simulator that lead from the pins `h` to the public state `pub`. No witness is involved. -/
def SimReachable (x : Stmt) (hd : Hd) (h : Pins) (pub : Pub) : Prop :=
  (∃ hc ∈ τ.header.support, G.header x hc = hd) ∧
    ∃ c ∈ τ.sim.support, G.sim x hd h c = .done pub

variable {G τ} {Satisfies : Stmt → Wit → Prop}

/-- A completed prefix that the real prover can reach, the simulator can reach. -/
theorem Simulated.simReachable (hsim : G.Simulated τ Satisfies) {x : Stmt} {w : Wit}
    (hw : Satisfies x w) {hd : Hd} {h : Pins} {s : TP} {pub : Pub}
    (hr : G.RealReachable τ x w hd h s pub) : G.SimReachable τ x hd h pub := by
  obtain ⟨hhd, hs, v, hv, hpub⟩ := hr
  have hmem : Result.done pub ∈ (τ.sim.map (G.sim x hd h)).support := by
    rw [← hsim.prefix_eq x w hw hd h, PMF.mem_support_bind_iff]
    exact ⟨s, hs, (PMF.mem_support_map_iff _ _ _).mpr ⟨v, hv, hpub⟩⟩
  exact ⟨hhd, (PMF.mem_support_map_iff _ _ _).mp hmem⟩

/-- **The prefix hypothesis of the two-call theorems.** For a fixed header, take the prover's tape
as the hidden state. Averaged over it, uniform pins followed by the real prefix have the law of
uniform pins followed by the simulated prefix. -/
theorem Simulated.pinsPrefixLaw_eq [AddCommGroup Pins] [Fintype Pins]
    (hsim : G.Simulated τ Satisfies) {x : Stmt} {w : Wit} (hw : Satisfies x w) (hd : Hd) :
    (τ.prover.bind fun s => pinsPrefixLaw fun h => τ.verifier.map (G.real x w hd h s)) =
      pinsPrefixLaw fun h => τ.sim.map (G.sim x hd h) :=
  bind_pinsPrefixLaw_of_forall fun h => hsim.prefix_eq x w hw hd h

variable (G τ)

/-! ### The ideal-opening game on tapes -/

/-- What the simulator makes public before any opening: the header, the pins and the simulated
prefix, on explicit coins. -/
def simPublic (x : Stmt) (c : HC × Pins × CS) : Hd × Pins × Result Ab Pub :=
  (G.header x c.1, c.2.1, G.sim x (G.header x c.1) c.2.1 c.2.2)

/-- The simulator's public law of the header, the pins and the prefix. The error terms of the
opening layer are probabilities under this law. -/
noncomputable def simPublicLaw [Fintype Pins] [Nonempty Pins] (x : Stmt) :
    PMF (Hd × Pins × Result Ab Pub) :=
  (prodLaw τ.header (prodLaw (uniform Pins) τ.sim)).map (G.simPublic x)

end PrefixGame

/-! ## A prefix game from stages -/

section OfStages

variable (header : Stmt → HC → Hd) (start : Stmt → Hd → Pins → Pub₀) (init : Stmt → Wit → Priv₀)
  (query : Pub → Data →ₗ[B] B) (target : Pub → B)

/-- The prefix game of one real run on two tapes. The run starts from the public state
`start x hd h` and the private state `init x w`. Its prefix is the public part of the result. For a
schedule take `CoinStage.compTapes` for `run`. -/
def PrefixGame.ofStage (run : CoinStage Pub₀ Priv₀ (TP × TV) Ab Pub Priv)
    (sim : SimStage Pub₀ CS Ab Pub) (data : Stmt → Wit → TP → Data) :
    PrefixGame B Stmt Wit HC Hd Pins TP TV CS Ab Pub Data where
  header := header
  real x w hd h s v := (run (start x hd h) (init x w) (s, v)).map Prod.fst
  sim x hd h := sim (start x hd h)
  data := data
  query := query
  target := target

end OfStages

end Ideal

end PQZcash.Hinoki.ZK
