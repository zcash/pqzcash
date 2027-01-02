module

public import PQZcash.Hinoki.ZK.Covers
public import PQZcash.Hinoki.ZK.Game
public import PQZcash.Hinoki.ZK.Pins

@[expose] public section

/-!
# The two-call experiment

The opening service is called twice. The first call publishes the pins `h = J (E D + P p)` of the
committed word. Then the verifier and the prover run a public prefix, which fixes the claim and
the rows that the second call will disclose. The second call publishes those disclosures
`L (E D + P p)`. This file defines the real and the simulated experiment and proves the steps with
which `Interactive.lean` compares them, when the pads cover the data (`Covers`).

## Two calls

`twoCallReal` is the real experiment and `twoCallSim` the simulated one. The section
`§ The two-call experiment` below says what the model assumes, and why the prefix hypothesis is
stated for the law averaged over the hidden state.

## One pair of data at a time

Coverage asks the pads to absorb every change of data that keeps the claim. Each proof uses it for
one difference only, that of the true data and the dummy. The lemmas named `_of_mem_range` and
`_of_reachable` take that as their hypothesis: `A (E (D - D'))` is in `range (A ∘ P)`. They are the
statements to use if coverage fails but the differences that occur are still absorbed.

## What is not here

Whether a prefix is covered is a question about the real layout, and so is the probability of
`Bad`. The maps `E`, `P`, `J` and the right inverse `C` are fixed inputs: apply the theorems for
each value of the public header that determines them. A header for which no `C` exists is a
separate failure, to be charged before these theorems apply.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle
open scoped ENNReal

/-! ## Identical until bad -/

/-- **Identical until bad.** Two experiments that start with the same draw `ω`, and continue in
the same way unless `ω` is in `Bad`, differ on every event by at most the probability of `Bad`. -/
theorem eventClose_bind_of_eq_off {Ω β : Type*} (μ : PMF Ω) {f g : Ω → PMF β} (Bad : Set Ω)
    (h : ∀ ω ∈ μ.support, ω ∉ Bad → f ω = g ω) :
    EventClose (μ.bind f) (μ.bind g) (μ.toOuterMeasure Bad) := by
  have key : ∀ (f g : Ω → PMF β), (∀ ω ∈ μ.support, ω ∉ Bad → f ω = g ω) → ∀ T : Set β,
      (μ.bind f).toOuterMeasure T ≤ (μ.bind g).toOuterMeasure T + μ.toOuterMeasure Bad := by
    intro f g h T
    rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply,
      ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun ω => ?_
    by_cases hbad : ω ∈ Bad
    · rw [Set.indicator_of_mem hbad]
      exact le_add_left (mul_le_of_le_one_right' (toOuterMeasure_apply_le_one _ _))
    · by_cases hω : ω ∈ μ.support
      · rw [h ω hω hbad]
        exact le_self_add
      · rw [(μ.apply_eq_zero_iff ω).mpr hω, zero_mul]
        exact zero_le
  exact fun T => ⟨key f g h T, key g f (fun ω hω hbad => (h ω hω hbad).symm) T⟩

variable {B Data Pads Words Pins Obs Rest : Type*} [CommRing B]
  [AddCommGroup Data] [Module B Data] [AddCommGroup Pads] [Module B Pads]
  [AddCommGroup Words] [Module B Words] [AddCommGroup Pins] [Module B Pins]
  [AddCommGroup Obs] [Module B Obs] [AddCommGroup Rest] [Module B Rest]
  {ℓ : Data →ₗ[B] B} {E : Data →ₗ[B] Words} {P : Pads →ₗ[B] Words} {J : Words →ₗ[B] Pins}
  {C : Pins →ₗ[B] Pads}

/-! ## The later disclosures at fixed pins -/

section Fibre

variable {L : Words →ₗ[B] Rest}

/-- A shift of pads that matches the pins and the later disclosures of `D` to those of `D'` also
matches their pinned words: `L` sees `pinnedWord` of `D` at pads `z` as that of `D'` at
`z + b`. No property of `C` is used. -/
theorem apply_pinnedWord_shift {D D' : Data} {b : Pads}
    (hb : ∀ p, J.prod L (E D + P p) = J.prod L (E D' + P (p + b))) (h : Pins) (z : Pads) :
    L (pinnedWord E P J C D h z) = L (pinnedWord E P J C D' h (z + b)) := by
  have hJ : J (E D) = J (E D') + (J ∘ₗ P) b := by
    simpa using congrArg Prod.fst (hb 0)
  have hL : L (E D + P (correct C (J ∘ₗ P) h (J (E D)) z)) =
      L (E D' + P (correct C (J ∘ₗ P) h (J (E D)) z + b)) :=
    congrArg Prod.snd (hb _)
  rw [pinnedWord, pinnedWord, hL, hJ, correct_add]

variable [Fintype Pads]

/-- **Same pins, same view, for one pair of data.** Suppose the pads absorb the difference of
`D` and `D'` in the pins and the later disclosures together. Then for every pins `h`, the later
disclosures of the pinned word have the same law for `D` and for `D'`.

The proof translates the pads by the absorbing shift. It holds for every `C`. -/
theorem same_pins_same_view_of_mem_range {D D' : Data}
    (hmem : J.prod L (E (D - D')) ∈ LinearMap.range (J.prod L ∘ₗ P)) (C : Pins →ₗ[B] Pads)
    (h : Pins) :
    (uniform Pads).map (fun z => L (pinnedWord E P J C D h z)) =
      (uniform Pads).map (fun z => L (pinnedWord E P J C D' h z)) := by
  obtain ⟨b, hb⟩ := exists_shift_of_mem_range hmem
  calc (uniform Pads).map (fun z => L (pinnedWord E P J C D h z))
      = (uniform Pads).map ((fun z => L (pinnedWord E P J C D' h z)) ∘ (· + b)) :=
        congrArg (PMF.map · _) (funext fun z => apply_pinnedWord_shift hb h z)
    _ = (uniform Pads).map (fun z => L (pinnedWord E P J C D' h z)) := by
        rw [← PMF.map_comp, map_uniform_add_right]

end Fibre

/-! ## The two-call experiment

The model has a hidden state `s : S` with law `σ`. It stands for everything private that is fixed
when the word is committed: the witness and every mask. `data s` is the committed data. The
compact pads `p` are uniform and independent of `s`.

1. **First call.** The pins `h = J (E (data s) + P p)` are published.
2. **Prefix.** A public prefix `x : Pre` is drawn from `preReal s h`. It is everything public up
   to the second call. For an honest verifier it also holds the verifier's later coins, which are
   independent of the prover and can be drawn in advance. An abort is a value of `Pre`.
3. **Second call.** The prefix fixes the later rows `L x`, and `L x (E (data s) + P p)` is
   published.

Three hypotheses are built into this shape. They are the honest content of the model.

* The prefix reads the pads only through the pins: `preReal` takes `s` and `h`, not `p`. In Hinoki
  the compact pads enter the word only in the opening layer. Before the second call they are seen
  through the opaque tree handle and the two pins, and the masked reductions read the data alone.
* The hidden state is independent of the pads.
* The later rows, the claim `ℓ x` and the dummy are functions of the prefix.

The prefix hypothesis `hpre` of the theorems says that pins and prefix have the simulated law
`pinsPrefixLaw pre` *after averaging over the hidden state*. This is what an ideal-prefix theorem
gives. It cannot be asked for each fixed `s`: a real prefix message is a function of masks in
`s`, while the simulated one is random. For data fixed in advance take `σ = PMF.pure s`.

A prefix that aborts before the second call fits with `Rest x = PUnit`, `L x = 0` and `ℓ x = 0`. The
claim hypothesis is then trivial, and coverage holds because `J ∘ P` is surjective. -/

section TwoCall

variable [Fintype Pads] [Fintype Pins] {S Pre : Type*} {Rest : Pre → Type*}
  [∀ x, AddCommGroup (Rest x)] [∀ x, Module B (Rest x)]
  {σ : PMF S} {data : S → Data} {preReal : S → Pins → PMF Pre} {pre : Pins → PMF Pre}
  {dummy : Pre → Data} {ℓ : Pre → Data →ₗ[B] B} {L : ∀ x, Words →ₗ[B] Rest x}

/-- Uniform pins, then a prefix drawn from the kernel `pre`, as a joint law. -/
noncomputable def pinsPrefixLaw (pre : Pins → PMF Pre) : PMF (Pins × Pre) :=
  (uniform Pins).bind fun h => (pre h).map (Prod.mk h)

/-- A pair of pins and prefix is possible exactly when the prefix is possible for those pins. -/
theorem mem_support_pinsPrefixLaw {pre : Pins → PMF Pre} {h : Pins} {x : Pre} :
    (h, x) ∈ (pinsPrefixLaw pre).support ↔ x ∈ (pre h).support := by
  simp only [pinsPrefixLaw, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image,
    Prod.mk.injEq]
  constructor
  · rintro ⟨h', -, x', hx', rfl, rfl⟩
    exact hx'
  · exact fun hx => ⟨h, mem_support_uniform h, x, hx, rfl, rfl⟩

/-- A prefix kernel that agrees with `pre` after averaging over the hidden state, for each pins,
gives the joint form of the prefix hypothesis. -/
theorem bind_pinsPrefixLaw_of_forall (hpre : ∀ h, (σ.bind fun s => preReal s h) = pre h) :
    (σ.bind fun s => pinsPrefixLaw (preReal s)) = pinsPrefixLaw pre := by
  simp only [pinsPrefixLaw, ← hpre, PMF.map_bind]
  exact PMF.bind_comm _ _ _

/-- **The real two-call view.** Hidden state `s`, uniform pads `p`, the pins, a prefix `x` that
reads `s` and the pins, and the later disclosures `L x` of the committed word. -/
noncomputable def twoCallReal (E : Data →ₗ[B] Words) (P : Pads →ₗ[B] Words)
    (J : Words →ₗ[B] Pins) (σ : PMF S) (data : S → Data) (preReal : S → Pins → PMF Pre)
    (L : ∀ x, Words →ₗ[B] Rest x) : PMF (Pins × Σ x, Rest x) :=
  σ.bind fun s => (uniform Pads).bind fun p =>
    (preReal s (J (E (data s) + P p))).map fun x =>
      (J (E (data s) + P p), ⟨x, L x (E (data s) + P p)⟩)

/-- What the simulator computes in the second call, from the pins `h` it published, the prefix
`x` and fresh pads `z`: the later disclosures of the pinned word of the dummy data `dummy x`.
Every argument is public or a fresh coin. -/
def simOpening (E : Data →ₗ[B] Words) (P : Pads →ₗ[B] Words) (J : Words →ₗ[B] Pins)
    (C : Pins →ₗ[B] Pads) (dummy : Pre → Data) (L : ∀ x, Words →ₗ[B] Rest x) (h : Pins)
    (x : Pre) (z : Pads) : Pins × Σ x, Rest x :=
  (h, ⟨x, L x (pinnedWord E P J C (dummy x) h z)⟩)

/-- **The simulated two-call view.** Uniform pins, a prefix from the simulated kernel `pre`, then
`simOpening` on fresh uniform pads. -/
noncomputable def twoCallSim (E : Data →ₗ[B] Words) (P : Pads →ₗ[B] Words)
    (J : Words →ₗ[B] Pins) (C : Pins →ₗ[B] Pads) (pre : Pins → PMF Pre) (dummy : Pre → Data)
    (L : ∀ x, Words →ₗ[B] Rest x) : PMF (Pins × Σ x, Rest x) :=
  (uniform Pins).bind fun h => (pre h).bind fun x =>
    (uniform Pads).map (simOpening E P J C dummy L h x)

/-- The hidden state with the pins and the prefix it leads to. Both experiments start with this
draw. -/
noncomputable def hiddenPrefixLaw (σ : PMF S) (preReal : S → Pins → PMF Pre) :
    PMF (S × Pins × Pre) :=
  σ.bind fun s => (pinsPrefixLaw (preReal s)).map (Prod.mk s)

/-- A possible draw of `hiddenPrefixLaw` has a possible hidden state and a possible prefix. -/
theorem mem_support_hiddenPrefixLaw {ω : S × Pins × Pre}
    (hω : ω ∈ (hiddenPrefixLaw σ preReal).support) :
    ω.1 ∈ σ.support ∧ ω.2.2 ∈ (preReal ω.1 ω.2.1).support := by
  obtain ⟨s, h, x⟩ := ω
  simp only [hiddenPrefixLaw, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image,
    Prod.mk.injEq] at hω
  obtain ⟨s', hs', ⟨h', x'⟩, hx', rfl, rfl, rfl⟩ := hω
  exact ⟨hs', mem_support_pinsPrefixLaw.mp hx'⟩

/-- Forgetting the hidden state leaves the pins and the prefix. -/
theorem map_snd_hiddenPrefixLaw (σ : PMF S) (preReal : S → Pins → PMF Pre) :
    (hiddenPrefixLaw σ preReal).map Prod.snd = σ.bind fun s => pinsPrefixLaw (preReal s) := by
  simp only [hiddenPrefixLaw, PMF.map_bind, PMF.map_comp]
  exact congrArg _ (funext fun s => PMF.map_id _)

/-- The real view, after the pins and pads are disintegrated: draw the hidden state, pins and
prefix, then open the pinned word of the *true* data on fresh pads. -/
theorem twoCallReal_eq_bind (hC : (J ∘ₗ P) ∘ₗ C = LinearMap.id) (σ : PMF S) (data : S → Data)
    (preReal : S → Pins → PMF Pre) (L : ∀ x, Words →ₗ[B] Rest x) :
    twoCallReal E P J σ data preReal L =
      (hiddenPrefixLaw σ preReal).bind fun ω =>
        (uniform Pads).map (simOpening E P J C (fun _ => data ω.1) L ω.2.1 ω.2.2) := by
  simp only [twoCallReal, hiddenPrefixLaw, pinsPrefixLaw, PMF.bind_bind, PMF.bind_map,
    Function.comp_def]
  refine congrArg _ (funext fun s => ?_)
  -- Read the continuation as a function of the pins and the word, and disintegrate those.
  have hword := congrArg
    (PMF.bind · fun hw : Pins × Words => (preReal s hw.1).map fun x =>
      ((hw.1, ⟨x, L x hw.2⟩) : Pins × Σ x, Rest x))
    (pins_word_disintegration (E := E) hC (data s))
  simp only [PMF.bind_map, PMF.bind_bind, Function.comp_def] at hword
  rw [hword]
  refine congrArg _ (funext fun h => ?_)
  exact PMF.bind_comm (uniform Pads) (preReal s h) fun z x =>
    PMF.pure (simOpening E P J C (fun _ => data s) L h x z)

/-- The simulated view, started from the same draw as the real one. -/
theorem twoCallSim_eq_bind (hpre : (σ.bind fun s => pinsPrefixLaw (preReal s)) = pinsPrefixLaw pre)
    (E : Data →ₗ[B] Words) (P : Pads →ₗ[B] Words) (J : Words →ₗ[B] Pins) (C : Pins →ₗ[B] Pads)
    (dummy : Pre → Data) (L : ∀ x, Words →ₗ[B] Rest x) :
    twoCallSim E P J C pre dummy L =
      (hiddenPrefixLaw σ preReal).bind fun ω =>
        (uniform Pads).map (simOpening E P J C dummy L ω.2.1 ω.2.2) := by
  have hsim : twoCallSim E P J C pre dummy L =
      (pinsPrefixLaw pre).bind fun hx =>
        (uniform Pads).map (simOpening E P J C dummy L hx.1 hx.2) := by
    simp only [twoCallSim, pinsPrefixLaw, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  rw [hsim, ← hpre, ← map_snd_hiddenPrefixLaw, PMF.bind_map]
  rfl

omit [Fintype Pins] in
/-- At a prefix where the pads absorb the difference of the true data and the dummy, opening the
true data and opening the dummy have the same law. -/
theorem map_simOpening_eq {x : Pre} {D : Data}
    (hmem : J.prod (L x) (E (D - dummy x)) ∈ LinearMap.range (J.prod (L x) ∘ₗ P))
    (C : Pins →ₗ[B] Pads) (h : Pins) :
    (uniform Pads).map (simOpening E P J C (fun _ => D) L h x) =
      (uniform Pads).map (simOpening E P J C dummy L h x) := by
  have hview := congrArg (PMF.map fun v : Rest x => ((h, ⟨x, v⟩) : Pins × Σ x, Rest x))
    (same_pins_same_view_of_mem_range hmem C h)
  rw [PMF.map_comp, PMF.map_comp] at hview
  exact hview

end TwoCall

end PQZcash.Hinoki.ZK
