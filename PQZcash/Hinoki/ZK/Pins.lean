module

public import Mathlib.LinearAlgebra.Prod
public import PQZcash.Hinoki.ZK.Uniform

@[expose] public section

/-!
# Pins: early evaluations and the corrected-pad sampler

The prover commits to a word `E D + P p` and at once publishes two evaluations of it, the *pins*
`h = J (E D + P p)`. Only later does the public query become known. A simulator must therefore
publish pins first and find pads that agree with them afterwards. This file gives the sampler that
does so, and proves that it has the right law.

## Setting

`K : Pads → Pins` is the pin map on pads, `J ∘ P` in the application, and `a : Pins` is the
contribution `J (E D)` of the data. So the pins of pads `p` are `a + K p`. The sampler takes a
right inverse `C` of `K` as an input, `K ∘ C = id`. It does not find one.

## Results

* `correct C K h a z = z + C (h − a − K z)` moves fresh pads `z` to pads with pins `h`
  (`add_apply_correct`). `pinnedWord` is the committed word with those pads.
* `pins_pad_law`: a uniform pad together with its pins has the same law as uniform pins followed
  by the sampler. This is the form that composes. It is a statement about a joint law, and so
  avoids conditioning on the pins.
* `pins_pad_disintegration` and `pins_word_disintegration` restate these for `K = J ∘ P` and
  `a = J (E D)`.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle

variable {B Data Pads Words Pins : Type*} [Ring B]
  [AddCommGroup Data] [Module B Data] [AddCommGroup Pads] [Module B Pads]
  [AddCommGroup Words] [Module B Words] [AddCommGroup Pins] [Module B Pins]

/-! ## The sampler -/

section Sampler

variable {C : Pins →ₗ[B] Pads} {K : Pads →ₗ[B] Pins}

/-- The corrected pads `z + C (h − a − K z)`. Here `h` is the pins to hit, `a` the contribution of
the data to the pins, and `z` fresh pads. The simulator runs this, so `C` is an input. -/
def correct (C : Pins →ₗ[B] Pads) (K : Pads →ₗ[B] Pins) (h a : Pins) (z : Pads) : Pads :=
  z + C (h - a - K z)

/-- The corrected pads have pins `h`: `a + K (correct C K h a z) = h` when `K ∘ C = id`. -/
theorem add_apply_correct (hC : K ∘ₗ C = LinearMap.id) (h a : Pins) (z : Pads) :
    a + K (correct C K h a z) = h := by
  have hKC (x : Pins) : K (C x) = x := LinearMap.congr_fun hC x
  rw [correct, map_add, hKC]
  abel

/-- Shifting the pads by `b` commutes with the sampler, once the shift's own pins `K b` are moved
into the data's contribution. No property of `C` is used. -/
theorem correct_add (h a : Pins) (z b : Pads) :
    correct C K h (a + K b) z + b = correct C K h a (z + b) := by
  simp only [correct, map_add, map_sub]
  abel

/-- Pads split into the corrected pads, which have pins `h`, and their own pins before
correction. The inverse corrects back to the old pins. -/
def padEquivFibreProd (hC : K ∘ₗ C = LinearMap.id) (h a : Pins) :
    Pads ≃ {p : Pads // a + K p = h} × Pins where
  toFun z := (⟨correct C K h a z, add_apply_correct hC h a z⟩, K z)
  invFun x := x.1.1 + C (x.2 - K x.1.1)
  left_inv z := by
    have hKC (x : Pins) : K (C x) = x := LinearMap.congr_fun hC x
    simp only [correct, map_add, map_sub, hKC]
    abel
  right_inv := by
    rintro ⟨⟨p, hp⟩, k⟩
    have hKC (x : Pins) : K (C x) = x := LinearMap.congr_fun hC x
    have hK : K (p + C (k - K p)) = k := by rw [map_add, hKC]; abel
    refine Prod.ext (Subtype.ext ?_) hK
    subst hp
    change correct C K (a + K p) a (p + C (k - K p)) = p
    rw [correct, hK]
    simp only [map_sub, map_add]
    abel

end Sampler

/-! ## Laws -/

section Laws

variable [Fintype Pads] [Fintype Pins] {C : Pins →ₗ[B] Pads} {K : Pads →ₗ[B] Pins}

/-- Correcting fresh pads to uniform pins gives uniform pads. This holds for every `C`. -/
theorem map_correct_uniform_prod (C : Pins →ₗ[B] Pads) (K : Pads →ₗ[B] Pins) (a : Pins) :
    (uniform (Pins × Pads)).map (fun hz => correct C K hz.1 a hz.2) = uniform Pads := by
  -- The map is a surjective linear map followed by a translation.
  have hsurj : Function.Surjective (C.coprod (LinearMap.id - C ∘ₗ K)) := fun p =>
    ⟨(K p, p), by simp⟩
  have hfun : (fun hz : Pins × Pads => correct C K hz.1 a hz.2) =
      (· - C a) ∘ C.coprod (LinearMap.id - C ∘ₗ K) := by
    funext ⟨h, z⟩
    simp only [correct, Function.comp_apply, LinearMap.coprod_apply, LinearMap.sub_apply,
      LinearMap.id_apply, LinearMap.comp_apply, map_sub]
    abel
  rw [hfun, ← PMF.map_comp, map_uniform_linearMap _ hsurj, map_uniform_sub_right]

/-- **A uniform pad and its pins, without conditioning.** Drawing uniform pads `p` and computing
the pins `a + K p` gives the same joint law as drawing uniform pins `h` and then running the
sampler `correct C K h a` on fresh pads. -/
theorem pins_pad_law (hC : K ∘ₗ C = LinearMap.id) (a : Pins) :
    (uniform Pads).map (fun p => (a + K p, p)) =
      (uniform Pins).bind fun h => (uniform Pads).map fun z => (h, correct C K h a z) := by
  have hbind : ((uniform Pins).bind fun h => (uniform Pads).map fun z => (h, correct C K h a z)) =
      (uniform (Pins × Pads)).map fun hz => (hz.1, correct C K hz.1 a hz.2) :=
    (bind_uniform_prod (PMF.pure ∘ fun hz : Pins × Pads => (hz.1, correct C K hz.1 a hz.2))).symm
  have hfun : (fun hz : Pins × Pads => (hz.1, correct C K hz.1 a hz.2)) =
      (fun p => (a + K p, p)) ∘ fun hz => correct C K hz.1 a hz.2 := by
    funext hz
    simp only [Function.comp_apply, add_apply_correct hC]
  rw [hbind, hfun, ← PMF.map_comp, map_correct_uniform_prod]

end Laws

/-! ## Pins of a committed word -/

section Word

variable {E : Data →ₗ[B] Words} {P : Pads →ₗ[B] Words} {J : Words →ₗ[B] Pins}
  {C : Pins →ₗ[B] Pads}

/-- The word `E D + P p*` for data `D`, with pads `p* = z + C (h − J E D − J P z)` corrected to
the pins `h`. With a dummy for `D` this is what the simulator hands to the opening. -/
def pinnedWord (E : Data →ₗ[B] Words) (P : Pads →ₗ[B] Words) (J : Words →ₗ[B] Pins)
    (C : Pins →ₗ[B] Pads) (D : Data) (h : Pins) (z : Pads) : Words :=
  E D + P (correct C (J ∘ₗ P) h (J (E D)) z)

variable [Fintype Pads] [Fintype Pins]

/-- **Pins and pads, disintegrated.** For every data `D`, the joint law of the pins and the
uniform pads behind them is: uniform pins `h`, then the corrected-pad sampler on fresh pads. -/
theorem pins_pad_disintegration (hC : (J ∘ₗ P) ∘ₗ C = LinearMap.id) (D : Data) :
    (uniform Pads).map (fun p => (J (E D + P p), p)) =
      (uniform Pins).bind fun h =>
        (uniform Pads).map fun z => (h, correct C (J ∘ₗ P) h (J (E D)) z) := by
  rw [← pins_pad_law hC (J (E D))]
  exact congrArg (PMF.map · _) (funext fun p => by rw [map_add J]; rfl)

/-- **Pins and the committed word, disintegrated.** The joint law of the pins and the word
`E D + P p` is: uniform pins `h`, then `pinnedWord` on fresh pads. -/
theorem pins_word_disintegration (hC : (J ∘ₗ P) ∘ₗ C = LinearMap.id) (D : Data) :
    (uniform Pads).map (fun p => (J (E D + P p), E D + P p)) =
      (uniform Pins).bind fun h => (uniform Pads).map fun z => (h, pinnedWord E P J C D h z) := by
  have h := congrArg (PMF.map fun hp : Pins × Pads => (hp.1, E D + P hp.2))
    (pins_pad_disintegration (E := E) hC D)
  simpa only [PMF.map_comp, PMF.map_bind, Function.comp_def, pinnedWord] using h

end Word

end PQZcash.Hinoki.ZK
