module

public import PQZcash.Hinoki.ZK.RustDecoderLaw

@[expose] public section

/-!
# A header reading whose binding points are sampled

The completeness bound of `RecoveryComplete.lean` takes a hypothesis `hz`: the binding points of
the header of uniform blocks are uniform. The header readings of the miniatures have constant
binding points, for which `hz` is false. This file gives readings whose binding points are
read from header blocks, and proves `hz` and `hall` for them. So the completeness bound and
the zero-knowledge endpoint hold for one and the same reading.

## The Rust

`Policy::binding_points` (`pcs/beep/mod.rs:250-254`) opens a transcript of its own, absorbs
the root, the frame, the number of data words and the masking seed (`bind_policy`, `:243-248`, in
the order of upstream `main`), and returns `challenger.fields(BINDING_SAMPLES)`: one sample of
16 bytes for each binding point, read by `F128::from_bytes` (`Blake2sTranscript::field`,
`transcript/mod.rs:75-79`).
`BINDING_SAMPLES` is `2` (`pcs/beep/mod.rs:26`), which is `Geometry.recovery.pins`.
`prove_or_verify` uses them as the pins (`pcs/beep/mod.rs:769`). In the precomputed order
(proposed, on a local branch of the Rust) the transcript starts from a state computed at keygen
after the items that the key fixes (for a seeded key the frame, a mask layout version, the pad
count and the number of data words), and absorbs the root and then the seed. For placement S′
(also on a local branch) the layout version is that of S′'s own rule, the pad item is the
region, `128 R` words, the occupied words follow the number of data words, and a proof absorbs
the root alone, since an S′ key has no masking seed.

## The model

* `HeaderReading.withPoints R₀`: the header of `R₀` together with the binding points. Its
  header coins are those of `R₀` and one more block for each binding point, read by
  `BlockField.f128OfBlock`. Binding point `i` is sample `i` of `fields(BINDING_SAMPLES)`.
* `pointsReading G`: the reading whose header is the binding points and nothing else.

## Results

* `withPoints_hz`: `hz`, by `BlockField.map_f128OfBlock`. No hypothesis.
* `withPoints_hall`: `hall` for `R₀.withPoints` from `hall` for `R₀`. `pointsReading_hall`:
  `hall` with no hypothesis.

## What is not the Rust

The samples of the binding points are header samples of the one transcript of the model: the layout
of an endpoint says in which chain. In the Rust they come from a transcript with its own domain,
whose input is the root, the frame and the word count. The designed prover has no masking seed. That
the binding points are uniform is exact here because a header sample is a uniform block, which is
the random-oracle model of that transcript.
-/

namespace PQZcash.Hinoki.ZK

namespace RustDecoder

open PQZcash.Oracle PQZcash.Fields Disclosures LayoutS Schedule Checks Recovery CompactS
  GoodProb BlockField
open scoped ENNReal

/-- Every element of `F128` is the field element of some block. -/
theorem f128OfBlock_surjective : Function.Surjective f128OfBlock := by
  intro y
  have h : y ∈ ((uniform Block).map f128OfBlock).support := by
    rw [map_f128OfBlock]
    exact mem_support_uniform y
  obtain ⟨b, -, hb⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  exact ⟨b, hb⟩

/-- **The field elements of the last `n` of `m + n` uniform blocks are uniform.** -/
theorem map_f128OfBlock_natAdd (m n : ℕ) :
    (uniform (Fin (m + n) → Block)).map (fun f i => f128OfBlock (f (Fin.natAdd m i))) =
      uniform (Fin n → F128) := by
  have hfun : (fun (f : Fin (m + n) → Block) (i : Fin n) => f128OfBlock (f (Fin.natAdd m i))) =
      (fun (t : Fin n → Block) i => f128OfBlock (t i)) ∘ fun f => f ∘ Fin.natAdd m := rfl
  rw [hfun, ← PMF.map_comp, map_uniform_comp_injective _ (Fin.natAdd_injective n m)]
  exact map_uniform_pi_map _ map_f128OfBlock

section WithPoints

variable {Stmt HC Hd : Type} {header : Stmt → HC → Hd} {G : Geometry}

/-- The header with binding points: the header of the first coins, and the binding points,
which are the other coins. -/
def withPointsHeader (header : Stmt → HC → Hd) (n : ℕ) (x : Stmt) (hc : HC × (Fin n → F128)) :
    Hd × (Fin n → F128) :=
  (header x hc.1, hc.2)

/-- **A header reading with sampled binding points.** The header is the header of `R₀` and the
binding points. Its coins are the header coins of `R₀`, read from the first `R₀.nh` blocks,
and one more block for each binding point, read by `f128OfBlock`: the samples of
`challenger.fields(BINDING_SAMPLES)` in `Policy::binding_points`
(`pcs/beep/mod.rs:250-254`). The binding points of `R₀` are not used. -/
def HeaderReading.withPoints (R₀ : HeaderReading Stmt HC Hd header G) :
    HeaderReading Stmt (HC × (Fin G.pins → F128)) (Hd × (Fin G.pins → F128))
      (withPointsHeader header G.pins) G where
  nh := R₀.nh + G.pins
  decH f := (R₀.decH fun i => f (Fin.castAdd G.pins i),
    fun i => f128OfBlock (f (Fin.natAdd R₀.nh i)))
  recH x hd := (R₀.recH x hd.1, hd.2)
  recH_header x hc := Prod.ext (R₀.recH_header x hc.1) rfl
  z hd := hd.2

variable (R₀ : HeaderReading Stmt HC Hd header G)

/-- **The sampled binding points are uniform**: the hypothesis `hz` of the completeness
bounds, for `R₀.withPoints` and every statement. No hypothesis on `R₀`. -/
theorem withPoints_hz (x : Stmt) :
    (uniform (Fin R₀.withPoints.nh → Block)).map
        (fun f => R₀.withPoints.z (withPointsHeader header G.pins x (R₀.withPoints.decH f))) =
      uniform (Fin G.pins → F128) :=
  map_f128OfBlock_natAdd R₀.nh G.pins

/-- **Every header with binding points is the header of some blocks**, if every header of
`R₀` is: the hypothesis `hall` of the zero-knowledge endpoints for `R₀.withPoints`. -/
theorem withPoints_hall (hall : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (x : Stmt) (hd : Hd × (Fin G.pins → F128)) :
    ∃ f : Fin R₀.withPoints.nh → Block,
      withPointsHeader header G.pins x (R₀.withPoints.decH f) = hd := by
  obtain ⟨f₀, hf₀⟩ := hall x hd.1
  choose b hb using fun i => f128OfBlock_surjective (hd.2 i)
  refine ⟨Fin.append f₀ b, Prod.ext ?_ (funext fun i => ?_)⟩
  · change header x (R₀.decH fun i => Fin.append f₀ b (Fin.castAdd G.pins i)) = hd.1
    simp only [Fin.append_left]
    exact hf₀
  · change f128OfBlock (Fin.append f₀ b (Fin.natAdd R₀.nh i)) = hd.2 i
    rw [Fin.append_right, hb]

end WithPoints

section Points

variable {Stmt : Type} (G : Geometry)

/-- The header that is the binding points: the header coins themselves. -/
def pointsHeader (Stmt : Type) (n : ℕ) (_ : Stmt) (hc : Fin n → F128) : Fin n → F128 := hc

/-- **The header reading whose header is the binding points.** One header sample for each
binding point, read by `f128OfBlock`, as `Policy::binding_points` reads
`challenger.fields(BINDING_SAMPLES)` (`pcs/beep/mod.rs:250-254`). -/
def pointsReading :
    HeaderReading Stmt (Fin G.pins → F128) (Fin G.pins → F128) (pointsHeader Stmt G.pins) G where
  nh := G.pins
  decH f i := f128OfBlock (f i)
  recH _ hd := hd
  recH_header _ _ := rfl
  z hd := hd

/-- **Every pair of binding points is the header of some blocks**: the hypothesis `hall` of
the zero-knowledge endpoints, for `pointsReading`. -/
theorem pointsReading_hall (x : Stmt) (hd : Fin G.pins → F128) :
    ∃ f : Fin (pointsReading (Stmt := Stmt) G).nh → Block,
      pointsHeader Stmt G.pins x ((pointsReading (Stmt := Stmt) G).decH f) = hd := by
  choose b hb using fun i => f128OfBlock_surjective (hd i)
  exact ⟨b, funext hb⟩

end Points

end RustDecoder

end PQZcash.Hinoki.ZK
