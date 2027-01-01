module

public import PQZcash.Hinoki.ZK.RustDecoder

@[expose] public section

/-!
# The header reading and the numbers of squeezes of the decoder of the Rust

`rustDecoder_hall`: if every header value is the header of some blocks, it is the header of possible
header coins of `RustDecoder.rustDecoder`. This is the hypothesis `hall` of the endpoints for this
decoder.

`recovery_squeezes`: at `Geometry.recovery` with the caps `64` the opening has `55`, `66` and `140`
squeezes in the three stages, and a wide challenge of `64` blocks is wide enough.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder
open scoped ENNReal

section Endpoint

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd : Type} {p : Profile} {G : Geometry} {S : Placement G}
  {header : Stmt → HC → Hd} (R : HeaderReading Stmt HC Hd header G) (fq2 : Block → Fq2)
  (β : ℕ → F128) (k : ℕ) [NeZero k] (h₁ h₂ K₀ K₁ : ℕ) (hq₀ : G.queries₀ ≤ 2 ^ h₁)
  (hq₁ : G.queries₁ ≤ 2 ^ h₂) (Why : Type)
  {P : Compiled p Fp Fq2 Stmt Hd (Fin G.pins → F128)}
  (D : LayoutS.DataLayout S (DataIdx p P.witnessWords)) (piv : Fin G.pins → S.PadIdx)
  (ctx : Context)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
  (ser serO : RoundMsg (Fin G.pins → F128) (Chunk (sorts Fp Fq2)) F128 → List UInt8)
  {Aux γ : Type} {Src : Source p Fp Fq2 Stmt Hd (Fin G.pins → F128)}

local notation "ℰ" => rustDecoder (Fp := Fp) R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ p

omit [Fintype Fp] [Fintype Fq2] in
/-- Every header is the header of some wide challenges of `codedDecoder`, for any codes, if it
is the header of some blocks. `rustDecoder_hall` is the case of `rustDecoder`. -/
theorem codedDecoder_hall (cnt : CoinCode → ℕ)
    (dec : (c : CoinCode) → (Fin (cnt c) → Block) → (sorts Fp Fq2).Coin c)
    (hall : ∀ x hd, ∃ f : Fin R.nh → Block, header x (R.decH f) = hd) (x : Stmt) (hd : Hd) :
    ∃ f : Fin (codedDecoder (Fp := Fp) R β k h₁ h₂ K₀ K₁ hq₀ hq₁ cnt dec p).nh → Fin k → Block,
      header x ((codedDecoder (Fp := Fp) R β k h₁ h₂ K₀ K₁ hq₀ hq₁ cnt dec p).decH f) = hd := by
  obtain ⟨f, hf⟩ := hall x hd
  exact ⟨fun i _ => f i, hf⟩

omit [Fintype Fp] [Fintype Fq2] in
/-- Every header is the header of some wide challenges, if it is the header of some blocks. -/
theorem rustDecoder_hall
    (hall : ∀ x hd, ∃ f : Fin R.nh → Block, header x (R.decH f) = hd) (x : Stmt) (hd : Hd) :
    ∃ f : Fin (ℰ).nh → Fin k → Block, header x ((ℰ).decH f) = hd :=
  codedDecoder_hall R β k h₁ h₂ K₀ K₁ hq₀ hq₁ rustCnt (rustDec fq2) hall x hd

end Endpoint

/-! ## The numbers of squeezes at Recovery -/

/-- **The squeezes of the opening at Recovery.** With the caps `64`, the groups of the opening
have `55` squeezes in the first stage, `66` in the second and `140` in the third, and no group
has more than `64`: a wide challenge of `64` blocks is wide enough. A stage of the endpoint
also has one squeeze for each sample of the header and of the step list. -/
theorem recovery_squeezes (n : ℕ) :
    (stage₁ Geometry.recovery 64 64 n).sum = n + 55 ∧
      (stage₂ Geometry.recovery 64).sum = 66 ∧ (stage₃ Geometry.recovery 64 64).sum = 140 ∧
      ∀ g, groupWidth Geometry.recovery 64 64 g ≤ 64 := by
  refine ⟨?_, by decide, by decide, fun g => ?_⟩
  · have h : ((List.range (Geometry.recovery.lanes₀ + 1)).map
        (groupWidth Geometry.recovery 64 64)).sum = 55 := by decide
    rw [stage₁, List.sum_append, List.sum_replicate, h, smul_eq_mul, mul_one]
  · by_cases hg : g < 12
    · interval_cases g <;> decide
    · have e : groupWidth Geometry.recovery 64 64 g = 64 := by
        have h₀ : Geometry.recovery.lanes₀ = 4 := rfl
        have h₁ : Geometry.recovery.lanes₁ = 3 := rfl
        simp only [groupWidth, h₀, h₁]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [e]

end Recovery

end PQZcash.Hinoki.ZK
