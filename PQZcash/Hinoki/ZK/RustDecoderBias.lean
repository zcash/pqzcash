module

public import PQZcash.Hinoki.ZK.RustDecoderLaw
public import PQZcash.Hinoki.ZK.Sampling

@[expose] public section

/-!
# The coins of the binary field of the decoder are uniform

`map_pallasOfBlocks_blk`: the reduction of the blocks `0` of two uniform wide challenges has the
law of the reduction of two uniform blocks. `rustDecoder_laws_f128`: a coin of the binary field
is exactly uniform. A Pallas coin of the Rust is the reduction of 64 uniform bytes
(`proof/reductions/sumcheck.rs:20-24`), so it is not uniform.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle
open scoped ENNReal

namespace RustDecoder

open PQZcash.Fields Schedule Recovery Sampling BlockField Disclosures

/-! ## The Pallas coins of the step list -/

section Close

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [DecidableEq Fq2]
  {HC : Type}

omit [Field Fq2] [DecidableEq Fq2] [DecidableEq Fp] in
/-- One Pallas coin of two wide challenges has the law of the Rust: 64 uniform bytes, read as a
little-endian integer and reduced. -/
theorem map_pallasOfBlocks_blk (k : ℕ) [NeZero k] :
    (uniform (Fin 2 → Fin k → Block)).map
        (fun cs => pallasOfBlocks (Fp := Fp) (blk (cs 0) 0) (blk (cs 1) 0)) =
      castLaw (2 ^ 512) Fp := by
  rw [show (fun cs : Fin 2 → Fin k → Block =>
        pallasOfBlocks (Fp := Fp) (blk (cs 0) 0) (blk (cs 1) 0)) =
      (fun bb : Block × Block => pallasOfBlocks (Fp := Fp) bb.1 bb.2) ∘
        finTwoArrowEquiv Block ∘ fun cs i => blk (cs i) 0 from rfl,
    ← PMF.map_comp, ← PMF.map_comp, map_uniform_pi_map _ (map_uniform_blk k 0),
    map_uniform_equiv, map_pallasOfBlocks]

variable {Stmt Hd : Type} {header : Stmt → HC → Hd} {G : Geometry}
  (R : HeaderReading Stmt HC Hd header G) (fq2 : Block → Fq2) (β : ℕ → F128) (k : ℕ)
  [NeZero k] (h₁ h₂ K₀ K₁ : ℕ) (hq₀ : G.queries₀ ≤ 2 ^ h₁) (hq₁ : G.queries₁ ≤ 2 ^ h₂)
  (p : Profile)

local notation "ℰ" => rustDecoder (Fp := Fp) R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ p

/-- **A Pallas challenge of the decoder of the Rust has the law of the Rust**: the reduction of
a uniform integer below `2 ^ 512`, the 64 bytes of its two samples. -/
theorem rustDecoder_laws_pallas_one :
    ((ℰ).laws.coin (.pallas 1)).map (fun s => s 0) = castLaw (2 ^ 512) Fp := by
  change ((uniform (Fin 2 → Fin k → Block)).map (fun cs (i : Fin 1) =>
    pallasOfBlocks (Fp := Fp) (blk (cs (pallasLo i)) 0) (blk (cs (pallasHi i)) 0))).map
      (fun s => s 0) = _
  rw [PMF.map_comp]
  exact map_pallasOfBlocks_blk k

omit [Fintype Fp] in
/-- **A coin of the binary field of the decoder of the Rust is exactly uniform.** -/
theorem rustDecoder_laws_f128 (n : ℕ) :
    (ℰ).laws.coin (.f128 n) = uniform (Fin n → F128) := by
  change (uniform (Fin n → Fin k → Block)).map (fun cs i => f128OfBlock (blk (cs i) 0)) = _
  refine map_uniform_pi_map (fun c : Fin k → Block => f128OfBlock (blk c 0)) ?_
  rw [show (fun c : Fin k → Block => f128OfBlock (blk c 0)) =
      f128OfBlock ∘ fun c => blk c 0 from rfl, ← PMF.map_comp, map_uniform_blk,
    map_f128OfBlock]

end Close

end RustDecoder

end PQZcash.Hinoki.ZK
