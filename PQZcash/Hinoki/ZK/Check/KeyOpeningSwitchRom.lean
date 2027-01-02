module

public import PQZcash.Hinoki.ZK.KeyOpeningSwitchRom
public import PQZcash.Hinoki.ZK.Check.KeyOpeningRomComplete

@[expose] public section

/-!
# `KeyOpeningSwitchRom.lean` for the check of a `PublicCheck`

The statements of completeness of `KeyOpeningSwitchRom.lean` that bound the test, for the check of
a `PublicCheck` (`RecoveryRom.lean`): `Decoder.goodChk` is in place of `Decoder.good`, and a bound
`CheckFailsRare` on the test (`Check/GoodProbAssembled.lean`) is a hypothesis where the originals
use the bounds proved for the pruned check. Each docstring names its original. None of these is a
hiding statement. The other statements of `KeyOpeningSwitchRom.lean` are stated there for every
`PublicCheck`.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder
  GoodProb Prune PositionsLoop

open scoped ENNReal

section KeySwitchAttempt

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt HC Hd : Type} {header : Stmt → HC → Hd}
  (R : HeaderReading Stmt HC Hd header Geometry.keySwitch) (fq2 : Block → Fq2) (Why : Type)
  {p : Profile} {P : Compiled p Fp Fq2 Stmt Hd (Fin Geometry.keySwitch.pins → F128)}
  (D : LayoutS.DataLayout keySwitchS (DataIdx p P.witnessWords))

variable [chk : PublicCheck keySwitchS]

/-- **One attempt at the key switch with the check of a `PublicCheck` fails with probability at most
`pS + keySwitchAttemptRest p`**, from a bound on the test: `hrare` is `CheckFailsRare` with `pS`
plus the terms of the field coins. It is `keySwitch_attempt_fail_struct_prob_le` with `hrare` in
place of the bound proved there for the pruned check. This is completeness of the retry policy, not
hiding. -/
theorem keySwitch_attempt_fail_chk_prob_le (x : Stmt)
    (hz : (uniform (Fin R.nh → Block)).map (fun f => R.z (header x (R.decH f))) =
      uniform (Fin Geometry.keySwitch.pins → F128)) {pS : ℝ≥0∞}
    (hrare : CheckFailsRare D Novel.beta128 (2 ^ 13) (2 ^ 13) keySwitch_queries₀_le
      keySwitch_queries₁_le ⟨0, by decide⟩ ⟨1, by decide⟩
      (pS + (57 / 2 ^ 128 + (30 * 6784 / 2 ^ 128 + 17957 / 2 ^ 128)))) (q : ℕ)
    [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256) :
    romFailProbChk (P := P)
        (rustDecoder (Fp := Fp) R fq2 Novel.beta128 128 13 13 128 128 keySwitch_queries₀_le
          keySwitch_queries₁_le p)
        Why D keySwitchPiv x ≤ pS + keySwitchAttemptRest p := by
  have h := key_attempt_fail_chk_prob_le (Why := Why) R fq2 128 13 13 128 128 keySwitch_queries₀_le
    keySwitch_queries₁_le D (⟨0, by decide⟩ : Fin keySwitchS.cubeBlocks) rfl (by decide)
    ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) x hz (keySwitch_squeezes 0).2.2.2 (by norm_num)
    (by norm_num) capBound_keySwitch₀ capBound_keySwitch₁
    (ε := pS + (57 / 2 ^ 128 + (30 * 6784 / 2 ^ 128 + 17957 / 2 ^ 128)))
    hrare q hK hlo hhi
  simp only [keySwitch_pairCount, keySwitch_headerCount, keySwitch_h0ExtraCount, Nat.cast_add,
    Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h
  exact h.trans_eq (attempt_terms_comm _ _ _ _ _ _ _)

end KeySwitchAttempt

end Recovery

end PQZcash.Hinoki.ZK
