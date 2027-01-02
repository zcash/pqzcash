module

public import PQZcash.Hinoki.ZK.PallasRecovery
public import PQZcash.Hinoki.ZK.RecoveryRomFull
public import PQZcash.Hinoki.ZK.RecoveryRomRust
public import PQZcash.Hinoki.ZK.RecoveryRomRustPass
public import PQZcash.Hinoki.ZK.Blake2sChainsBridge
public import PQZcash.Hinoki.ZK.RecoveryRomOpen
public import PQZcash.Hinoki.ZK.SaltSeedBlake2s
public import PQZcash.Hinoki.ZK.SimRun
public import PQZcash.Hinoki.ZK.RecoveryRom
public import PQZcash.Hinoki.ZK.Fp64Rows
public import PQZcash.Hinoki.ZK.ColumnSlices
public import PQZcash.Hinoki.ZK.RecoveryRomMini

@[expose] public section

/-!
# The numbers of squeezes at the miniature

`NovelCheckMini.nv_stages`: at the miniature `nvG 11` with the caps `4`, the rounds of the opening
squeeze `4, 5, 5, 3`, then `1, 4`, then `5, 3, 4` blocks of wide challenges of `8`.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace NovelCheckMini

open PQZcash.Fields LinearMap Module Fold Peel Level Disclosures LayoutS Schedule Checks
  Recovery CompactS RustDecoder NovelCoins GoodProb GoodCheck Novel BlockField
open scoped ENNReal

/-! ## The rounds and the loops of the miniature -/

/-- **The squeezes of the opening of the miniature.** After one squeeze for each sample of the
header and of the step list, the rounds of the first stage squeeze `4, 5, 5, 3` blocks, those
of the second `1, 4` and those of the third `5, 3, 4`, of wide challenges of `8` blocks. So
every round has shadow blocks, and every round of the opening but one squeezes more than one
block. -/
theorem nv_stages (n : ℕ) :
    stage₁ (nvG 11) 4 4 n = List.replicate n 1 ++ [4, 5, 5, 3] ∧
      stage₂ (nvG 11) 4 = [1, 4] ∧ stage₃ (nvG 11) 4 4 = [5, 3, 4] :=
  ⟨by rw [stage₁]; exact congrArg _ (by decide), by decide, by decide⟩

end NovelCheckMini

end PQZcash.Hinoki.ZK
