module

public import PQZcash.Hinoki.Beep.Mask

@[expose] public section

/-!
# Fixed pad placement in S1

The first 1,280 words and the last word in each group of sixteen are
independent pads. The other slots in the 3,072-word prefix are homes.
The grouping of the copies changes at final-fold block 88. Both extension
and extraction use the same list of positions and homes.
-/

namespace PQZcash.Hinoki.Common

open Beep PQZcash.Fields

def pads : ℕ := 3072

def lanes (p : Policy) : ℕ := 2 ^ (p.first.lanesLog + p.second.lanesLog)

def occupied (p : Policy) : ℕ := pads + nextMultiple p.dataWords (lanes p)

def maskLayout (p : Policy) : Mask.Layout :=
  ⟨p.dataWords, occupied p, lanes p, pads⟩

namespace Fixed

def laneEnd (p : Policy) : ℕ := max pads (min (occupied p) (88 * lanes p))

def copied (p : Policy) : ℕ :=
  (laneEnd p - pads) / 16 + (occupied p - laneEnd p) / lanes p

def padCount (p : Policy) : ℕ := 1280 + 112 + copied p

def Fits (p : Policy) : Prop :=
  lanes p % 16 = 0 ∧ pads % lanes p = 0 ∧ occupied p ≤ 2 ^ p.packedLog ∧ copied p ≤ 112 * 15

instance (p : Policy) : Decidable (Fits p) := by unfold Fits; infer_instance

def home (i : ℕ) : ℕ := 1280 + (i / 15) * 16 + i % 15

theorem home_bounds {i : ℕ} (hi : i < 112 * 15) :
    1280 ≤ home i ∧ home i < pads ∧ home i % 16 ≠ 15 := by
  unfold home pads
  omega

/-- Indices are relative to the end of the reserved prefix. -/
def group (p : Policy) (i : ℕ) : ℕ :=
  let n := laneEnd p - pads
  if i < n then i / 16 else n / 16 + (i - n) / lanes p

theorem home_injective : Function.Injective home := by
  intro i j h
  unfold home at h
  omega

theorem group_lt_copied {p : Policy} (fit : Fits p) {i : ℕ} (hi : i < occupied p - pads) :
    group p i < copied p := by
  have hp : lanes p ∣ pads := Nat.dvd_of_mod_eq_zero fit.2.1
  have he : lanes p ∣ occupied p :=
    Nat.dvd_add hp (Nat.dvd_mul_left _ _)
  have hl : lanes p ∣ laneEnd p := by
    unfold laneEnd
    rcases max_choice pads (min (occupied p) (88 * lanes p)) with h | h <;> rw [h]
    · exact hp
    rcases min_choice (occupied p) (88 * lanes p) with h | h <;> rw [h]
    · exact he
    · exact Nat.dvd_mul_left _ _
  have ha := Nat.mod_eq_zero_of_dvd
    (dvd_trans (Nat.dvd_of_mod_eq_zero fit.1) (Nat.dvd_sub hl hp))
  have hb := Nat.mul_div_cancel' (Nat.dvd_sub he hl)
  unfold group copied
  dsimp only
  split
  · exact lt_of_lt_of_le (by omega : i / 16 < (laneEnd p - pads) / 16) (Nat.le_add_right _ _)
  · apply Nat.add_lt_add_left
    rw [Nat.div_lt_iff_lt_mul (show 0 < lanes p by unfold lanes; positivity), Nat.mul_comm, hb]
    omega

/-- Every copy uses an available home, including the padding before unaligned data. -/
theorem group_home {p : Policy} (fit : Fits p) {i : ℕ} (hi : i < occupied p - pads) :
    1280 ≤ home (group p i) ∧ home (group p i) < pads ∧ home (group p i) % 16 ≠ 15 :=
  home_bounds ((group_lt_copied fit hi).trans_le fit.2.2.2)

def copies (p : Policy) : List Mask.Mix :=
  (List.range (occupied p - pads)).map fun i => ⟨pads + i, home (group p i), 1⟩

def unmasked (p : Policy) (message : List F128) : List F128 :=
  (List.range p.dataWords).map
    (Mask.unmask (maskLayout p) (copies p) (message.take (occupied p)))

end Fixed

end PQZcash.Hinoki.Common
