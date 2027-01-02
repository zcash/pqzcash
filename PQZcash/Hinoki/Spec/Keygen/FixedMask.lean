module

public import Std

@[expose] public section

/-!
# Fixed pad placement for the BEEP opening

Step 7 opens a linear claim on a masked message. The layout in `pcs/beep/fixed_mask.rs`
assigns each copied pad a home in the prefix and a range in the payload. Extending the
logical weights puts the sum over that range on the home, so its contribution cancels
the copies in characteristic two. Word ranges here exclude the upper bound.
-/

namespace PQZcash.Hinoki.Spec

/-- End of the occupied prefix after rounding the active payload up to a final-fold block. -/
def messageEnd (active block : Nat) : Nat :=
  3072 + ((active + block - 1) / block) * block

/-- End of the region in which a pad is copied into sixteen consecutive words. -/
def laneEnd (active block : Nat) : Nat :=
  max 3072 (min (messageEnd active block) (88 * block))

def lanePads (active block : Nat) : Nat := (laneEnd active block - 3072) / 16

def copiedPads (active block : Nat) : Nat :=
  lanePads active block + (messageEnd active block - laneEnd active block) / block

/-- Number of independent random words retained from the 3,072 draws. -/
def pads (active block : Nat) : Nat := 1280 + 112 + copiedPads active block

/-- The `Layout::fits` guard, including nonzero `final_lanes`. -/
def fits (active block words : Nat) : Bool :=
  0 < block && block % 16 == 0 && 3072 % block == 0 &&
    messageEnd active block ≤ words && copiedPads active block ≤ 1680

/-- Physical prefix word holding the pad copied to the group at zero-based index `i`. -/
def home (i : Nat) : Nat := 1280 + (i / 15) * 16 + i % 15

/-- The common boundary at the end of a group and the beginning of its successor. -/
def groupStart (active block i : Nat) : Nat :=
  if i < lanePads active block then 3072 + i * 16
  else laneEnd active block + (i - lanePads active block) * block

def groupAt (active block i : Nat) : Nat × Nat × Nat :=
  (home i, groupStart active block i, groupStart active block (i + 1))

/-- Ordered triples of the home, the first copy, and the exclusive end of the copies. -/
def groups (active block : Nat) : List (Nat × Nat × Nat) :=
  (List.range (copiedPads active block)).map (groupAt active block)

@[simp] theorem groups_length (active block : Nat) :
    (groups active block).length = copiedPads active block := by simp [groups]

theorem groupAt_mem {active block i : Nat} (hi : i < copiedPads active block) :
    groupAt active block i ∈ groups active block := by
  exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩

theorem mem_groups {active block : Nat} {g : Nat × Nat × Nat} :
    g ∈ groups active block ↔ ∃ i < copiedPads active block, groupAt active block i = g := by
  simp [groups]

theorem home_injective {i j : Nat} (h : home i = home j) : i = j := by
  unfold home at h
  omega

theorem home_bounds {i : Nat} (hi : i < 1680) :
    1280 ≤ home i ∧ home i < 3072 ∧ home i % 16 < 15 := by
  unfold home
  omega

/-- The two final-fold block widths selected by the compact BEEP key policy. -/
def SupportedBlock (block : Nat) : Prop := block = 128 ∨ block = 256

private theorem laneEnd_eq {active block : Nat} (hb : SupportedBlock block) :
    laneEnd active block = 3072 + lanePads active block * 16 := by
  rcases hb with rfl | rfl <;> unfold lanePads laneEnd messageEnd <;> omega

@[simp] theorem groupStart_zero {active block : Nat} (hb : SupportedBlock block) :
    groupStart active block 0 = 3072 := by
  have h := laneEnd_eq (active := active) hb
  unfold groupStart
  split <;> simp_all

theorem groupStart_last {active block : Nat} (hb : SupportedBlock block) :
    groupStart active block (copiedPads active block) = messageEnd active block := by
  rcases hb with rfl | rfl <;> unfold groupStart copiedPads lanePads laneEnd messageEnd <;>
    split <;> omega

theorem group_width {active block i : Nat} (hb : SupportedBlock block) :
    groupStart active block (i + 1) = groupStart active block i +
      (if i < lanePads active block then 16 else block) := by
  have h := laneEnd_eq (active := active) hb
  rcases hb with rfl | rfl <;> unfold groupStart <;> split <;> split <;> omega

theorem groupStart_strict {active block i j : Nat} (hb : SupportedBlock block) (hij : i < j) :
    groupStart active block i < groupStart active block j := by
  have h := laneEnd_eq (active := active) hb
  rcases hb with rfl | rfl <;> unfold groupStart <;> split <;> split <;> omega

theorem groupStart_mono {active block i j : Nat} (hb : SupportedBlock block) (hij : i ≤ j) :
    groupStart active block i ≤ groupStart active block j := by
  rcases Nat.eq_or_lt_of_le hij with rfl | h
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (groupStart_strict hb h)

/-- Distinct enumerated homes have non-overlapping copy ranges. -/
theorem copy_ranges_disjoint {active block i j : Nat} (hb : SupportedBlock block) (hij : i < j) :
    groupStart active block (i + 1) ≤ groupStart active block j :=
  groupStart_mono hb hij

/-- The ordered copy ranges cover all rounded payload words, including the alignment padding. -/
theorem copy_ranges_cover {active block w : Nat} (hb : SupportedBlock block) :
    (∃ i < copiedPads active block,
      groupStart active block i ≤ w ∧ w < groupStart active block (i + 1)) ↔
      3072 ≤ w ∧ w < messageEnd active block := by
  have aux (n : Nat) : (∃ i < n,
      groupStart active block i ≤ w ∧ w < groupStart active block (i + 1)) ↔
      groupStart active block 0 ≤ w ∧ w < groupStart active block n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hs := groupStart_strict (active := active) (i := n) (j := n+1) hb (by omega)
      constructor
      · rintro ⟨i, hi, hleft, hright⟩
        by_cases h : i < n
        · have p := ih.mp ⟨i, h, hleft, hright⟩
          omega
        · have he : i = n := by omega
          subst i
          exact ⟨Nat.le_trans (groupStart_mono hb (Nat.zero_le n)) hleft, hright⟩
      · rintro ⟨hleft, hright⟩
        by_cases h : w < groupStart active block n
        · obtain ⟨i, hi, h₁, h₂⟩ := ih.mpr ⟨hleft, h⟩
          exact ⟨i, by omega, h₁, h₂⟩
        · exact ⟨n, by omega, by omega, hright⟩
  simpa [groupStart_zero hb, groupStart_last hb] using aux (copiedPads active block)

/-- Number the retained draws densely, starting with the reserve, followed by the 112
independent end-of-group pads, then the copied pads. The value is a physical draw index. -/
def entropyWord (i : Nat) : Nat :=
  if i < 1280 then i
  else if i < 1392 then 1280 + (i - 1280) * 16 + 15
  else home (i - 1392)

def liveEntropyWords (active block : Nat) : List Nat :=
  (List.range (pads active block)).map entropyWord

/-- Recover the dense index of a random draw that survives the Rust zero fill. -/
def entropyIndex (active block word : Nat) : Option Nat :=
  if word < 1280 then some word
  else if word < 3072 then
    let g := (word - 1280) / 16
    let slot := (word - 1280) % 16
    if slot = 15 then some (1280 + g)
    else if g * 15 + slot < copiedPads active block then some (1392 + g * 15 + slot)
    else none
  else none

theorem entropyIndex_entropyWord {active block i : Nat} (hcap : copiedPads active block ≤ 1680)
    (hi : i < pads active block) :
    entropyIndex active block (entropyWord i) = some i := by
  unfold pads at hi
  unfold entropyWord
  split
  · rename_i h
    simp [entropyIndex, h]
  · split
    · unfold entropyIndex
      split
      · omega
      · split
        · dsimp only
          split
          · exact congrArg some (by omega)
          · omega
        · omega
    · unfold entropyIndex home
      split
      · omega
      · split
        · dsimp only
          split
          · omega
          · split
            · exact congrArg some (by omega)
            · omega
        · omega

theorem entropyWord_injective {active block i j : Nat} (hcap : copiedPads active block ≤ 1680)
    (hi : i < pads active block) (hj : j < pads active block) (he : entropyWord i = entropyWord j) :
    i = j := by
  have h := entropyIndex_entropyWord hcap hi
  rw [he, entropyIndex_entropyWord hcap hj] at h
  exact Option.some.inj h.symm

theorem entropyWord_of_index {active block w i : Nat} (h : entropyIndex active block w = some i) :
    i < pads active block ∧ entropyWord i = w := by
  unfold entropyIndex at h
  split at h
  · simp only [Option.some.injEq] at h
    subst i
    simp_all [pads, entropyWord]
    omega
  · split at h
    · dsimp only at h
      split at h
      · simp only [Option.some.injEq] at h
        subst i
        unfold pads entropyWord
        split <;> first | omega | split <;> omega
      · split at h
        · simp only [Option.some.injEq] at h
          subst i
          unfold pads entropyWord home
          split <;> first | omega | split <;> omega
        · exact nomatch h
    · exact nomatch h

@[simp] theorem liveEntropyWords_length (active block : Nat) :
    (liveEntropyWords active block).length = pads active block := by simp [liveEntropyWords]

theorem mem_liveEntropyWords {active block w : Nat} (hcap : copiedPads active block ≤ 1680) :
    w ∈ liveEntropyWords active block ↔ ∃ i, entropyIndex active block w = some i := by
  simp only [liveEntropyWords, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, entropyIndex_entropyWord hcap hi⟩
  · rintro ⟨i, h⟩
    exact ⟨i, entropyWord_of_index h⟩


theorem liveEntropyWords_nodup {active block : Nat} (hcap : copiedPads active block ≤ 1680) :
    (liveEntropyWords active block).Nodup := by
  apply List.nodup_iff_eq_of_getElem_eq.mpr
  intro i j hi hj he
  simp [liveEntropyWords] at hi hj he
  exact entropyWord_injective hcap hi hj he

theorem entropyIndex_home {active block i : Nat} (hcap : copiedPads active block ≤ 1680)
    (hi : i < copiedPads active block) : entropyIndex active block (home i) = some (1392 + i) := by
  have h := entropyIndex_entropyWord (i := 1392 + i) hcap (by unfold pads; omega)
  have e : entropyWord (1392 + i) = home i := by
    rw [entropyWord, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact congrArg home (by omega)
  rwa [e] at h

/-- Inverse lookup for the copy ranges. -/
def copyIndex (active block w : Nat) : Option Nat :=
  if 3072 ≤ w ∧ w < messageEnd active block then
    if w < laneEnd active block then some ((w - 3072) / 16)
    else some (lanePads active block + (w - laneEnd active block) / block)
  else none

theorem copyIndex_of_group {active block i w : Nat} (hb : SupportedBlock block)
    (hi : i < copiedPads active block)
    (hlo : groupStart active block i ≤ w) (hhi : w < groupStart active block (i + 1)) :
    copyIndex active block w = some i := by
  have hw := (copy_ranges_cover hb).mp ⟨i, hi, hlo, hhi⟩
  have width := group_width (i := i) (active := active) hb
  have h := laneEnd_eq (active := active) hb
  simp only [copyIndex, ite_eq_left hw]
  unfold groupStart at hlo
  rw [width] at hhi
  unfold groupStart at hhi
  by_cases hlt : i < lanePads active block
  · simp only [ite_eq_left hlt] at hlo hhi
    rw [ite_eq_left (by omega)]
    exact congrArg some (by omega)
  · simp only [ite_eq_right hlt] at hlo hhi
    rw [ite_eq_right (by omega)]
    apply congrArg some
    rcases hb with rfl | rfl <;> omega

/-- Right-align a logical data or weight vector in the occupied blocks and extend it by zero. -/
def payloadWord {α : Type} (zero : α) (logical : Nat → α) (active block w : Nat) : α :=
  let stop := messageEnd active block
  if stop - active ≤ w ∧ w < stop then logical (w - (stop - active)) else zero

theorem payload_start_ge {active block : Nat} (hb : SupportedBlock block) :
    3072 ≤ messageEnd active block - active := by
  rcases hb with rfl | rfl <;> unfold messageEnd <;> omega

/-- The initialized prefix is the surviving raw draw or zero. In the rounded payload each
group adds the draw at its home, including on words below the first logical data word. -/
def maskedWord {α : Type} (zero : α) (add : α → α → α) (raw logical : Nat → α)
    (active block w : Nat) : α :=
  if w < 3072 then
    if (entropyIndex active block w).isSome then raw w else zero
  else
    match copyIndex active block w with
    | some i => add (payloadWord zero logical active block w) (raw (home i))
    | none => zero

theorem maskedWord_live {α : Type} (zero : α) (add : α → α → α) (raw logical : Nat → α)
    {active block i : Nat} (hcap : copiedPads active block ≤ 1680) (hi : i < pads active block) :
    maskedWord zero add raw logical active block (entropyWord i) = raw (entropyWord i) := by
  have h := entropyIndex_entropyWord hcap hi
  have hw : entropyWord i < 3072 := by
    unfold pads at hi
    unfold entropyWord
    split
    · omega
    · split
      · omega
      · apply (home_bounds (i := i - 1392) (by omega)).2.1
  simp [maskedWord, hw, h]

theorem maskedWord_of_group {α : Type} (zero : α) (add : α → α → α) (raw logical : Nat → α)
    {active block i w : Nat} (hb : SupportedBlock block) (hi : i < copiedPads active block)
    (hlo : groupStart active block i ≤ w) (hhi : w < groupStart active block (i + 1)) :
    maskedWord zero add raw logical active block w =
      add (payloadWord zero logical active block w) (raw (home i)) := by
  have h := (copy_ranges_cover hb).mp ⟨i, hi, hlo, hhi⟩
  simp [maskedWord, Nat.not_lt.mpr h.1, copyIndex_of_group hb hi hlo hhi]

/-- Sum the extended logical weights across the copy range, using the Rust left-fold order. -/
def groupWeight {α : Type} (zero : α) (add : α → α → α) (logical : Nat → α)
    (active block i : Nat) : α :=
  let lo := groupStart active block i
  let hi := groupStart active block (i + 1)
  (List.range' lo (hi - lo)).foldl
    (fun acc w => add acc (payloadWord zero logical active block w)) zero

/-- Pointwise result of `Layout::extend_weights` on a fitting layout. -/
def physicalWeight {α : Type} (zero : α) (add : α → α → α) (logical : Nat → α)
    (active block w : Nat) : α :=
  if w < 3072 then
    match entropyIndex active block w with
    | some j => if 1392 ≤ j then groupWeight zero add logical active block (j - 1392) else zero
    | none => zero
  else payloadWord zero logical active block w

theorem physicalWeight_home {α : Type} (zero : α) (add : α → α → α) (logical : Nat → α)
    {active block i : Nat} (hcap : copiedPads active block ≤ 1680) (hi : i < copiedPads active block) :
    physicalWeight zero add logical active block (home i) = groupWeight zero add logical active block i := by
  have hw := (home_bounds (Nat.lt_of_lt_of_le hi hcap)).2.1
  simp [physicalWeight, hw, entropyIndex_home hcap hi]

theorem physicalWeight_of_group {α : Type} (zero : α) (add : α → α → α) (logical : Nat → α)
    {active block i w : Nat} (hb : SupportedBlock block) (hi : i < copiedPads active block)
    (hlo : groupStart active block i ≤ w) (hhi : w < groupStart active block (i + 1)) :
    physicalWeight zero add logical active block w = payloadWord zero logical active block w := by
  have h := (copy_ranges_cover hb).mp ⟨i, hi, hlo, hhi⟩
  simp [physicalWeight, Nat.not_lt.mpr h.1]

end PQZcash.Hinoki.Spec
