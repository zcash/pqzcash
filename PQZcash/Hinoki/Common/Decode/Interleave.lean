module

public import PQZcash.Hinoki.Common.Decode.Lane

@[expose] public section

/-!
# Decode interleaved rows without enumerating all lane combinations

After every lane, retain only distinct prefixes with enough *common*
agreeing positions. Johnson's list bound applies even to these shorter
rows. With list bound L, each join considers at most (L + 1) * L pairs,
including the initial join with the empty prefix.
-/

namespace PQZcash.Hinoki.Common.Decode

open PQZcash.Fields PQZcash.Coding Beep Beep.Analysis

abbrev Message := List F128

variable (s : Setting)

def pack (K : ℕ) (c : ℕ → ℕ → F128) : Message :=
  (List.range (2 ^ s.rank * K)).map fun i => c (i % K) (i / K)

theorem entry_pack (K : ℕ) (c : ℕ → ℕ → F128) {j l : ℕ}
    (hj : j < 2 ^ s.rank) (hl : l < K) :
    (pack s K c).getD (j * K + l) 0 = c l j := by
  have h : j * K + l < 2 ^ s.rank * K :=
    (Nat.add_lt_add_left hl _).trans_le (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj)
  rw [pack, List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map, List.getElem_range,
    Nat.mul_comm j, Nat.mul_add_mod, Nat.mod_eq_of_lt hl, Nat.mul_add_div (by omega),
    Nat.div_eq_of_lt hl, Nat.add_zero]

theorem enc_pack (K : ℕ) (c : ℕ → ℕ → F128) (x : Fin s.code.positions) {l : ℕ} (hl : l < K) :
    s.enc K (pack s K c) x l = s.lane (c l) x := by
  simp only [Setting.enc, Setting.encFn, hl, ↓reduceIte, Setting.lane_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [entry_pack s K c j.isLt hl]

def keep (K : ℕ) (u : s.Word) (ws : List Message) : List Message :=
  (ws.filter (s.nearTest K u)).dedup

theorem mem_keep (K : ℕ) (u : s.Word) (ws : List Message) (w : Message) :
    w ∈ keep s K u ws ↔ w ∈ ws ∧ s.Near K u w := by
  rw [keep, List.mem_dedup, List.mem_filter, Setting.nearTest_iff]

theorem length_keep (h : s.Valid) (K : ℕ) (u : s.Word) (ws : List Message) :
    (keep s K u ws).length ≤ s.bound := by
  let l := keep s K u ws
  have sub : (l.toFinset : Set Message) ⊆ s.list K u := by
    intro w hw
    exact ((mem_keep s K u ws w).mp (List.mem_toFinset.mp hw)).2
  have le := (Set.encard_le_encard sub).trans (h.encard_list_le K u)
  rw [Set.encard_coe_eq_coe_finsetCard, List.toFinset_card_of_nodup
    (show l.Nodup from List.nodup_dedup _)] at le
  exact_mod_cast le

def column (u : s.Word) (l : ℕ) : List Message :=
  let bs := basis s
  keep s 1 (fun i _ => u i l)
    ((decode s fun i => u i l).map (coefficients bs (2 ^ s.rank)))

def join (K : ℕ) (left right : Message) : Message :=
  pack s (K + 1) fun l j => if l < K then left.getD (j * K + l) 0 else right.getD j 0

def prefixes (u : s.Word) : ℕ → List Message
  | 0 => [[]]
  | K + 1 =>
    let right := column s u K
    let left := prefixes u K
    keep s (K + 1) u (left.flatMap fun w => right.map (join s K w))

theorem length_prefixes (h : s.Valid) (u : s.Word) (K : ℕ) :
    (prefixes s u K).length ≤ s.bound + 1 := by
  cases K with
  | zero => simp [prefixes]
  | succ K =>
    rw [prefixes]
    exact (length_keep s h _ _ _).trans (Nat.le_succ _)

private theorem joined (K : ℕ) (c : ℕ → ℕ → F128) :
    join s K (pack s K c) ((List.range (2 ^ s.rank)).map (c K)) = pack s (K+1) c := by
  unfold join pack
  refine List.map_congr_left fun i hi => ?_
  have hl := Nat.mod_lt i (Nat.succ_pos K)
  have hj := (Nat.div_lt_iff_lt_mul (Nat.succ_pos K)).mpr (List.mem_range.mp hi)
  dsimp only
  split
  · next lt => exact entry_pack s K c hj lt
  · next ge =>
    rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getElem_range,
      show i % (K+1) = K from Nat.le_antisymm (Nat.lt_succ_iff.mp hl) (le_of_not_gt ge)]

variable {s} {u : s.Word} {K : ℕ}

private theorem prefix_complete (h : s.Valid) (hk : 1 < 2 ^ s.rank)
    (c : ℕ → ℕ → F128) (S : Finset (Fin s.code.positions)) (hs : s.agreement ≤ S.card)
    (ok : ∀ i ∈ S, ∀ l < K, s.lane (c l) i = u i l) :
    pack s K c ∈ prefixes s u K := by
  induction K with
  | zero => simp [pack, prefixes]
  | succ K ih =>
    have left := ih fun i hi l hl => ok i hi l (by omega)
    have last := fun i hi => ok i hi K (Nat.lt_succ_self K)
    have right : (List.range (2 ^ s.rank)).map (c K) ∈ column s u K := by
      obtain ⟨p, hp, eq⟩ := lane_complete h hk (u := fun i => u i K) (a := c K) ⟨S, hs, last⟩
      refine (mem_keep s _ _ _ _).mpr ⟨List.mem_map.mpr ⟨p, hp, eq⟩, by simp, S, hs, ?_⟩
      intro i hi l hl
      obtain rfl : l = 0 := by omega
      rw [s.enc_one_eq_dot (by simp), ← s.lane_eq_dot (c K) i]
      exact last i hi
    rw [prefixes, mem_keep]
    refine ⟨List.mem_flatMap.mpr ⟨_, left, List.mem_map.mpr ⟨_, right, joined s K c⟩⟩,
      by simp [pack], S, hs, ?_⟩
    exact fun i hi l hl => (enc_pack s _ c i hl).trans (ok i hi l hl)

theorem complete (h : s.Valid) (hk : 1 < 2 ^ s.rank) {w : Message}
    (near : s.Near K u w) : w ∈ prefixes s u K := by
  obtain ⟨len, S, hs, ok⟩ := near
  let c := fun l j => w.getD (j * K + l) 0
  have eq : pack s K c = w := by
    unfold pack c
    simp only [Nat.div_add_mod', ← len, Setting.map_getD_range]
  rw [← eq]
  apply prefix_complete h hk c S hs
  intro i hi l hl
  have e := ok i hi l hl
  simpa only [Setting.enc, Setting.encFn, hl, ↓reduceIte] using e

end PQZcash.Hinoki.Common.Decode
