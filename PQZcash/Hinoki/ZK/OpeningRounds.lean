module

public import PQZcash.Hinoki.ZK.CompactS
public import PQZcash.Hinoki.ZK.LevelRounds

@[expose] public section

/-!
# The later rows of the opening, message by message

`Disclosures.laterRowsC` lists what the opening discloses after the pins, as a function of the
whole record `Disclosures.Coins`. The prover of `prove_or_verify` sends these rows in messages,
and the verifier draws coins between the messages. This file splits the list into the messages
and proves that each message reads only the coins drawn before it.

## The messages

The verifier's coins come in `G.lanes₀ + G.lanes₁ + 5` groups. A group holds the coins that
`prove_or_verify` draws between two messages of the prover (`pcs/beep/mod.rs`, by line). Message
`s` is sent after the groups `0, …, s - 1`.

* Group `0`: `pinScale`, `pinCoeff` (773) and the DEEP points of fold `0` of level 0 (790).
  Message `1` is the rows of fold `0` (809-831).
* Group `k + 1`, for `k < lanes₀`: `x₀ k` (833), `scale₀ k`, `coeff₀ k` (852), and the DEEP
  points of fold `k + 1` if there is one (790). Message `k + 2` is the rows of fold `k + 1`.
  After the last fold the prover sends the root of the second tree (882): message
  `lanes₀ + 1` is empty here.
* Group `lanes₀ + 1`: `switchPin` (883-886). Message `lanes₀ + 2` is `switchRows` (887-890).
* Group `lanes₀ + 2`: `column₀` (909). Message `lanes₀ + 3` is `openColumns₀C` (917-924).
* Group `lanes₀ + 3`: `switchScale`, `switchCoeff`, `columnCoeff` (954) and the DEEP points of
  fold `0` of level 1 (790). Message `lanes₀ + 4` is the rows of fold `0` of level 1.
* Group `lanes₀ + 4 + k`, for `k < lanes₁`: `level₁.x k` (833), `scale k`, `coeff k` (852), and
  the DEEP points of fold `k + 1` (790). The message after it is the rows of fold `k + 1`, or
  `finalRows` (871-877) after the last fold.
* Group `lanes₀ + lanes₁ + 4`: `column₁` (909). The last message is `openColumns₁C` (913-924).

A group may hold several field elements. The implementation draws each with its own hash, so
a group is a run of hashes with no message of the prover between them. The groups
`0, …, lanes₀` are drawn before the second commitment and the others after it. The work nonces
are not in this model.

## Results

* `laterRowsC_eq_flatMap`: `laterRowsC κ ℓ'` is the concatenation of the messages `stage κ ℓ' s`
  for `s = 0, …, lanes₀ + lanes₁ + 5`.
* `stage_congr`: message `s` is the same for two coin records that agree on the groups before
  `s` (`Coins.AgreeBefore`).
* `assemble`, `assemble_agreeBefore`: a coin record read group by group, and its agreement.
* `slice_flatMap`: a message is a slice of the list of all values, at public offsets.
-/

namespace PQZcash.Hinoki.ZK.Disclosures

open LinearMap Module Fold Peel Level

/-- The number of groups of coins of an opening. -/
def Geometry.groups (G : Geometry) : ℕ := G.lanes₀ + G.lanes₁ + 5

variable {B : Type*} [Field B] {G : Geometry}

/-- The coin record whose group `i` is read from `κs i`. The binding points are given: they
are fixed before the pins. Each `κs i` is a whole record, of which only the fields of group `i`
are read. -/
def assemble (pinDir : Fin G.pins → Fin G.lanes₀ → B)
    (pinMid : Fin G.pins → Point B (Final B G) G.lanes₁) (κs : ℕ → Coins B G) : Coins B G where
  pinScale := (κs 0).pinScale
  pinCoeff := (κs 0).pinCoeff
  pinDir := pinDir
  pinMid := pinMid
  x₀ := fun k => (κs (k + 1)).x₀ k
  scale₀ := fun k => (κs (k + 1)).scale₀ k
  coeff₀ := fun k => (κs (k + 1)).coeff₀ k
  dir₀ := fun k => (κs k).dir₀ k
  mid₀ := fun k => (κs k).mid₀ k
  switchScale := (κs (G.lanes₀ + 3)).switchScale
  switchCoeff := (κs (G.lanes₀ + 3)).switchCoeff
  switchPin := (κs (G.lanes₀ + 1)).switchPin
  columnCoeff := (κs (G.lanes₀ + 3)).columnCoeff
  column₀ := (κs (G.lanes₀ + 2)).column₀
  level₁ :=
    { x := fun k => (κs (G.lanes₀ + 4 + k)).level₁.x k
      scale := fun k => (κs (G.lanes₀ + 4 + k)).level₁.scale k
      coeff := fun k => (κs (G.lanes₀ + 4 + k)).level₁.coeff k
      dir := fun k => (κs (G.lanes₀ + 3 + k)).level₁.dir k
      base := fun k => (κs (G.lanes₀ + 3 + k)).level₁.base k }
  column₁ := (κs (G.lanes₀ + G.lanes₁ + 4)).column₁

/-- Two coin records agree on the groups before `s`, and on the binding points. -/
structure Coins.AgreeBefore (κ κ' : Coins B G) (s : ℕ) : Prop where
  pinDir : κ.pinDir = κ'.pinDir
  pinMid : κ.pinMid = κ'.pinMid
  pin : 0 < s → κ.pinScale = κ'.pinScale ∧ κ.pinCoeff = κ'.pinCoeff
  fold₀ : ∀ k : Fin G.lanes₀, (k : ℕ) + 1 < s →
    κ.x₀ k = κ'.x₀ k ∧ κ.scale₀ k = κ'.scale₀ k ∧ κ.coeff₀ k = κ'.coeff₀ k
  deep₀ : ∀ k : Fin G.lanes₀, (k : ℕ) < s → κ.dir₀ k = κ'.dir₀ k ∧ κ.mid₀ k = κ'.mid₀ k
  switchPin : G.lanes₀ + 1 < s → κ.switchPin = κ'.switchPin
  column₀ : G.lanes₀ + 2 < s → κ.column₀ = κ'.column₀
  switch : G.lanes₀ + 3 < s → κ.switchScale = κ'.switchScale ∧
    κ.switchCoeff = κ'.switchCoeff ∧ κ.columnCoeff = κ'.columnCoeff
  fold₁ : ∀ k : Fin G.lanes₁, G.lanes₀ + 4 + (k : ℕ) < s → κ.level₁.x k = κ'.level₁.x k ∧
    κ.level₁.scale k = κ'.level₁.scale k ∧ κ.level₁.coeff k = κ'.level₁.coeff k
  deep₁ : ∀ k : Fin G.lanes₁, G.lanes₀ + 3 + (k : ℕ) < s →
    κ.level₁.dir k = κ'.level₁.dir k ∧ κ.level₁.base k = κ'.level₁.base k
  column₁ : G.lanes₀ + G.lanes₁ + 4 < s → κ.column₁ = κ'.column₁

/-- Records assembled from groups that agree before `s` agree before `s`. -/
theorem assemble_agreeBefore (pinDir : Fin G.pins → Fin G.lanes₀ → B)
    (pinMid : Fin G.pins → Point B (Final B G) G.lanes₁) {κs κs' : ℕ → Coins B G} {s : ℕ}
    (h : ∀ i < s, κs i = κs' i) :
    (assemble pinDir pinMid κs).AgreeBefore (assemble pinDir pinMid κs') s where
  pinDir := rfl
  pinMid := rfl
  pin hs := by
    change (κs 0).pinScale = (κs' 0).pinScale ∧ (κs 0).pinCoeff = (κs' 0).pinCoeff
    rw [h 0 hs]
    exact ⟨rfl, rfl⟩
  fold₀ k hk := by
    change (κs (k + 1)).x₀ k = (κs' (k + 1)).x₀ k ∧ (κs (k + 1)).scale₀ k = (κs' (k + 1)).scale₀ k ∧
      (κs (k + 1)).coeff₀ k = (κs' (k + 1)).coeff₀ k
    rw [h _ hk]
    exact ⟨rfl, rfl, rfl⟩
  deep₀ k hk := by
    change (κs k).dir₀ k = (κs' k).dir₀ k ∧ (κs k).mid₀ k = (κs' k).mid₀ k
    rw [h _ hk]
    exact ⟨rfl, rfl⟩
  switchPin hs := by
    change (κs (G.lanes₀ + 1)).switchPin = (κs' (G.lanes₀ + 1)).switchPin
    rw [h _ hs]
  column₀ hs := by
    change (κs (G.lanes₀ + 2)).column₀ = (κs' (G.lanes₀ + 2)).column₀
    rw [h _ hs]
  switch hs := by
    change (κs (G.lanes₀ + 3)).switchScale = (κs' (G.lanes₀ + 3)).switchScale ∧
      (κs (G.lanes₀ + 3)).switchCoeff = (κs' (G.lanes₀ + 3)).switchCoeff ∧
      (κs (G.lanes₀ + 3)).columnCoeff = (κs' (G.lanes₀ + 3)).columnCoeff
    rw [h _ hs]
    exact ⟨rfl, rfl, rfl⟩
  fold₁ k hk := by
    change (κs (G.lanes₀ + 4 + k)).level₁.x k = (κs' (G.lanes₀ + 4 + k)).level₁.x k ∧
      (κs (G.lanes₀ + 4 + k)).level₁.scale k = (κs' (G.lanes₀ + 4 + k)).level₁.scale k ∧
      (κs (G.lanes₀ + 4 + k)).level₁.coeff k = (κs' (G.lanes₀ + 4 + k)).level₁.coeff k
    rw [h _ hk]
    exact ⟨rfl, rfl, rfl⟩
  deep₁ k hk := by
    change (κs (G.lanes₀ + 3 + k)).level₁.dir k = (κs' (G.lanes₀ + 3 + k)).level₁.dir k ∧
      (κs (G.lanes₀ + 3 + k)).level₁.base k = (κs' (G.lanes₀ + 3 + k)).level₁.base k
    rw [h _ hk]
    exact ⟨rfl, rfl⟩
  column₁ hs := by
    change (κs (G.lanes₀ + G.lanes₁ + 4)).column₁ = (κs' (G.lanes₀ + G.lanes₁ + 4)).column₁
    rw [h _ hs]

variable [DecidableEq B] (κ : Coins B G) (ℓ' : Dual B (Words B G))

/-- Message `s` of the opening after the pins, as functionals of the physical words. See the
table in the module docstring. Message `lanes₀ + 1` is empty: it stands where the prover sends
the root of the second tree. -/
def stage (s : ℕ) : List (Dual B (Words B G)) :=
  if s = 0 then []
  else if s ≤ G.lanes₀ then roundRowsAt (level₀ κ) (weight₀ κ ℓ') (s - 1)
  else if s = G.lanes₀ + 1 then []
  else if s = G.lanes₀ + 2 then switchRows κ
  else if s = G.lanes₀ + 3 then openColumns₀C κ
  else if s ≤ G.lanes₀ + G.lanes₁ + 3 then
    (roundRowsAt κ.level₁ (weight₁ κ ℓ') (s - (G.lanes₀ + 4))).map (· ∘ₗ fold₀ κ)
  else if s = G.lanes₀ + G.lanes₁ + 4 then finalRows κ
  else if s = G.lanes₀ + G.lanes₁ + 5 then openColumns₁C κ
  else []

/-- Message `0` is empty: the prover sends nothing before the first group of coins. This and
the next lemmas read the table of the module docstring off `stage`, one message at a time, for
`laterRowsC_eq_flatMap`. -/
theorem stage_zero : stage κ ℓ' 0 = [] := by
  simp only [stage, ↓reduceIte]

/-- Message `k + 1`, for `k < lanes₀`, is the rows of fold `k` of level 0. -/
theorem stage_fold₀ {k : ℕ} (hk : k < G.lanes₀) :
    stage κ ℓ' (k + 1) = roundRowsAt (level₀ κ) (weight₀ κ ℓ') k := by
  have h1 : ¬k + 1 = 0 := by omega
  have h2 : k + 1 ≤ G.lanes₀ := by omega
  simp only [stage, h1, h2, ↓reduceIte, Nat.add_sub_cancel]

/-- Message `lanes₀ + 1`, where the prover sends the root of the second tree, has no rows. -/
theorem stage_root : stage κ ℓ' (G.lanes₀ + 1) = [] := by
  have h1 : ¬G.lanes₀ + 1 = 0 := by omega
  have h2 : ¬G.lanes₀ + 1 ≤ G.lanes₀ := by omega
  simp only [stage, h1, h2, ↓reduceIte]

/-- Message `lanes₀ + 2` is `switchRows`. -/
theorem stage_switch : stage κ ℓ' (G.lanes₀ + 2) = switchRows κ := by
  have h1 : ¬G.lanes₀ + 2 = 0 := by omega
  have h2 : ¬G.lanes₀ + 2 ≤ G.lanes₀ := by omega
  have h3 : ¬G.lanes₀ + 2 = G.lanes₀ + 1 := by omega
  simp only [stage, h1, h2, h3, ↓reduceIte]

/-- Message `lanes₀ + 3` is `openColumns₀C`. -/
theorem stage_open₀ : stage κ ℓ' (G.lanes₀ + 3) = openColumns₀C κ := by
  have h1 : ¬G.lanes₀ + 3 = 0 := by omega
  have h2 : ¬G.lanes₀ + 3 ≤ G.lanes₀ := by omega
  have h3 : ¬G.lanes₀ + 3 = G.lanes₀ + 1 := by omega
  have h4 : ¬G.lanes₀ + 3 = G.lanes₀ + 2 := by omega
  simp only [stage, h1, h2, h3, h4, ↓reduceIte]

/-- Message `lanes₀ + 4 + k`, for `k < lanes₁`, is the rows of fold `k` of level 1, read through
`fold₀`. -/
theorem stage_fold₁ {k : ℕ} (hk : k < G.lanes₁) :
    stage κ ℓ' (G.lanes₀ + 4 + k) =
      (roundRowsAt κ.level₁ (weight₁ κ ℓ') k).map (· ∘ₗ fold₀ κ) := by
  have h1 : ¬G.lanes₀ + 4 + k = 0 := by omega
  have h2 : ¬G.lanes₀ + 4 + k ≤ G.lanes₀ := by omega
  have h3 : ¬G.lanes₀ + 4 + k = G.lanes₀ + 1 := by omega
  have h4 : ¬G.lanes₀ + 4 + k = G.lanes₀ + 2 := by omega
  have h5 : ¬G.lanes₀ + 4 + k = G.lanes₀ + 3 := by omega
  have h6 : G.lanes₀ + 4 + k ≤ G.lanes₀ + G.lanes₁ + 3 := by omega
  simp only [stage, h1, h2, h3, h4, h5, h6, ↓reduceIte, Nat.add_sub_cancel_left]

/-- Message `lanes₀ + lanes₁ + 4` is `finalRows`. -/
theorem stage_final : stage κ ℓ' (G.lanes₀ + G.lanes₁ + 4) = finalRows κ := by
  have h1 : ¬G.lanes₀ + G.lanes₁ + 4 = 0 := by omega
  have h2 : ¬G.lanes₀ + G.lanes₁ + 4 ≤ G.lanes₀ := by omega
  have h3 : ¬G.lanes₀ + G.lanes₁ + 4 = G.lanes₀ + 1 := by omega
  have h4 : ¬G.lanes₀ + G.lanes₁ + 4 = G.lanes₀ + 2 := by omega
  have h5 : ¬G.lanes₀ + G.lanes₁ + 4 = G.lanes₀ + 3 := by omega
  have h6 : ¬G.lanes₀ + G.lanes₁ + 4 ≤ G.lanes₀ + G.lanes₁ + 3 := by omega
  simp only [stage, h1, h2, h3, h4, h5, h6, ↓reduceIte]

/-- Message `lanes₀ + lanes₁ + 5`, the last, is `openColumns₁C`. -/
theorem stage_open₁ : stage κ ℓ' (G.lanes₀ + G.lanes₁ + 5) = openColumns₁C κ := by
  have h1 : ¬G.lanes₀ + G.lanes₁ + 5 = 0 := by omega
  have h2 : ¬G.lanes₀ + G.lanes₁ + 5 ≤ G.lanes₀ := by omega
  have h3 : ¬G.lanes₀ + G.lanes₁ + 5 = G.lanes₀ + 1 := by omega
  have h4 : ¬G.lanes₀ + G.lanes₁ + 5 = G.lanes₀ + 2 := by omega
  have h5 : ¬G.lanes₀ + G.lanes₁ + 5 = G.lanes₀ + 3 := by omega
  have h6 : ¬G.lanes₀ + G.lanes₁ + 5 ≤ G.lanes₀ + G.lanes₁ + 3 := by omega
  have h7 : ¬G.lanes₀ + G.lanes₁ + 5 = G.lanes₀ + G.lanes₁ + 4 := by omega
  simp only [stage, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte]

omit [DecidableEq B] in
/-- A concatenation over `0, …, a + b - 1` splits at `a`. Cuts the messages into their parts
in `laterRowsC_eq_flatMap`. -/
theorem flatMap_range_add {α : Type*} (f : ℕ → List α) (a b : ℕ) :
    (List.range (a + b)).flatMap f =
      (List.range a).flatMap f ++ (List.range b).flatMap fun i => f (a + i) := by
  rw [List.range_add, List.flatMap_append, List.flatMap_map]

/-- **The later rows are the messages, in order.** -/
theorem laterRowsC_eq_flatMap :
    laterRowsC κ ℓ' = (List.range (G.lanes₀ + G.lanes₁ + 6)).flatMap (stage κ ℓ') := by
  have e : G.lanes₀ + G.lanes₁ + 6 = (G.lanes₀ + 1) + (3 + (G.lanes₁ + 2)) := by omega
  have s1 : (List.range (G.lanes₀ + 1)).flatMap (stage κ ℓ') =
      foldRows (level₀ κ) (weight₀ κ ℓ') := by
    rw [foldRows_eq_flatMap, List.range_succ_eq_map, List.flatMap_cons, stage_zero,
      List.nil_append, List.flatMap_map]
    exact List.flatMap_congr fun k hk => stage_fold₀ κ ℓ' (List.mem_range.mp hk)
  have s2 : ((List.range 3).flatMap fun i => stage κ ℓ' (G.lanes₀ + 1 + i)) =
      switchRows κ ++ openColumns₀C κ := by
    have h0 : stage κ ℓ' (G.lanes₀ + 1 + 0) = [] := stage_root κ ℓ'
    have h1 : stage κ ℓ' (G.lanes₀ + 1 + 1) = switchRows κ := stage_switch κ ℓ'
    have h2 : stage κ ℓ' (G.lanes₀ + 1 + 2) = openColumns₀C κ := stage_open₀ κ ℓ'
    simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, h0, h1, h2]
  have s3 : ((List.range G.lanes₁).flatMap fun i => stage κ ℓ' (G.lanes₀ + 1 + (3 + i))) =
      (foldRows κ.level₁ (weight₁ κ ℓ')).map (· ∘ₗ fold₀ κ) := by
    rw [foldRows_eq_flatMap, List.map_flatMap]
    refine List.flatMap_congr fun k hk => ?_
    have e3 : G.lanes₀ + 1 + (3 + k) = G.lanes₀ + 4 + k := by omega
    rw [e3]
    exact stage_fold₁ κ ℓ' (List.mem_range.mp hk)
  have s4 : ((List.range 2).flatMap fun i => stage κ ℓ' (G.lanes₀ + 1 + (3 + (G.lanes₁ + i)))) =
      finalRows κ ++ openColumns₁C κ := by
    have h0 : stage κ ℓ' (G.lanes₀ + 1 + (3 + (G.lanes₁ + 0))) = finalRows κ := by
      have e4 : G.lanes₀ + 1 + (3 + (G.lanes₁ + 0)) = G.lanes₀ + G.lanes₁ + 4 := by omega
      rw [e4]
      exact stage_final κ ℓ'
    have h1 : stage κ ℓ' (G.lanes₀ + 1 + (3 + (G.lanes₁ + 1))) = openColumns₁C κ := by
      have e4 : G.lanes₀ + 1 + (3 + (G.lanes₁ + 1)) = G.lanes₀ + G.lanes₁ + 5 := by omega
      rw [e4]
      exact stage_open₁ κ ℓ'
    simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, h0, h1]
  rw [e, flatMap_range_add _ (G.lanes₀ + 1) (3 + (G.lanes₁ + 2)),
    flatMap_range_add _ 3 (G.lanes₁ + 2), flatMap_range_add _ G.lanes₁ 2, s1, s2, s3, s4,
    laterRowsC]
  simp only [List.append_assoc]

/-- **A message reads only the groups of coins before it.** -/
theorem stage_congr {κ κ' : Coins B G} {s : ℕ} (h : κ.AgreeBefore κ' s)
    (ℓ' : Dual B (Words B G)) : stage κ ℓ' s = stage κ' ℓ' s := by
  have hw0 : 0 < s → weight₀ κ ℓ' = weight₀ κ' ℓ' := fun hs => by
    simp only [weight₀, pinRow, h.pinDir, h.pinMid, (h.pin hs).1, (h.pin hs).2]
  have hx₀ : G.lanes₀ < s → κ.x₀ = κ'.x₀ := fun hs =>
    funext fun k => (h.fold₀ k (by omega)).1
  have hlev₀ : G.lanes₀ < s → level₀ κ = level₀ κ' := fun hs => by
    have h2 : κ.scale₀ = κ'.scale₀ := funext fun k => (h.fold₀ k (by omega)).2.1
    have h3 : κ.coeff₀ = κ'.coeff₀ := funext fun k => (h.fold₀ k (by omega)).2.2
    have h4 : κ.dir₀ = κ'.dir₀ := funext fun k => (h.deep₀ k (by omega)).1
    have h5 : κ.mid₀ = κ'.mid₀ := funext fun k => (h.deep₀ k (by omega)).2
    simp only [level₀, hx₀ hs, h2, h3, h4, h5]
  have hf₀ : G.lanes₀ < s → Disclosures.fold₀ κ = Disclosures.fold₀ κ' := fun hs => by
    simp only [Disclosures.fold₀, hx₀ hs]
  have hx₁ : G.lanes₀ + G.lanes₁ + 3 < s → κ.level₁.x = κ'.level₁.x := fun hs =>
    funext fun k => (h.fold₁ k (by omega)).1
  rw [stage, stage]
  split_ifs with c0 c1 cr c2 c3 c4 c5 c6
  · rfl
  · rw [hw0 (by omega)]
    refine roundRowsAt_congr ⟨fun j hj => ?_, fun j hj => ?_⟩ _
    · obtain ⟨hd, hm⟩ := h.deep₀ j (by omega)
      exact ⟨hd, by simp only [level₀, hm]⟩
    · exact h.fold₀ j (by omega)
  · rfl
  · simp only [switchRows, hf₀ (by omega), h.switchPin (by omega)]
  · simp only [openColumns₀C, h.column₀ (by omega)]
  · have hw1 : weight₁ κ ℓ' = weight₁ κ' ℓ' := by
      obtain ⟨h1, h2, h3⟩ := h.switch (by omega)
      simp only [weight₁, hlev₀ (by omega), hw0 (by omega), h1, h2, h3, h.switchPin (by omega),
        h.column₀ (by omega)]
    rw [hw1, hf₀ (by omega)]
    congr 1
    exact roundRowsAt_congr ⟨fun j hj => h.deep₁ j (by omega), fun j hj => h.fold₁ j (by omega)⟩ _
  · simp only [finalRows, Disclosures.fold₁, hx₁ (by omega), hf₀ (by omega)]
  · simp only [openColumns₁C, hx₁ (by omega), hf₀ (by omega), h.column₁ (by omega)]
  · rfl

omit [DecidableEq B] in
/-- **A message is a slice of the list of all values.** For segments `seg 0, seg 1, …`, the
values of segment `j` are found in the list of all values at the offset and with the length
that the segments give. -/
theorem slice_flatMap {α β : Type*} (seg : ℕ → List α) (f : α → β) {j m : ℕ} (hj : j < m) :
    ((((List.range m).flatMap seg).map f).drop ((List.range j).flatMap seg).length).take
      (seg j).length = (seg j).map f := by
  obtain ⟨r, rfl⟩ : ∃ r, m = j + (1 + r) := ⟨m - j - 1, by omega⟩
  rw [flatMap_range_add, flatMap_range_add, List.map_append, List.map_append,
    List.drop_left' (List.length_map _), List.take_left' ?_]
  · simp only [List.range_succ, List.range_zero, List.nil_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, Nat.add_zero]
  · simp only [List.range_succ, List.range_zero, List.nil_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, Nat.add_zero, List.length_map]

end PQZcash.Hinoki.ZK.Disclosures
