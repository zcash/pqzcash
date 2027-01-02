module

public import PQZcash.Hinoki.ZK.ShadowParts
public import PQZcash.Hinoki.ZK.ShadowUnread
public import PQZcash.Hinoki.ZK.RecoveryRomFullRust

@[expose] public section

/-!
# The hashed prover of the decoder of the Rust does not read its shadow blocks

The state of the hashed provers `Recovery.sqProver₃` and `Recovery.fullProver₃` holds, beside the
tape of the model and the pads, uniform blocks that no hash call answers: a wide shadow for each
round, of which a round reads the blocks that it does not squeeze, and a shadow tape for each of the
two loops of the positions, which completes a stage after a stop of its loop. This file proves that,
for the decoder `RustDecoder.rustDecoder`, the code `rustCode`, the widths `stage₁`, `stage₂`,
`stage₃` and the stop rules `stop₂`, `stop₃`, the parts of the prover agree in two states that
differ in these blocks only: `Recovery.sq_loopParts_rust`. `ShadowFreeWork.lean` uses it for the
prover with searches (`Recovery.workProver₃_sameRuns_rust`), and that is the hypothesis of
`fsOpenSeededGame_shadow_free`.

## The argument

1. `RustEq`: what the decoder reads of the wide challenge of round `i`. It is block `0` for
   a round of the header or of the step list, the squeezed blocks for a group of field coins,
   and the set of positions for a group of positions. Two lists of wide challenges that are
   related by it round by round are read alike by the decoder (`sameRead_of_relFrom`), so
   the prover in rounds sends the same messages on them (`ShadowParts.lean`).
2. The same squeezes with two shadows give related rounds (`relFrom_regroup_rust`): a round
   squeezes the blocks that the decoder reads. Proven for the widths of the three stages
   (`wide_stages`).
3. A stage that is completed after a stop of its loop gives related rounds, whatever the
   completion is (`relFrom_stage₂`, `relFrom_stage₃_run`): the loop draws its set from the
   blocks up to its stop (`loopPos_fill_congr_of_stop`).
4. `relFrom_run`, `relFrom_run₁₂`: the rounds of a run that reaches the first opening.
5. `Recovery.sq_loopParts_rust`: the parts of the prover agree. A third chain that a flag
   stopped is completed by blocks that the decoder does read; then nothing is opened in
   either state (`lastOpenedOf_squeeze_eq_empty_of_flag`), which needs `hq`.

## Conditions

`hk`: no group squeezes more than `k` blocks, so a squeezed block is a block of the wide
challenge. `hq`: an opening of level 1 has a position. Both are hypotheses of the endpoints.
The test `good` of the view is arbitrary.

## Blocks that no run produces

`SameRuns` also speaks of blocks of the second chain that are longer than the stage and end
at the first stop of its loop. No run produces them: a chain stops at its cap. The statement
holds for them too. The blocks after the cap then count as squeezes of the third stage, in
both states (`E₀` in `relFrom_run`).
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp PQZcash.Fields

namespace RustDecoder

open Disclosures Schedule Recovery NovelCoins GoodProb PositionsLoop BlockField CompactS
open Rounds (regroup fill RelFrom)

/-! ## What the decoder reads of the wide challenge of a round -/

section Relation

variable {G : Geometry} {k : ℕ} [NeZero k] (h₁ h₂ K₀ K₁ : ℕ) (hq₀ : G.queries₀ ≤ 2 ^ h₁)
  (hq₁ : G.queries₁ ≤ 2 ^ h₂)

/-- The decoder reads the wide challenges `c` and `c'` of round `i` alike, when the first `n`
rounds are those of the header and of the step list. Before round `n` it reads block `0`. Of a
group of field coins it reads the blocks that the round squeezes. Of a group of positions it
reads the set of positions that the loop draws. -/
structure RustEq (n i : ℕ) (c c' : Fin k → Block) : Prop where
  head : i < n → blk c 0 = blk c' 0
  field : ∀ g < G.groups, i = n + g → g ≠ G.lanes₀ + 2 → g ≠ G.lanes₀ + G.lanes₁ + 4 →
    ∀ j < groupWidth G K₀ K₁ g, blk c j = blk c' j
  pos₀ : i = n + (G.lanes₀ + 2) →
    loopPos h₁ G.queries₀ K₀ hq₀ c = loopPos h₁ G.queries₀ K₀ hq₀ c'
  pos₁ : i = n + (G.lanes₀ + G.lanes₁ + 4) →
    loopPos h₂ G.queries₁ K₁ hq₁ c = loopPos h₂ G.queries₁ K₁ hq₁ c'

/-- The decoder reads a wide challenge as itself. -/
theorem RustEq.refl (n i : ℕ) (c : Fin k → Block) : RustEq h₁ h₂ K₀ K₁ hq₀ hq₁ n i c c :=
  ⟨fun _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- The number of blocks that round `i` squeezes: one before round `n`, and the width of its
group after. -/
def roundWidth (G : Geometry) (K₀ K₁ n i : ℕ) : ℕ :=
  if i < n then 1 else groupWidth G K₀ K₁ (i - n)

variable {h₁ h₂ K₀ K₁ hq₀ hq₁}

/-- **Two wide challenges with the same squeezed blocks are read alike.** `hk`: no group
squeezes more than `k` blocks. -/
theorem rustEq_of_agree (hk : ∀ g, groupWidth G K₀ K₁ g ≤ k) {n i : ℕ} {c c' : Fin k → Block}
    (h : ∀ j : Fin k, (j : ℕ) < roundWidth G K₀ K₁ n i → c j = c' j) :
    RustEq h₁ h₂ K₀ K₁ hq₀ hq₁ n i c c' := by
  have hle : roundWidth G K₀ K₁ n i ≤ k := by
    unfold roundWidth
    split_ifs
    · exact NeZero.one_le
    · exact hk _
  have hb : ∀ j, j < roundWidth G K₀ K₁ n i → blk c j = blk c' j := fun j hj =>
    h (Fin.ofNat k j) (by rw [val_ofNat_of_lt k (lt_of_lt_of_le hj hle)]; exact hj)
  refine ⟨fun hi => hb 0 ?_, fun g _ hg _ _ j hj => hb j ?_, fun hi => ?_, fun hi => ?_⟩
  · rw [roundWidth, ite_eq_left hi]
    exact Nat.one_pos
  · rw [roundWidth, ite_eq_right (by omega), hg, Nat.add_sub_cancel_left]
    exact hj
  · refine loopPos_congr _ _ _ _ fun j hj => hb j ?_
    rw [roundWidth, ite_eq_right (by omega), hi, Nat.add_sub_cancel_left, groupWidth_pos₀]
    exact hj
  · refine loopPos_congr _ _ _ _ fun j hj => hb j ?_
    rw [roundWidth, ite_eq_right (by omega), hi, Nat.add_sub_cancel_left, groupWidth_pos₁]
    exact hj

end Relation

section Coded

variable {Fp Fq2 : Type} [Field Fp] [DecidableEq Fp] [Field Fq2] [DecidableEq Fq2]
  {Stmt HC Hd : Type} {header : Stmt → HC → Hd} {G : Geometry}
  (R : HeaderReading Stmt HC Hd header G) (fq2 : Block → Fq2) (β : ℕ → F128) (k : ℕ)
  [NeZero k] (h₁ h₂ K₀ K₁ : ℕ) (hq₀ : G.queries₀ ≤ 2 ^ h₁) (hq₁ : G.queries₁ ≤ 2 ^ h₂)
  (p : Profile) (cnt : CoinCode → ℕ)
  (dec : (c : CoinCode) → (Fin (cnt c) → Block) → (sorts Fp Fq2).Coin c)

local notation "ℰ" => codedDecoder (Fp := Fp) R β k h₁ h₂ K₀ K₁ hq₀ hq₁ cnt dec p

local notation "𝒦" => rustCode (Hd := Hd) (G := G) β k h₁ h₂ K₀ K₁ hq₀ hq₁

/-- The test of a rejected challenge of `codedDecoder`, for any codes, reads the wide challenge
of a group through the blocks that its round squeezes: every coin that `zeroBad` tests in
group `g` is a field element of the opening whose cell is in group `g` (`cellOf`), and its
slot is below the width of the group (`cellOf_slot_lt`). -/
theorem zeroBad_congr_coded (hd : Hd) {g : ℕ} (hg : g < G.groups) {c c' : Fin k → Block}
    (h : RustEq h₁ h₂ K₀ K₁ hq₀ hq₁ (R.nh + (ℰ).np) (R.nh + (ℰ).np + g) c c') :
    zeroBad (ℰ).rd hd g c = zeroBad (ℰ).rd hd g c' := by
  -- A field element of group `g` is read alike from `c` and `c'`.
  have hcell : ∀ a : FieldIdx G, isPin a = false → (cellOf G a).1 = g →
      slotF c (cellOf G a).2 = slotF c' (cellOf G a).2 := fun a ha hga =>
    congrArg f128OfBlock (h.field g hg rfl (hga ▸ (cellOf_group_ne a ha).1)
      (hga ▸ (cellOf_group_ne a ha).2) _ (hga ▸ cellOf_slot_lt K₀ K₁ a ha))
  have key : zeroBad (ℰ).rd hd g c = false ↔ zeroBad (ℰ).rd hd g c' = false := by
    rw [zeroBad_eq_false_iff, zeroBad_eq_false_iff]
    refine and_congr (imp_congr_right fun h0 => ?_)
      (and_congr (forall_congr' fun j => imp_congr_right fun hj => ?_)
        (and_congr (imp_congr_right fun h3 => ?_)
          (forall_congr' fun j => imp_congr_right fun hj => ?_)))
    · -- Group `0`: the scalars of the first batch.
      have e₀ : slotF c 0 = slotF c' 0 := hcell .pinScale rfl h0.symm
      have e₁ : ∀ i : Fin G.pins, slotF c (1 + i) = slotF c' (1 + i) := fun i =>
        hcell (.pinCoeff i) rfl h0.symm
      change (slotF c 0 ≠ 0 ∧ ∀ i : Fin G.pins, slotF c (1 + i) ≠ 0) ↔
        (slotF c' 0 ≠ 0 ∧ ∀ i : Fin G.pins, slotF c' (1 + i) ≠ 0)
      simp only [e₀, e₁]
    · -- Group `j + 1`: round `j` of level 0.
      have e₀ : slotF c 0 = slotF c' 0 := hcell (.x₀ j) rfl hj
      have e₁ : slotF c 1 = slotF c' 1 := hcell (.scale₀ j) rfl hj
      have e₂ : ∀ m : Fin (G.deep₀ j), slotF c (2 + m) = slotF c' (2 + m) := fun m =>
        hcell (.coeff₀ j m) rfl hj
      change (slotF c 0 ≠ 0 ∧ slotF c 1 ≠ 0 ∧ ∀ m : Fin (G.deep₀ j), slotF c (2 + m) ≠ 0) ↔
        (slotF c' 0 ≠ 0 ∧ slotF c' 1 ≠ 0 ∧ ∀ m : Fin (G.deep₀ j), slotF c' (2 + m) ≠ 0)
      simp only [e₀, e₁, e₂]
    · -- Group `lanes₀ + 3`: the batch at the switch.
      have e₀ : slotF c 0 = slotF c' 0 := hcell .switchScale rfl h3.symm
      have e₁ : ∀ i : Fin G.switchPins, slotF c (1 + i) = slotF c' (1 + i) := fun i =>
        hcell (.switchCoeff i) rfl h3.symm
      have e₂ : ∀ a : Fin G.queries₀,
          slotF c (1 + G.switchPins + a) = slotF c' (1 + G.switchPins + a) := fun a =>
        hcell (.columnCoeff a) rfl h3.symm
      change (slotF c 0 ≠ 0 ∧ (∀ i : Fin G.switchPins, slotF c (1 + i) ≠ 0) ∧
          ∀ a : Fin G.queries₀, slotF c (1 + G.switchPins + a) ≠ 0) ↔
        (slotF c' 0 ≠ 0 ∧ (∀ i : Fin G.switchPins, slotF c' (1 + i) ≠ 0) ∧
          ∀ a : Fin G.queries₀, slotF c' (1 + G.switchPins + a) ≠ 0)
      simp only [e₀, e₁, e₂]
    · -- Group `lanes₀ + 4 + j`: round `j` of level 1.
      have e₀ : slotF c 0 = slotF c' 0 := hcell (.x₁ j) rfl hj
      have e₁ : slotF c 1 = slotF c' 1 := hcell (.scale₁ j) rfl hj
      have e₂ : ∀ m : Fin (G.deep₁ j), slotF c (2 + m) = slotF c' (2 + m) := fun m =>
        hcell (.coeff₁ j m) rfl hj
      change (slotF c 0 ≠ 0 ∧ slotF c 1 ≠ 0 ∧ ∀ m : Fin (G.deep₁ j), slotF c (2 + m) ≠ 0) ↔
        (slotF c' 0 ≠ 0 ∧ slotF c' 1 ≠ 0 ∧ ∀ m : Fin (G.deep₁ j), slotF c' (2 + m) ≠ 0)
      simp only [e₀, e₁, e₂]
  exact Bool.eq_iff_iff.mpr (by rw [← Bool.not_eq_false, ← Bool.not_eq_false, key])

/-- **Two lists of wide challenges that are read alike round by round are read alike by
`codedDecoder` and the column code of the Rust**, for any codes. A coin of the step list reads
block `0` of its wide challenges, whatever `dec` does with it. -/
theorem sameRead_of_relFrom_coded {cs cs' : List (Fin k → Block)}
    (h : RelFrom (RustEq h₁ h₂ K₀ K₁ hq₀ hq₁ (R.nh + (ℰ).np)) 0 cs cs') :
    (ℰ).SameRead 𝒦 cs cs' := by
  have hg : ∀ i, RustEq h₁ h₂ K₀ K₁ hq₀ hq₁ (R.nh + (ℰ).np) i (cs.getD i default)
      (cs'.getD i default) := fun i => by
    have := h.getD default (fun _ => RustEq.refl _ _ _ _ _ _ _ _ _) i
    rwa [Nat.zero_add] at this
  have hlt₀ : G.lanes₀ + 2 < G.groups := by
    change _ < G.lanes₀ + G.lanes₁ + 5
    omega
  have hlt₁ : G.lanes₀ + G.lanes₁ + 4 < G.groups := by
    change _ < G.lanes₀ + G.lanes₁ + 5
    omega
  have hpre : ∀ (L L' : List (Fin k → Block)) (m : ℕ),
      (∀ j, j < m → blk (L.getD j default) 0 = blk (L'.getD j default) 0) →
      L.length ≤ m → L'.length ≤ m →
      ∀ (κ : Kind FieldCode CoinCode) (a : ℕ),
        decCoin (ℰ).cnt (ℰ).dec κ (L.drop a) = decCoin (ℰ).cnt (ℰ).dec κ (L'.drop a) := by
    intro L L' m hL hm hm' κ a
    refine decCoin_congr_rel (fun c c' => blk c 0 = blk c' 0)
      (fun c f f' hf => codedDecoder_dec_congr R β k h₁ h₂ K₀ K₁ hq₀ hq₁ p cnt dec c hf) κ
      fun j => ?_
    rw [getD_drop, getD_drop]
    by_cases hj : a + j < m
    · exact hL _ hj
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
  refine ⟨h.length_eq, ?_, ?_, ?_, fun hd => ?_, fun hd => ?_, fun hd => ?_, fun hd => ?_,
    fun hd => ?_⟩
  · exact codedDecoder_decH_congr R β k h₁ h₂ K₀ K₁ hq₀ hq₁ p cnt dec fun i =>
      (hg i).head (by have := i.isLt; change (i : ℕ) < R.nh at this; omega)
  · refine hpre _ _ (ℰ).np (fun j hj => ?_) (by rw [List.length_take]; omega)
      (by rw [List.length_take]; omega)
    rw [getD_take_of_lt _ _ hj, getD_take_of_lt _ _ hj, getD_drop, getD_drop]
    exact (hg _).head (by change R.nh + j < R.nh + (ℰ).np; omega)
  · refine decTape_congr_of_decCoin (schedule p) (hpre _ _ (ℰ).np (fun j hj => ?_)
      (by rw [List.length_ofFn]) (by rw [List.length_ofFn]))
    rw [getD_ofFn _ _ hj, getD_ofFn _ _ hj]
    exact (hg _).head (by change R.nh + j < R.nh + (ℰ).np; omega)
  · refine codedFrame_coins_eq_of R β k h₁ h₂ K₀ K₁ hq₀ hq₁ p cnt dec hd (fun a ha => ?_) ?_ ?_
    · unfold fieldsOf slotF
      rw [grpAt_of_lt _ (cellOf_group_lt a), grpAt_of_lt _ (cellOf_group_lt a)]
      exact congrArg f128OfBlock ((hg _).field _ (cellOf_group_lt a) rfl
        (cellOf_group_ne a ha).1 (cellOf_group_ne a ha).2 _ (cellOf_slot_lt K₀ K₁ a ha))
    · rw [grpAt_of_lt _ hlt₀, grpAt_of_lt _ hlt₀]
      exact (hg _).pos₀ rfl
    · rw [grpAt_of_lt _ hlt₁, grpAt_of_lt _ hlt₁]
      exact (hg _).pos₁ rfl
  · unfold stopOn
    rw [List.length_drop, List.length_drop, h.length_eq]
    refine congrArg (List.any _) (funext fun i => congrArg (_ && ·) ?_)
    rw [getD_drop, getD_drop]
    exact zeroBad_congr_coded R β k h₁ h₂ K₀ K₁ hq₀ hq₁ p cnt dec hd i.isLt (hg _)
  · exact congrArg (List.any _) (funext fun i =>
      zeroBad_congr_coded R β k h₁ h₂ K₀ K₁ hq₀ hq₁ p cnt dec hd i.isLt (hg _))
  · funext a
    change posIdx (loopPos h₁ G.queries₀ K₀ hq₀ (grpAt _ (G.lanes₀ + 2))) a =
      posIdx (loopPos h₁ G.queries₀ K₀ hq₀ (grpAt _ (G.lanes₀ + 2))) a
    rw [grpAt_of_lt _ hlt₀, grpAt_of_lt _ hlt₀]
    exact congrArg (posIdx · a) ((hg _).pos₀ rfl)
  · funext a
    change posIdx (loopPos h₂ G.queries₁ K₁ hq₁ (grpAt _ (G.lanes₀ + G.lanes₁ + 4))) a =
      posIdx (loopPos h₂ G.queries₁ K₁ hq₁ (grpAt _ (G.lanes₀ + G.lanes₁ + 4))) a
    rw [grpAt_of_lt _ hlt₁, grpAt_of_lt _ hlt₁]
    exact congrArg (posIdx · a) ((hg _).pos₁ rfl)

/-- Lists that are read alike round by round have first parts that `codedDecoder` reads
alike, for any codes. -/
theorem sameReads_of_relFrom_coded {cs cs' : List (Fin k → Block)}
    (h : RelFrom (RustEq h₁ h₂ K₀ K₁ hq₀ hq₁ (R.nh + (ℰ).np)) 0 cs cs') :
    (ℰ).SameReads 𝒦 cs cs' :=
  fun i => sameRead_of_relFrom_coded R β k h₁ h₂ K₀ K₁ hq₀ hq₁ p cnt dec (h.take i)

end Coded

section Decoder

variable {Fp Fq2 : Type} [Field Fp] [DecidableEq Fp] [Field Fq2] [DecidableEq Fq2]
  {Stmt HC Hd : Type} {header : Stmt → HC → Hd} {G : Geometry}
  (R : HeaderReading Stmt HC Hd header G) (fq2 : Block → Fq2) (β : ℕ → F128) (k : ℕ)
  [NeZero k] (h₁ h₂ K₀ K₁ : ℕ) (hq₀ : G.queries₀ ≤ 2 ^ h₁) (hq₁ : G.queries₁ ≤ 2 ^ h₂)
  (p : Profile)

local notation "ℰ" => rustDecoder (Fp := Fp) R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ p

local notation "𝒦" => rustCode (Hd := Hd) (G := G) β k h₁ h₂ K₀ K₁ hq₀ hq₁

/-- The test of a rejected challenge reads the wide challenge of a group through the blocks
that its round squeezes: every coin that `zeroBad` tests in group `g` is a field element of
the opening whose cell is in group `g` (`cellOf`), and its slot is below the width of the
group (`cellOf_slot_lt`). -/
theorem zeroBad_congr (hd : Hd) {g : ℕ} (hg : g < G.groups) {c c' : Fin k → Block}
    (h : RustEq h₁ h₂ K₀ K₁ hq₀ hq₁ (R.nh + (ℰ).np) (R.nh + (ℰ).np + g) c c') :
    zeroBad (ℰ).rd hd g c = zeroBad (ℰ).rd hd g c' :=
  zeroBad_congr_coded R β k h₁ h₂ K₀ K₁ hq₀ hq₁ p rustCnt (rustDec fq2) hd hg h

/-- **Two lists of wide challenges that are read alike round by round are read alike by the
decoder of the Rust and its column code.** -/
theorem sameRead_of_relFrom {cs cs' : List (Fin k → Block)}
    (h : RelFrom (RustEq h₁ h₂ K₀ K₁ hq₀ hq₁ (R.nh + (ℰ).np)) 0 cs cs') :
    (ℰ).SameRead 𝒦 cs cs' :=
  sameRead_of_relFrom_coded R β k h₁ h₂ K₀ K₁ hq₀ hq₁ p rustCnt (rustDec fq2) h

/-- Lists that are read alike round by round have first parts that the decoder reads
alike. -/
theorem sameReads_of_relFrom {cs cs' : List (Fin k → Block)}
    (h : RelFrom (RustEq h₁ h₂ K₀ K₁ hq₀ hq₁ (R.nh + (ℰ).np)) 0 cs cs') :
    (ℰ).SameReads 𝒦 cs cs' :=
  sameReads_of_relFrom_coded R β k h₁ h₂ K₀ K₁ hq₀ hq₁ p rustCnt (rustDec fq2) h

end Decoder

/-! ## The rounds of the three stages -/

section Stages

variable {G : Geometry} {k : ℕ} [NeZero k] {h₁ h₂ K₀ K₁ : ℕ} {hq₀ : G.queries₀ ≤ 2 ^ h₁}
  {hq₁ : G.queries₁ ≤ 2 ^ h₂}

omit [NeZero k] in
/-- A round after the first `n` squeezes the width of its group. -/
theorem roundWidth_group (n g : ℕ) :
    roundWidth G K₀ K₁ n (n + g) = groupWidth G K₀ K₁ g := by
  rw [roundWidth, ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- The widths `ws` are those of the rounds from round `o` on. -/
def Wide (G : Geometry) (K₀ K₁ n o : ℕ) (ws : List ℕ) : Prop :=
  ∀ i (hi : i < ws.length), ws[i] = roundWidth G K₀ K₁ n (o + i)

/-- Widths of consecutive rounds, appended. -/
theorem Wide.append {n o : ℕ} {a b : List ℕ} (ha : Wide G K₀ K₁ n o a)
    (hb : Wide G K₀ K₁ n (o + a.length) b) : Wide G K₀ K₁ n o (a ++ b) := by
  intro i hi
  by_cases h : i < a.length
  · rw [List.getElem_append_left h]
    exact ha i h
  · rw [List.length_append] at hi
    rw [List.getElem_append_right (by omega), hb (i - a.length) (by omega)]
    congr 1
    omega

/-- The rounds of the header and of the step list squeeze one block. -/
theorem wide_replicate {n o m : ℕ} (h : o + m ≤ n) :
    Wide G K₀ K₁ n o (List.replicate m 1) := by
  intro i hi
  rw [List.length_replicate] at hi
  rw [List.getElem_replicate, roundWidth, ite_eq_left (by omega)]

/-- A list of widths given by a function of the round. -/
theorem wide_map {n o m : ℕ} (f : ℕ → ℕ) (hf : ∀ j < m, f j = roundWidth G K₀ K₁ n (o + j)) :
    Wide G K₀ K₁ n o ((List.range m).map f) := by
  intro i hi
  rw [List.length_map, List.length_range] at hi
  rw [List.getElem_map, List.getElem_range]
  exact hf i hi

/-- `stage₁` has the widths of the rounds from round `0`. -/
theorem wide_stage₁ (n : ℕ) : Wide G K₀ K₁ n 0 (stage₁ G K₀ K₁ n) :=
  (wide_replicate (Nat.zero_add n).le).append (wide_map _ fun j _ => by
    rw [List.length_replicate, Nat.zero_add, roundWidth_group])

/-- `stage₂` has the widths of the two rounds after the first stage. -/
theorem wide_stage₂ (n : ℕ) : Wide G K₀ K₁ n (n + (G.lanes₀ + 1)) (stage₂ G K₀) := by
  intro i hi
  have hi' : i < 2 := hi
  rw [Nat.add_assoc, roundWidth_group]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact (groupWidth_switchPoints G K₀ K₁).symm
  · exact (groupWidth_pos₀ G K₀ K₁).symm

/-- `fields₃` has the widths of the groups of field coins of the third stage. -/
theorem wide_fields₃ (n : ℕ) : Wide G K₀ K₁ n (n + (G.lanes₀ + 3)) (fields₃ G K₀ K₁) :=
  wide_map _ fun j _ => by rw [Nat.add_assoc n, roundWidth_group]

omit [NeZero k] in
/-- The third stage has `G.lanes₁ + 1` groups of field coins: the switch group and one group
per fold of level 1. -/
theorem length_fields₃ : (fields₃ G K₀ K₁).length = G.lanes₁ + 1 := by
  simp [fields₃]

/-- `stage₃` has the widths of the rounds of the third stage. -/
theorem wide_stage₃ (n : ℕ) : Wide G K₀ K₁ n (n + (G.lanes₀ + 3)) (stage₃ G K₀ K₁) := by
  refine (wide_fields₃ n).append fun i hi => ?_
  have hi' : i < 1 := hi
  obtain rfl : i = 0 := by omega
  rw [length_fields₃, show n + (G.lanes₀ + 3) + (G.lanes₁ + 1) + 0 =
    n + (G.lanes₀ + G.lanes₁ + 4) by omega, roundWidth_group]
  exact (groupWidth_pos₁ G K₀ K₁).symm

/-- The widths of the first two stages. -/
theorem wide_stages₁₂ (n : ℕ) : Wide G K₀ K₁ n 0 (stage₁ G K₀ K₁ n ++ stage₂ G K₀) :=
  (wide_stage₁ n).append (by
    rw [length_stage₁, Nat.zero_add]
    exact wide_stage₂ n)

/-- The widths of the three stages are those of all the rounds. -/
theorem wide_stages (n : ℕ) :
    Wide G K₀ K₁ n 0 (stage₁ G K₀ K₁ n ++ stage₂ G K₀ ++ stage₃ G K₀ K₁) :=
  (wide_stages₁₂ n).append (by
    rw [List.length_append, length_stage₁, Nat.zero_add]
    exact wide_stage₃ n)

/-- **The completed rounds of the same squeezes with other shadows are read alike.** -/
theorem relFrom_regroup_rust (hk : ∀ g, groupWidth G K₀ K₁ g ≤ k) {n o : ℕ} {ws : List ℕ}
    (hW : Wide G K₀ K₁ n o ws) (sh sh' : List (Fin k → Block)) (bs : List Block)
    (hl : sh.length = sh'.length) :
    RelFrom (RustEq h₁ h₂ K₀ K₁ hq₀ hq₁ n) o (regroup ws sh bs) (regroup ws sh' bs) :=
  Rounds.relFrom_regroup ws o sh sh' bs hl fun i hi c c' h =>
    rustEq_of_agree hk (by rw [← hW i hi]; exact h)

/-- The widths `ws` are at least those of the rounds from round `o` on: each round squeezes
the blocks that the decoder reads of it, and maybe more. -/
def WideGe (G : Geometry) (K₀ K₁ n o : ℕ) (ws : List ℕ) : Prop :=
  ∀ i (hi : i < ws.length), roundWidth G K₀ K₁ n (o + i) ≤ ws[i]

omit [NeZero k] in
/-- Widths that are those of the rounds are at least those of the rounds. -/
theorem Wide.ge {n o : ℕ} {ws : List ℕ} (h : Wide G K₀ K₁ n o ws) : WideGe G K₀ K₁ n o ws :=
  fun i hi => (h i hi).ge

omit [NeZero k] in
/-- Widths of consecutive rounds, appended. -/
theorem WideGe.append {n o : ℕ} {a b : List ℕ} (ha : WideGe G K₀ K₁ n o a)
    (hb : WideGe G K₀ K₁ n (o + a.length) b) : WideGe G K₀ K₁ n o (a ++ b) := by
  intro i hi
  by_cases h : i < a.length
  · rw [List.getElem_append_left h]
    exact ha i h
  · rw [List.length_append] at hi
    rw [List.getElem_append_right (by omega)]
    have := hb (i - a.length) (by omega)
    rwa [show o + a.length + (i - a.length) = o + i by omega] at this

omit [NeZero k] in
/-- **The first stage with any widths of the rounds of the header and of the step list
squeezes what the decoder reads**: a round before round `n` has a squeeze, and the decoder
reads block `0` of it; a group has its width. -/
theorem wideGe_stage₁Of {n : ℕ} {ws₀ : List ℕ} (hn : ws₀.length = n)
    (hpos : ∀ w ∈ ws₀, 0 < w) : WideGe G K₀ K₁ n 0 (stage₁Of G K₀ K₁ ws₀) := by
  refine WideGe.append (fun i hi => ?_) (Wide.ge (wide_map _ fun j _ => by
    rw [hn, Nat.zero_add, roundWidth_group]))
  rw [roundWidth, ite_eq_left (by omega)]
  exact hpos _ (List.getElem_mem hi)

/-- **The completed rounds of the same squeezes with other shadows are read alike**, for
widths that are at least those of the rounds: `relFrom_regroup_rust` with `WideGe`. -/
theorem relFrom_regroup_ge (hk : ∀ g, groupWidth G K₀ K₁ g ≤ k) {n o : ℕ} {ws : List ℕ}
    (hW : WideGe G K₀ K₁ n o ws) (sh sh' : List (Fin k → Block)) (bs : List Block)
    (hl : sh.length = sh'.length) :
    RelFrom (RustEq h₁ h₂ K₀ K₁ hq₀ hq₁ n) o (regroup ws sh bs) (regroup ws sh' bs) :=
  Rounds.relFrom_regroup ws o sh sh' bs hl fun i hi _ _ h =>
    rustEq_of_agree hk fun j hj => h j (lt_of_lt_of_le hj (hW i hi))

/-- A squeezed block of a completed wide challenge. -/
theorem blk_fill {v : List Block} (s : Fin k → Block) {j : ℕ} (hj : j < v.length)
    (hjk : j < k) : blk (fill v s) j = v[j] := by
  change v.getD ((Fin.ofNat k j : Fin k) : ℕ) _ = _
  rw [val_ofNat_of_lt k hjk, List.getD_eq_getElem _ _ hj]

/-- The positions of a wide challenge that is completed from `K` squeezes or more do not
read the shadow. -/
theorem loopPos_fill_congr (h q K : ℕ) (hq : q ≤ 2 ^ h) (hK : K ≤ k) {v : List Block}
    (hv : K ≤ v.length) (s s' : Fin k → Block) :
    loopPos h q K hq (fill v s) = loopPos h q K hq (fill v s') :=
  loopPos_congr _ _ _ _ fun i hi => by
    rw [blk_fill s (by omega) (by omega), blk_fill s' (by omega) (by omega)]

/-- **The positions of a wide challenge whose squeezes stopped the loop do not read what
follows them.** After the squeezes `D`, on whose positions the loop has stopped, the blocks
`f` or `f'` and the shadow are not read. -/
theorem loopPos_fill_congr_of_stop (h q K : ℕ) (hq : q ≤ 2 ^ h) (hK : K ≤ k)
    {D f f' : List Block} (hD : D.length ≤ K)
    (hs : posStop q (D.map (posOfBlock h)) = true) (s s' : Fin k → Block) :
    loopPos h q K hq (fill (D ++ f) s) = loopPos h q K hq (fill (D ++ f') s') := by
  have hl : ∀ f : List Block, D.length ≤ (D ++ f).length := fun f => by
    rw [List.length_append]
    omega
  refine loopPos_congr_of_stop h q K hq D.length (fun i hi => ?_) ?_
  · rw [blk_fill s (lt_of_lt_of_le hi (hl f)) (by omega),
      blk_fill s' (lt_of_lt_of_le hi (hl f')) (by omega), List.getElem_append_left hi,
      List.getElem_append_left hi]
  · have e : (List.ofFn fun i : Fin K => posOfBlock h (blk (fill (D ++ f) s) i)).take D.length =
        D.map (posOfBlock h) := by
      refine List.ext_getElem (by simp [hD]) fun i h₁ h₂ => ?_
      rw [List.length_map] at h₂
      rw [List.getElem_take, List.getElem_ofFn, List.getElem_map,
        blk_fill s (lt_of_lt_of_le h₂ (hl f)) (by omega), List.getElem_append_left h₂]
    rw [e]
    exact hs

/-- The wide challenge of the group of the positions of level 0 is read through its set of
positions. -/
theorem rustEq_pos₀ {n i : ℕ} (hi : i = n + (G.lanes₀ + 2)) {c c' : Fin k → Block}
    (h : loopPos h₁ G.queries₀ K₀ hq₀ c = loopPos h₁ G.queries₀ K₀ hq₀ c') :
    RustEq h₁ h₂ K₀ K₁ hq₀ hq₁ n i c c' :=
  ⟨fun _ => by omega, fun g _ hg h₀ _ => absurd (by omega) h₀, fun _ => h, fun _ => by omega⟩

/-- The wide challenge of the group of the positions of level 1 is read through its set of
positions. -/
theorem rustEq_pos₁ {n i : ℕ} (hi : i = n + (G.lanes₀ + G.lanes₁ + 4)) {c c' : Fin k → Block}
    (h : loopPos h₂ G.queries₁ K₁ hq₁ c = loopPos h₂ G.queries₁ K₁ hq₁ c') :
    RustEq h₁ h₂ K₀ K₁ hq₀ hq₁ n i c c' :=
  ⟨fun _ => by omega, fun g _ hg _ h₁ => absurd (by omega) h₁, fun _ => by omega, fun _ => h⟩

/-- **The rounds of the second stage, completed after a stop of its loop.** The squeezes `b₂`
of the stage, on which `stop₂` holds, are completed to the length of the stage by `f` or by
`f'`. The completed rounds are read alike: the points at the switch are squeezed, and the
loop of the positions of level 0 has stopped on squeezed blocks. -/
theorem relFrom_stage₂ (hk : ∀ g, groupWidth G K₀ K₁ g ≤ k) (n : ℕ) {b₂ f f' : List Block}
    {sh sh' : List (Fin k → Block)} (hsh : sh.length = 2) (hsh' : sh'.length = 2)
    (hf : (b₂ ++ f).length = G.switchPins + K₀) (hf' : (b₂ ++ f').length = G.switchPins + K₀)
    (hd : stop₂ G h₁ b₂ = true) :
    RelFrom (RustEq h₁ h₂ K₀ K₁ hq₀ hq₁ n) (n + (G.lanes₀ + 1))
      (regroup (stage₂ G K₀) sh (b₂ ++ f)) (regroup (stage₂ G K₀) sh' (b₂ ++ f')) := by
  obtain ⟨s, u, rfl⟩ := List.length_eq_two.mp hsh
  obtain ⟨s', u', rfl⟩ := List.length_eq_two.mp hsh'
  simp only [stop₂, stageStop, Bool.and_eq_true, decide_eq_true_eq] at hd
  obtain ⟨hsp, hps⟩ := hd
  have hK₀ : K₀ ≤ k := by
    have := hk (G.lanes₀ + 2)
    rwa [groupWidth_pos₀] at this
  have key : ∀ (X : List Block) (s u : Fin k → Block), X.length = G.switchPins + K₀ →
      regroup (stage₂ G K₀) [s, u] X = [fill (X.take G.switchPins) s,
        fill (X.drop G.switchPins) u] := by
    intro X s u hX
    unfold stage₂
    rw [regroup, ite_eq_left (by omega), regroup,
      ite_eq_left (by rw [List.length_drop]; omega),
      List.take_of_length_le (l := X.drop G.switchPins) (by rw [List.length_drop]; omega)]
    rfl
  rw [key _ _ _ hf, key _ _ _ hf', List.take_append_of_le_length hsp,
    List.take_append_of_le_length hsp, List.drop_append_of_le_length hsp,
    List.drop_append_of_le_length hsp]
  refine Rounds.relFrom_cons.mpr ⟨rustEq_of_agree hk fun j hj => ?_,
    Rounds.relFrom_cons.mpr ⟨rustEq_pos₀ (by omega) ?_, Rounds.relFrom_nil _⟩⟩
  · rw [roundWidth_group, groupWidth_switchPoints] at hj
    have hjl : (j : ℕ) < (b₂.take G.switchPins).length := by
      rw [List.length_take]
      omega
    change (b₂.take G.switchPins).getD j _ = (b₂.take G.switchPins).getD j _
    rw [List.getD_eq_getElem _ _ hjl, List.getD_eq_getElem _ _ hjl]
  · refine loopPos_fill_congr_of_stop h₁ G.queries₀ K₀ hq₀ hK₀ ?_ hps u u'
    rw [List.length_append] at hf
    rw [List.length_drop]
    omega

/-- **The round of the positions of level 1, completed after a stop of its loop.** After the
squeezes `Y`, on whose positions the loop has stopped, the round is completed by `f` or by
`f'`. If `Y` holds the `K₁` squeezes of the round, what follows is not in the round. -/
theorem relFrom_pos₁ (hk : ∀ g, groupWidth G K₀ K₁ g ≤ k) (n : ℕ) {Y f f' : List Block}
    {sh sh' : List (Fin k → Block)} (hsh : sh.length = 1) (hsh' : sh'.length = 1)
    (hf : f.length = f'.length)
    (hs : posStop G.queries₁ (Y.map (posOfBlock h₂)) = true) :
    RelFrom (RustEq h₁ h₂ K₀ K₁ hq₀ hq₁ n) (n + (G.lanes₀ + G.lanes₁ + 4))
      (regroup [K₁] sh (Y ++ f)) (regroup [K₁] sh' (Y ++ f')) := by
  obtain ⟨u, rfl⟩ := List.length_eq_one_iff.mp hsh
  obtain ⟨u', rfl⟩ := List.length_eq_one_iff.mp hsh'
  have hK₁ : K₁ ≤ k := by
    have := hk (G.lanes₀ + G.lanes₁ + 4)
    rwa [groupWidth_pos₁] at this
  have hl : (Y ++ f').length = (Y ++ f).length := by
    rw [List.length_append, List.length_append, hf]
  rw [regroup, regroup, hl]
  by_cases hw : K₁ ≤ (Y ++ f).length
  · rw [ite_eq_left hw, ite_eq_left hw]
    refine Rounds.relFrom_cons.mpr ⟨rustEq_pos₁ rfl ?_, ?_⟩
    · by_cases hY : K₁ ≤ Y.length
      · rw [List.take_append_of_le_length hY, List.take_append_of_le_length hY]
        exact loopPos_fill_congr _ _ _ _ hK₁ (by rw [List.length_take]; omega) u u'
      · rw [List.take_append, List.take_append, List.take_of_length_le (by omega)]
        exact loopPos_fill_congr_of_stop h₂ G.queries₁ K₁ hq₁ hK₁ (by omega) hs u u'
    · cases Y ++ f <;> cases Y ++ f' <;> exact Rounds.relFrom_nil _
  · rw [ite_eq_right hw, ite_eq_right hw]
    exact Rounds.relFrom_nil _

/-- **The rounds of the third stage, completed after a stop of its loop.** After the squeezes
`Y`, which hold the field coins of the stage and positions on which the loop has stopped, the
stage is completed by `f` or by `f'`. -/
theorem relFrom_stage₃ (hk : ∀ g, groupWidth G K₀ K₁ g ≤ k) (n : ℕ) {Y f f' : List Block}
    {sh sh' : List (Fin k → Block)} (hsh : sh.length = G.lanes₁ + 2)
    (hsh' : sh'.length = G.lanes₁ + 2) (hf : f.length = f'.length)
    (hF : (fields₃ G K₀ K₁).sum ≤ Y.length)
    (hs : posStop G.queries₁ ((Y.drop (fields₃ G K₀ K₁).sum).map (posOfBlock h₂)) = true) :
    RelFrom (RustEq h₁ h₂ K₀ K₁ hq₀ hq₁ n) (n + (G.lanes₀ + 3))
      (regroup (stage₃ G K₀ K₁) sh (Y ++ f)) (regroup (stage₃ G K₀ K₁) sh' (Y ++ f')) := by
  have e : ∀ f : List Block, Y ++ f = Y.take (fields₃ G K₀ K₁).sum ++
      (Y.drop (fields₃ G K₀ K₁).sum ++ f) := fun f => by
    rw [← List.append_assoc, List.take_append_drop]
  have hY : (fields₃ G K₀ K₁).sum = (Y.take (fields₃ G K₀ K₁).sum).length := by
    rw [List.length_take]
    omega
  have hlen := length_fields₃ (G := G) (K₀ := K₀) (K₁ := K₁)
  have ht : ∀ s : List (Fin k → Block), s.length = G.lanes₁ + 2 →
      (s.take (fields₃ G K₀ K₁).length).length = (fields₃ G K₀ K₁).length := fun s hs => by
    rw [List.length_take]
    omega
  unfold stage₃
  rw [e f, e f', ← List.take_append_drop (fields₃ G K₀ K₁).length sh,
    ← List.take_append_drop (fields₃ G K₀ K₁).length sh',
    Rounds.regroup_append _ _ _ _ _ _ hY (ht _ hsh),
    Rounds.regroup_append _ _ _ _ _ _ hY (ht _ hsh')]
  refine Rounds.RelFrom.append (relFrom_regroup_rust hk (wide_fields₃ n) _ _ _
    ((ht _ hsh).trans (ht _ hsh').symm)) ?_
  rw [Rounds.length_regroup _ _ _ hY (ht _ hsh), hlen,
    show n + (G.lanes₀ + 3) + (G.lanes₁ + 1) = n + (G.lanes₀ + G.lanes₁ + 4) by omega]
  exact relFrom_pos₁ hk n (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)
    hf hs

omit [NeZero k] in
/-- A stage with all its squeezes is not completed by its shadow tape. -/
theorem completeTape_of_le {m : ℕ} (t : Fin m → Block) {b : List Block} (h : m ≤ b.length) :
    completeTape t b = b := by
  unfold completeTape
  rw [List.drop_of_length_le (by rw [List.length_ofFn]; exact h), List.append_nil]

omit [NeZero k] in
/-- A stage with fewer squeezes than its tape is completed to the length of the tape. -/
theorem length_completeTape_of_le {m : ℕ} (t : Fin m → Block) {b : List Block}
    (h : b.length ≤ m) : (completeTape t b).length = m := by
  unfold completeTape
  rw [List.length_append, List.length_drop, List.length_ofFn]
  omega

/-- The stop rule of a loop still holds with more squeezes in front. -/
theorem posStop_drop_append (q F : ℕ) (pos : Block → Fin (2 ^ h₂)) (E₀ b : List Block)
    (h : posStop q ((b.drop F).map pos) = true) :
    posStop q (((E₀ ++ b).drop F).map pos) = true := by
  unfold posStop at h ⊢
  rw [decide_eq_true_eq] at h ⊢
  have hsub : b.drop F ⊆ (E₀ ++ b).drop F := by
    rw [List.drop_append]
    exact fun y hy => List.mem_append_right _
      ((List.drop_sublist_drop_left b (Nat.sub_le F E₀.length)).subset hy)
  exact h.trans (Finset.card_le_card fun y hy =>
    List.mem_toFinset.mpr (List.map_subset _ hsub (List.mem_toFinset.mp hy)))

/-- **The rounds of the third stage of a run, completed after a stop of its loop.** The
squeezes `b₃` of the third chain, on which `stop₃` holds, are completed by the shadow tape
`t₃` or `s₃`. The squeezes `E₀` in front are those of the second chain after its cap, if it
ran past it. -/
theorem relFrom_stage₃_run (hk : ∀ g, groupWidth G K₀ K₁ g ≤ k) (n : ℕ) (E₀ b₃ : List Block)
    (t₃ s₃ : Fin (stage₃ G K₀ K₁).sum → Block) {sh sh' : List (Fin k → Block)}
    (hsh : sh.length = G.lanes₁ + 2) (hsh' : sh'.length = G.lanes₁ + 2)
    (hd : stop₃ G K₀ K₁ h₂ b₃ = true) :
    RelFrom (RustEq h₁ h₂ K₀ K₁ hq₀ hq₁ n) (n + (G.lanes₀ + 3))
      (regroup (stage₃ G K₀ K₁) sh (E₀ ++ completeTape t₃ b₃))
      (regroup (stage₃ G K₀ K₁) sh' (E₀ ++ completeTape s₃ b₃)) := by
  simp only [stop₃, stageStop, Bool.and_eq_true, decide_eq_true_eq] at hd
  obtain ⟨hF, hps⟩ := hd
  unfold completeTape
  rw [← List.append_assoc, ← List.append_assoc]
  exact relFrom_stage₃ hk n hsh hsh'
    (by rw [List.length_drop, List.length_drop, List.length_ofFn, List.length_ofFn])
    (by rw [List.length_append]; omega) (posStop_drop_append _ _ _ E₀ b₃ hps)

/-- The completed rounds of the three stages are read alike, if those of each stage are.

Here the first stage has any widths `ws₁` with one round for each of the `n` rounds of the
header and of the step list and for each group (`hl₁`), each round squeezing at least what the
decoder reads of it (`hW₁`). `relFrom_three` is the case `stage₁ G K₀ K₁ n`. -/
theorem relFrom_three_of (hk : ∀ g, groupWidth G K₀ K₁ g ≤ k) (n : ℕ)
    {ws₁ : List ℕ} (hl₁ : ws₁.length = n + (G.lanes₀ + 1)) (hW₁ : WideGe G K₀ K₁ n 0 ws₁)
    {sh sh' : List (Fin k → Block)}
    (hsh : sh.length = (ws₁ ++ stage₂ G K₀ ++ stage₃ G K₀ K₁).length)
    (hsh' : sh'.length = (ws₁ ++ stage₂ G K₀ ++ stage₃ G K₀ K₁).length)
    {b₁ X X' Y Y' : List Block} (hb₁ : (ws₁).sum = b₁.length)
    (hX : (stage₂ G K₀).sum = X.length) (hX' : (stage₂ G K₀).sum = X'.length)
    (H₂ : ∀ s s' : List (Fin k → Block), s.length = 2 → s'.length = 2 →
      RelFrom (RustEq h₁ h₂ K₀ K₁ hq₀ hq₁ n) (n + (G.lanes₀ + 1))
        (regroup (stage₂ G K₀) s X) (regroup (stage₂ G K₀) s' X'))
    (H₃ : ∀ s s' : List (Fin k → Block), s.length = G.lanes₁ + 2 → s'.length = G.lanes₁ + 2 →
      RelFrom (RustEq h₁ h₂ K₀ K₁ hq₀ hq₁ n) (n + (G.lanes₀ + 3))
        (regroup (stage₃ G K₀ K₁) s Y) (regroup (stage₃ G K₀ K₁) s' Y')) :
    RelFrom (RustEq h₁ h₂ K₀ K₁ hq₀ hq₁ n) 0
      (regroup (ws₁ ++ stage₂ G K₀ ++ stage₃ G K₀ K₁) sh (b₁ ++ X ++ Y))
      (regroup (ws₁ ++ stage₂ G K₀ ++ stage₃ G K₀ K₁) sh' (b₁ ++ X' ++ Y')) := by
  have hl₁ := hl₁
  have hl₂ : (stage₂ G K₀).length = 2 := rfl
  have hl₃ := length_stage₃ G K₀ K₁
  have hlen : ∀ s : List (Fin k → Block),
      s.length = (ws₁ ++ stage₂ G K₀ ++ stage₃ G K₀ K₁).length →
      (s.take (ws₁).length).length = (ws₁).length ∧
      ((s.drop (ws₁).length).take (stage₂ G K₀).length).length = 2 ∧
      ((s.drop (ws₁).length).drop (stage₂ G K₀).length).length =
        G.lanes₁ + 2 := by
    intro s hs
    rw [List.length_append, List.length_append, hl₁, hl₂, hl₃] at hs
    rw [List.length_take, List.length_take, List.length_drop, List.length_drop,
      List.length_drop, hl₁, hl₂]
    omega
  obtain ⟨u₁, u₂, u₃⟩ := hlen sh hsh
  obtain ⟨v₁, v₂, v₃⟩ := hlen sh' hsh'
  rw [Rounds.regroup_append₃ _ _ _ sh b₁ X Y hsh hb₁ hX,
    Rounds.regroup_append₃ _ _ _ sh' b₁ X' Y' hsh' hb₁ hX']
  refine Rounds.RelFrom.append (Rounds.RelFrom.append
    (relFrom_regroup_ge hk hW₁ _ _ _ (u₁.trans v₁.symm)) ?_) ?_
  · have e : 0 + (regroup (ws₁) (sh.take (ws₁).length) b₁).length =
        n + (G.lanes₀ + 1) := by
      rw [Rounds.length_regroup _ _ _ hb₁ u₁, hl₁, Nat.zero_add]
    rw [e]
    exact H₂ _ _ u₂ v₂
  · have e : 0 + (regroup (ws₁) (sh.take (ws₁).length) b₁ ++
        regroup (stage₂ G K₀)
          ((sh.drop (ws₁).length).take (stage₂ G K₀).length) X).length =
        n + (G.lanes₀ + 3) := by
      rw [List.length_append, Rounds.length_regroup _ _ _ hb₁ u₁,
        Rounds.length_regroup _ _ _ hX u₂, hl₁, hl₂]
      omega
    rw [e]
    exact H₃ _ _ u₃ v₃

/-- The completed rounds of the three stages are read alike, if those of each stage are. -/
theorem relFrom_three (hk : ∀ g, groupWidth G K₀ K₁ g ≤ k) (n : ℕ)
    {sh sh' : List (Fin k → Block)}
    (hsh : sh.length = (stage₁ G K₀ K₁ n ++ stage₂ G K₀ ++ stage₃ G K₀ K₁).length)
    (hsh' : sh'.length = (stage₁ G K₀ K₁ n ++ stage₂ G K₀ ++ stage₃ G K₀ K₁).length)
    {b₁ X X' Y Y' : List Block} (hb₁ : (stage₁ G K₀ K₁ n).sum = b₁.length)
    (hX : (stage₂ G K₀).sum = X.length) (hX' : (stage₂ G K₀).sum = X'.length)
    (H₂ : ∀ s s' : List (Fin k → Block), s.length = 2 → s'.length = 2 →
      RelFrom (RustEq h₁ h₂ K₀ K₁ hq₀ hq₁ n) (n + (G.lanes₀ + 1))
        (regroup (stage₂ G K₀) s X) (regroup (stage₂ G K₀) s' X'))
    (H₃ : ∀ s s' : List (Fin k → Block), s.length = G.lanes₁ + 2 → s'.length = G.lanes₁ + 2 →
      RelFrom (RustEq h₁ h₂ K₀ K₁ hq₀ hq₁ n) (n + (G.lanes₀ + 3))
        (regroup (stage₃ G K₀ K₁) s Y) (regroup (stage₃ G K₀ K₁) s' Y')) :
    RelFrom (RustEq h₁ h₂ K₀ K₁ hq₀ hq₁ n) 0
      (regroup (stage₁ G K₀ K₁ n ++ stage₂ G K₀ ++ stage₃ G K₀ K₁) sh (b₁ ++ X ++ Y))
      (regroup (stage₁ G K₀ K₁ n ++ stage₂ G K₀ ++ stage₃ G K₀ K₁) sh' (b₁ ++ X' ++ Y')) :=
  relFrom_three_of hk n (length_stage₁ G K₀ K₁ n) (wide_stage₁ n).ge hsh hsh' hb₁ hX hX' H₂ H₃

/-- **The completed rounds of a run that reaches the first opening.** The second chain ended
at a stop of its loop or after all its squeezes (`hend`); its squeezes `b₂` are completed by the
shadow tape `t₂` or `s₂`, and the rounds have the shadows `sh` or `sh'`. If the rounds of the
third stage are read alike after any squeezes `E₀` in front (`H₃`), all the completed rounds
are read alike.

Here the first stage has any widths `ws₁` with one round for each of the `n` rounds of the
header and of the step list and for each group (`hl₁`), each round squeezing at least what the
decoder reads of it (`hW₁`). `relFrom_run` is the case `stage₁ G K₀ K₁ n`. -/
theorem relFrom_run_of (hk : ∀ g, groupWidth G K₀ K₁ g ≤ k) (n : ℕ)
    {ws₁ : List ℕ} (hl₁ : ws₁.length = n + (G.lanes₀ + 1)) (hW₁ : WideGe G K₀ K₁ n 0 ws₁)
    {sh sh' : List (Fin k → Block)}
    (hsh : sh.length = (ws₁ ++ stage₂ G K₀ ++ stage₃ G K₀ K₁).length)
    (hsh' : sh'.length = (ws₁ ++ stage₂ G K₀ ++ stage₃ G K₀ K₁).length)
    {b₁ b₂ Y Y' : List Block} (t₂ s₂ : Fin (stage₂ G K₀).sum → Block)
    (hb₁ : b₁.length = (ws₁).sum)
    (hend : stop₂ G h₁ b₂ = true ∨ b₂.length = (stage₂ G K₀).sum)
    (H₃ : ∀ (E₀ : List Block) (s s' : List (Fin k → Block)), s.length = G.lanes₁ + 2 →
      s'.length = G.lanes₁ + 2 →
      RelFrom (RustEq h₁ h₂ K₀ K₁ hq₀ hq₁ n) (n + (G.lanes₀ + 3))
        (regroup (stage₃ G K₀ K₁) s (E₀ ++ Y)) (regroup (stage₃ G K₀ K₁) s' (E₀ ++ Y'))) :
    RelFrom (RustEq h₁ h₂ K₀ K₁ hq₀ hq₁ n) 0
      (regroup (ws₁ ++ stage₂ G K₀ ++ stage₃ G K₀ K₁) sh
        (b₁ ++ completeTape t₂ b₂ ++ Y))
      (regroup (ws₁ ++ stage₂ G K₀ ++ stage₃ G K₀ K₁) sh'
        (b₁ ++ completeTape s₂ b₂ ++ Y')) := by
  have hN : (stage₂ G K₀).sum = G.switchPins + K₀ := by simp [stage₂]
  by_cases hlen : (stage₂ G K₀).sum ≤ b₂.length
  · rw [completeTape_of_le t₂ hlen, completeTape_of_le s₂ hlen]
    have e : ∀ Z : List Block, b₁ ++ b₂ ++ Z =
        b₁ ++ b₂.take (stage₂ G K₀).sum ++ (b₂.drop (stage₂ G K₀).sum ++ Z) := fun Z => by
      rw [List.append_assoc b₁ (b₂.take _), ← List.append_assoc (b₂.take _),
        List.take_append_drop, List.append_assoc]
    have hX : (stage₂ G K₀).sum = (b₂.take (stage₂ G K₀).sum).length := by
      rw [List.length_take]
      omega
    rw [e Y, e Y']
    exact relFrom_three_of hk n hl₁ hW₁ hsh hsh' hb₁.symm hX hX
      (fun s s' hs hs' => relFrom_regroup_rust hk (wide_stage₂ n) _ _ _ (hs.trans hs'.symm))
      (H₃ _)
  · have hd : stop₂ G h₁ b₂ = true := hend.resolve_right fun h => hlen h.ge
    have hX : ∀ t : Fin (stage₂ G K₀).sum → Block,
        (stage₂ G K₀).sum = (completeTape t b₂).length := fun t =>
      (length_completeTape_of_le t (by omega)).symm
    exact relFrom_three_of hk n hl₁ hW₁ hsh hsh' hb₁.symm (hX t₂) (hX s₂)
      (fun s s' hs hs' => relFrom_stage₂ hk n hs hs' (by rw [← hN]; exact (hX t₂).symm)
        (by rw [← hN]; exact (hX s₂).symm) hd)
      (fun s s' hs hs' => H₃ [] s s' hs hs')

/-- **The completed rounds of a run that reaches the first opening.** The second chain ended
at a stop of its loop or after all its squeezes (`hend`); its squeezes `b₂` are completed by the
shadow tape `t₂` or `s₂`, and the rounds have the shadows `sh` or `sh'`. If the rounds of the
third stage are read alike after any squeezes `E₀` in front (`H₃`), all the completed rounds
are read alike. -/
theorem relFrom_run (hk : ∀ g, groupWidth G K₀ K₁ g ≤ k) (n : ℕ)
    {sh sh' : List (Fin k → Block)}
    (hsh : sh.length = (stage₁ G K₀ K₁ n ++ stage₂ G K₀ ++ stage₃ G K₀ K₁).length)
    (hsh' : sh'.length = (stage₁ G K₀ K₁ n ++ stage₂ G K₀ ++ stage₃ G K₀ K₁).length)
    {b₁ b₂ Y Y' : List Block} (t₂ s₂ : Fin (stage₂ G K₀).sum → Block)
    (hb₁ : b₁.length = (stage₁ G K₀ K₁ n).sum)
    (hend : stop₂ G h₁ b₂ = true ∨ b₂.length = (stage₂ G K₀).sum)
    (H₃ : ∀ (E₀ : List Block) (s s' : List (Fin k → Block)), s.length = G.lanes₁ + 2 →
      s'.length = G.lanes₁ + 2 →
      RelFrom (RustEq h₁ h₂ K₀ K₁ hq₀ hq₁ n) (n + (G.lanes₀ + 3))
        (regroup (stage₃ G K₀ K₁) s (E₀ ++ Y)) (regroup (stage₃ G K₀ K₁) s' (E₀ ++ Y'))) :
    RelFrom (RustEq h₁ h₂ K₀ K₁ hq₀ hq₁ n) 0
      (regroup (stage₁ G K₀ K₁ n ++ stage₂ G K₀ ++ stage₃ G K₀ K₁) sh
        (b₁ ++ completeTape t₂ b₂ ++ Y))
      (regroup (stage₁ G K₀ K₁ n ++ stage₂ G K₀ ++ stage₃ G K₀ K₁) sh'
        (b₁ ++ completeTape s₂ b₂ ++ Y')) :=
  relFrom_run_of hk n (length_stage₁ G K₀ K₁ n) (wide_stage₁ n).ge hsh hsh' t₂ s₂ hb₁ hend H₃

/-- **The completed rounds of the first two stages of a run that reaches the first
opening**, for the widths of these two stages alone.

Here the first stage has any widths `ws₁` with one round for each of the `n` rounds of the
header and of the step list and for each group (`hl₁`), each round squeezing at least what the
decoder reads of it (`hW₁`). `relFrom_run₁₂` is the case `stage₁ G K₀ K₁ n`. -/
theorem relFrom_run₁₂_of (hk : ∀ g, groupWidth G K₀ K₁ g ≤ k) (n : ℕ)
    {ws₁ : List ℕ} (hl₁ : ws₁.length = n + (G.lanes₀ + 1)) (hW₁ : WideGe G K₀ K₁ n 0 ws₁)
    {sh sh' : List (Fin k → Block)}
    (hsh : sh.length = (ws₁ ++ stage₂ G K₀).length)
    (hsh' : sh'.length = (ws₁ ++ stage₂ G K₀).length)
    {b₁ b₂ : List Block} (t₂ s₂ : Fin (stage₂ G K₀).sum → Block)
    (hb₁ : b₁.length = (ws₁).sum)
    (hend : stop₂ G h₁ b₂ = true ∨ b₂.length = (stage₂ G K₀).sum) :
    RelFrom (RustEq h₁ h₂ K₀ K₁ hq₀ hq₁ n) 0
      (regroup (ws₁ ++ stage₂ G K₀) sh (b₁ ++ completeTape t₂ b₂))
      (regroup (ws₁ ++ stage₂ G K₀) sh' (b₁ ++ completeTape s₂ b₂)) := by
  have hN : (stage₂ G K₀).sum = G.switchPins + K₀ := by simp [stage₂]
  by_cases hlen : (stage₂ G K₀).sum ≤ b₂.length
  · rw [completeTape_of_le t₂ hlen, completeTape_of_le s₂ hlen]
    exact relFrom_regroup_ge hk (hW₁.append (by
      rw [hl₁, Nat.zero_add]
      exact (wide_stage₂ n).ge)) _ _ _ (hsh.trans hsh'.symm)
  · have hd : stop₂ G h₁ b₂ = true := hend.resolve_right fun h => hlen h.ge
    have hl₁ := hl₁
    have hl₂ : (stage₂ G K₀).length = 2 := rfl
    rw [List.length_append, hl₁, hl₂] at hsh hsh'
    have ht : ∀ s : List (Fin k → Block), s.length = n + (G.lanes₀ + 1) + 2 →
        (s.take (ws₁).length).length = (ws₁).length ∧
        (s.drop (ws₁).length).length = 2 := fun s hs => by
      rw [List.length_take, List.length_drop, hl₁]
      omega
    have hX : ∀ t : Fin (stage₂ G K₀).sum → Block,
        (completeTape t b₂).length = G.switchPins + K₀ := fun t => by
      rw [← hN]
      exact length_completeTape_of_le t (by omega)
    rw [← List.take_append_drop (ws₁).length sh,
      ← List.take_append_drop (ws₁).length sh',
      Rounds.regroup_append _ _ _ _ _ _ hb₁.symm (ht _ hsh).1,
      Rounds.regroup_append _ _ _ _ _ _ hb₁.symm (ht _ hsh').1]
    refine Rounds.RelFrom.append (relFrom_regroup_ge hk hW₁ _ _ _
      ((ht _ hsh).1.trans (ht _ hsh').1.symm)) ?_
    have e : 0 + (regroup (ws₁) (sh.take (ws₁).length) b₁).length =
        n + (G.lanes₀ + 1) := by
      rw [Rounds.length_regroup _ _ _ hb₁.symm (ht _ hsh).1, hl₁, Nat.zero_add]
    rw [e]
    exact relFrom_stage₂ hk n (ht _ hsh).2 (ht _ hsh').2 (hX t₂) (hX s₂) hd

/-- **The completed rounds of the first two stages of a run that reaches the first
opening**, for the widths of these two stages alone. -/
theorem relFrom_run₁₂ (hk : ∀ g, groupWidth G K₀ K₁ g ≤ k) (n : ℕ)
    {sh sh' : List (Fin k → Block)}
    (hsh : sh.length = (stage₁ G K₀ K₁ n ++ stage₂ G K₀).length)
    (hsh' : sh'.length = (stage₁ G K₀ K₁ n ++ stage₂ G K₀).length)
    {b₁ b₂ : List Block} (t₂ s₂ : Fin (stage₂ G K₀).sum → Block)
    (hb₁ : b₁.length = (stage₁ G K₀ K₁ n).sum)
    (hend : stop₂ G h₁ b₂ = true ∨ b₂.length = (stage₂ G K₀).sum) :
    RelFrom (RustEq h₁ h₂ K₀ K₁ hq₀ hq₁ n) 0
      (regroup (stage₁ G K₀ K₁ n ++ stage₂ G K₀) sh (b₁ ++ completeTape t₂ b₂))
      (regroup (stage₁ G K₀ K₁ n ++ stage₂ G K₀) sh' (b₁ ++ completeTape s₂ b₂)) :=
  relFrom_run₁₂_of hk n (length_stage₁ G K₀ K₁ n) (wide_stage₁ n).ge hsh hsh' t₂ s₂ hb₁ hend

end Stages

end RustDecoder

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder
open Rounds (regroup RelFrom)

section CodedRuns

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
  (Src : Source p Fp Fq2 Stmt Hd (Fin G.pins → F128)) (cnt : CoinCode → ℕ)
  (dec : (c : CoinCode) → (Fin (cnt c) → Block) → (sorts Fp Fq2).Coin c)

local notation "ℰ" => codedDecoder (Fp := Fp) R β k h₁ h₂ K₀ K₁ hq₀ hq₁ cnt dec p

local notation "𝒦" => rustCode (Hd := Hd) (G := G) β k h₁ h₂ K₀ K₁ hq₀ hq₁

set_option quotPrecheck false in
local notation "𝒲" => stage₁ G K₀ K₁ (R.nh + (ℰ).np) ++ stage₂ G K₀ ++ stage₃ G K₀ K₁

section AnyWidths

variable {ws₁ : List ℕ}

set_option quotPrecheck false in
/-- The widths of the three stages, for any widths `ws₁` of the first. -/
local notation "𝒱" => ws₁ ++ stage₂ G K₀ ++ stage₃ G K₀ K₁

-- `Decoder.np` is a number of rounds that `whnf` would compute from the schedule each time it
-- meets the widths `𝒱`; the proof never needs its value.
variable [chk : PublicCheck S] in
attribute [local irreducible] Decoder.np in
/-- **The parts of the hashed prover of `codedDecoder` do not read the shadow blocks**, for
any codes and the check of any `PublicCheck`. The parts of the prover and the rules, for
`codedDecoder cnt dec`, `rustCode`, the widths `stage₁`, `stage₂`, `stage₃` and the stop rules
`stop₂`, `stop₃`, agree in two states with the same tape `ω` of the model and pads, whatever
the wide shadows and the shadow tapes are. `sq_loopParts_rust_chk` is the case of
`rustDecoder`.

Here the first stage has any widths `ws₁`, with one round for each round of the header and of
the step list and for each group (`hl₁`), each round squeezing at least what the decoder reads
of it (`hW₁`). `sq_loopParts_coded_chk` is the case `stage₁`. A block that a round squeezes
beyond those is a block of the game that no part of the prover reads. -/
theorem sq_loopParts_coded_chk_of (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin G.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop) (hq : 0 < G.queries₁)
    (hk : ∀ g, groupWidth G K₀ K₁ g ≤ k)
    (hl₁ : ws₁.length = R.nh + (ℰ).np + (G.lanes₀ + 1))
    (hW₁ : WideGe G K₀ K₁ (R.nh + (ℰ).np) 0 ws₁) (x : Stmt) (w : Wit)
    (ω : ProverTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128))
    (a a' : Fin (𝒱).length → Fin k → Block) (t₂ s₂ : Fin (stage₂ G K₀).sum → Block)
    (t₃ s₃ : Fin (stage₃ G K₀ K₁).sum → Block) :
    LoopParts (optSer ser) (optSer serO)
      (sqOpened₁ ℰ 𝒦 (ws₁) (stage₂ G K₀) x)
      (fun _ _ _ z => lastOpenedOf 𝒦 (firstLeaf h₁ h₂) z)
      (((wideLayoutChk (P := P) ℰ Why D piv Src Cm M₀ Sat).prover x w).squeeze
        ((wideLayoutChk (P := P) ℰ Why D piv Src Cm M₀ Sat).halt x) 𝒱)
      (fun ω => wideRows₁ (header := header) Why D Src Cm M₀ 𝒦 x w ω.1)
      (sqRows₂ (P := P) ℰ Why D Src Cm M₀ 𝒦 (ws₁) (stage₂ G K₀)
        (stage₃ G K₀ K₁) x w)
      (ws₁).sum (stage₂ G K₀).sum (stage₃ G K₀ K₁).sum
      Rounds.flagStop (stop₂ G h₁) (stop₃ G K₀ K₁ h₂) ((ω, a), t₂, t₃) ((ω, a'), s₂, s₃) := by
  -- The game of the squeezes, and what it reads of two lists of blocks.
  let Gs := ((wideLayoutChk (P := P) ℰ Why D piv Src Cm M₀ Sat).prover x w).squeeze
    ((wideLayoutChk (P := P) ℰ Why D piv Src Cm M₀ Sat).halt x) 𝒱
  have hsh : (List.ofFn a).length = (List.ofFn a').length := by
    rw [List.length_ofFn, List.length_ofFn]
  have hmsg : ∀ L L' : List Block, L.length = L'.length →
      RelFrom (RustEq h₁ h₂ K₀ K₁ hq₀ hq₁ (R.nh + (ℰ).np)) 0
        (regroup 𝒱 (List.ofFn a) L) (regroup 𝒱 (List.ofFn a') L') →
      Gs.msg (ω, a) L = Gs.msg (ω, a') L' := fun L L' hL hrel =>
    (sameReads_of_relFrom_coded R β k h₁ h₂ K₀ K₁ hq₀ hq₁ p cnt dec hrel).squeezeL_msg_eq_chk D
      piv Src Cm M₀ Sat 𝒱 hL x w ω
  have hflag : ∀ L L' : List Block, L.length = L'.length →
      RelFrom (RustEq h₁ h₂ K₀ K₁ hq₀ hq₁ (R.nh + (ℰ).np)) 0
        (regroup 𝒱 (List.ofFn a) L) (regroup 𝒱 (List.ofFn a') L') →
      Rounds.flagStop (Gs.rounds (ω, a) [] L) = Rounds.flagStop (Gs.rounds (ω, a') [] L') :=
    fun L L' hL hrel => Rounds.Prover.flagStop_rounds_congr Gs Gs (ω, a) (ω, a') hL fun j =>
      hmsg _ _ (by rw [List.length_take, List.length_take, hL]) (hrel.regroup_take hsh hL j)
  have hlast : ∀ L L' : List Block,
      RelFrom (RustEq h₁ h₂ K₀ K₁ hq₀ hq₁ (R.nh + (ℰ).np)) 0
        (regroup 𝒱 (List.ofFn a) L) (regroup 𝒱 (List.ofFn a') L') →
      lastOpenedOf 𝒦 (firstLeaf h₁ h₂) (Gs.last (ω, a) L) =
        lastOpenedOf 𝒦 (firstLeaf h₁ h₂) (Gs.last (ω, a') L') := fun L L' hrel =>
    (sameRead_of_relFrom_coded R β k h₁ h₂ K₀ K₁ hq₀ hq₁ p cnt dec hrel).lastOpened_eq_chk D
      (tableModel P Cm Src M₀) piv Sat (firstLeaf h₁ h₂) x w ω
  -- The same blocks with the two wide shadows.
  have hA : ∀ bs : List Block, RelFrom (RustEq h₁ h₂ K₀ K₁ hq₀ hq₁ (R.nh + (ℰ).np)) 0
      (regroup 𝒱 (List.ofFn a) bs) (regroup 𝒱 (List.ofFn a') bs) := fun bs =>
    relFrom_regroup_ge hk ((hW₁.append (by
      rw [hl₁, Nat.zero_add]
      exact (wide_stage₂ _).ge)).append (by
      rw [List.length_append, hl₁, Nat.zero_add]
      exact (wide_stage₃ _).ge)) _ _ bs hsh
  have hm : ∀ bs : List Block, Gs.msg (ω, a) bs = Gs.msg (ω, a') bs := fun bs =>
    hmsg bs bs rfl (hA bs)
  have hrounds : ∀ bs : List Block, Gs.rounds (ω, a) [] bs = Gs.rounds (ω, a') [] bs :=
    fun bs => Rounds.Prover.rounds_congr Gs Gs (ω, a) (ω, a') hm [] bs
  -- The blocks of a run that reaches the first opening.
  have hlenT : ∀ b₂ : List Block,
      (completeTape t₂ b₂).length = (completeTape s₂ b₂).length := fun b₂ => by
    simp [completeTape]
  have hlenT₃ : ∀ b₃ : List Block,
      (completeTape t₃ b₃).length = (completeTape s₃ b₃).length := fun b₃ => by
    simp [completeTape]
  have hB : ∀ b₁ b₂ : List Block,
      (loopRules Gs (ws₁).sum (stage₂ G K₀).sum
        (stage₃ G K₀ K₁).sum Rounds.flagStop (stop₂ G h₁) (stop₃ G K₀ K₁ h₂)).Reach₂
          ((ω, a), t₂, t₃) b₁ b₂ →
      ∀ r : List Block, RelFrom (RustEq h₁ h₂ K₀ K₁ hq₀ hq₁ (R.nh + (ℰ).np)) 0
        (regroup 𝒱 (List.ofFn a) (b₁ ++ completeTape t₂ b₂ ++ r))
        (regroup 𝒱 (List.ofFn a') (b₁ ++ completeTape s₂ b₂ ++ r)) := fun b₁ b₂ hr r =>
    relFrom_run_of hk _ hl₁ hW₁ List.length_ofFn List.length_ofFn t₂ s₂ (loopRules_reach₂ hr).1
      (loopRules_reach₂ hr).2 fun E₀ s s' hs hs' =>
        relFrom_regroup_rust hk (wide_stage₃ _) _ _ _ (hs.trans hs'.symm)
  have hlenB : ∀ b₁ b₂ r : List Block, (b₁ ++ completeTape t₂ b₂ ++ r).length =
      (b₁ ++ completeTape s₂ b₂ ++ r).length := fun b₁ b₂ r => by
    rw [List.length_append, List.length_append, List.length_append, List.length_append,
      hlenT]
  have hstop : ∀ b₁ b₂ : List Block,
      (loopRules Gs (ws₁).sum (stage₂ G K₀).sum
        (stage₃ G K₀ K₁).sum Rounds.flagStop (stop₂ G h₁) (stop₃ G K₀ K₁ h₂)).Reach₂
          ((ω, a), t₂, t₃) b₁ b₂ →
      ∀ b₃ : List Block,
        Rounds.flagStop (Gs.rounds (ω, a) [] (b₁ ++ completeTape t₂ b₂ ++ b₃)) =
          Rounds.flagStop (Gs.rounds (ω, a') [] (b₁ ++ completeTape s₂ b₂ ++ b₃)) :=
    fun b₁ b₂ hr b₃ => hflag _ _ (hlenB b₁ b₂ b₃) (hB b₁ b₂ hr b₃)
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun b₁ b₂ hr => ?_, fun b₁ b₂ hr => ?_,
    fun b₁ b₂ hr => ?_, fun b₁ b₂ b₃ hr he => ?_⟩
  · -- The columns of the second tree.
    funext b₁
    exact (sameRead_of_relFrom_coded R β k h₁ h₂ K₀ K₁ hq₀ hq₁ p cnt dec
      (relFrom_regroup_ge hk hW₁ _ _ b₁
        (by rw [List.length_take, List.length_take, hsh]))).wideRows₂_eq D Src Cm M₀ x w ω
  · funext bs
    exact congrArg (optSer ser) (hm bs)
  · funext b₁ bs
    exact congrArg (optSer ser) (hm (b₁ ++ bs))
  · funext b₁
    exact congrArg Rounds.flagStop (hrounds b₁)
  · funext b₁
    exact congrArg (fun t => !Rounds.flagStop t) (hrounds b₁)
  · funext b₁ b₂
    exact congrArg (fun t => Rounds.flagStop t || stop₂ G h₁ b₂) (hrounds (b₁ ++ b₂))
  · funext b₁ b₂
    exact congrArg (fun t => !Rounds.flagStop t) (hrounds (b₁ ++ b₂))
  · -- The positions of the first opening.
    change sqOpened₁ ℰ 𝒦 _ _ x (Gs.rounds (ω, a) [] b₁)
        (Gs.rounds (ω, a) b₁ (completeTape t₂ b₂)) =
      sqOpened₁ ℰ 𝒦 _ _ x (Gs.rounds (ω, a') [] b₁)
        (Gs.rounds (ω, a') b₁ (completeTape s₂ b₂))
    unfold sqOpened₁
    rw [List.map_append, List.map_append, Rounds.Prover.map_snd_rounds,
      Rounds.Prover.map_snd_rounds, Rounds.Prover.map_snd_rounds,
      Rounds.Prover.map_snd_rounds]
    exact (sameRead_of_relFrom_coded R β k h₁ h₂ K₀ K₁ hq₀ hq₁ p cnt dec
      (relFrom_run₁₂_of hk _ hl₁ hW₁ List.length_replicate List.length_replicate t₂ s₂
        (loopRules_reach₂ hr).1 (loopRules_reach₂ hr).2)).wideOpened₁_eq x
  · -- The messages of the third chain.
    funext bs
    change headMsg (optSer serO) (optSer ser) Gs (ω, a) (b₁ ++ completeTape t₂ b₂) bs =
      headMsg (optSer serO) (optSer ser) Gs (ω, a') (b₁ ++ completeTape s₂ b₂) bs
    unfold headMsg
    rw [hmsg _ _ (hlenB b₁ b₂ bs) (hB b₁ b₂ hr bs)]
  · -- The stop rule of the third chain.
    funext b₃
    exact congrArg (· || stop₃ G K₀ K₁ h₂ b₃) (hstop b₁ b₂ hr b₃)
  · -- The positions of the last opening.
    change lastOpenedOf 𝒦 (firstLeaf h₁ h₂)
        (Gs.last (ω, a) (b₁ ++ completeTape t₂ b₂ ++ completeTape t₃ b₃)) =
      lastOpenedOf 𝒦 (firstLeaf h₁ h₂)
        (Gs.last (ω, a') (b₁ ++ completeTape s₂ b₂ ++ completeTape s₃ b₃))
    obtain ⟨-, he⟩ := he
    change (Rounds.flagStop (Gs.rounds (ω, a) [] (b₁ ++ completeTape t₂ b₂ ++ b₃)) ||
      stop₃ G K₀ K₁ h₂ b₃) = true ∨ b₃.length = (stage₃ G K₀ K₁).sum at he
    by_cases h3 : (stage₃ G K₀ K₁).sum ≤ b₃.length
    · -- All the squeezes of the stage: nothing is completed.
      rw [completeTape_of_le t₃ h3, completeTape_of_le s₃ h3]
      exact hlast _ _ (hB b₁ b₂ hr b₃)
    · have he' := he.resolve_right fun h => h3 h.ge
      rw [Bool.or_eq_true] at he'
      rcases he' with hf | hd
      · -- A flag stopped the chain: nothing is opened in either state.
        have hf' := hf
        rw [hstop b₁ b₂ hr b₃] at hf'
        rw [show completeTape t₃ b₃ = b₃ ++ (List.ofFn t₃).drop b₃.length from rfl,
          show completeTape s₃ b₃ = b₃ ++ (List.ofFn s₃).drop b₃.length from rfl,
          ← List.append_assoc, ← List.append_assoc]
        exact (lastOpenedOf_squeeze_eq_empty_of_flag_chk D piv Src Cm M₀ Sat hq _ 𝒱 x w ω a _ _
          hf).trans (lastOpenedOf_squeeze_eq_empty_of_flag_chk D piv Src Cm M₀ Sat hq _ 𝒱 x w ω
            a' _ _ hf').symm
      · -- The loop stopped: the completed blocks are not read.
        exact hlast _ _ (relFrom_run_of hk _ hl₁ hW₁ List.length_ofFn List.length_ofFn t₂ s₂
          (loopRules_reach₂ hr).1 (loopRules_reach₂ hr).2 fun E₀ s s' hs hs' =>
            relFrom_stage₃_run hk _ E₀ b₃ t₃ s₃ hs hs' hd)

end AnyWidths

-- `Decoder.np` is a number of rounds that `whnf` would compute from the schedule each time it
-- meets the widths `𝒲`; the proof never needs its value.
variable [chk : PublicCheck S] in
attribute [local irreducible] Decoder.np in
/-- **The parts of the hashed prover of `codedDecoder` do not read the shadow blocks**, for
any codes and the check of any `PublicCheck`. The parts of the prover and the rules, for
`codedDecoder cnt dec`, `rustCode`, the widths `stage₁`, `stage₂`, `stage₃` and the stop rules
`stop₂`, `stop₃`, agree in two states with the same tape `ω` of the model and pads, whatever
the wide shadows and the shadow tapes are. `sq_loopParts_rust_chk` is the case of
`rustDecoder`. -/
theorem sq_loopParts_coded_chk (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin G.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop) (hq : 0 < G.queries₁)
    (hk : ∀ g, groupWidth G K₀ K₁ g ≤ k) (x : Stmt) (w : Wit)
    (ω : ProverTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128))
    (a a' : Fin (𝒲).length → Fin k → Block) (t₂ s₂ : Fin (stage₂ G K₀).sum → Block)
    (t₃ s₃ : Fin (stage₃ G K₀ K₁).sum → Block) :
    LoopParts (optSer ser) (optSer serO)
      (sqOpened₁ ℰ 𝒦 (stage₁ G K₀ K₁ (R.nh + (ℰ).np)) (stage₂ G K₀) x)
      (fun _ _ _ z => lastOpenedOf 𝒦 (firstLeaf h₁ h₂) z)
      (((wideLayoutChk (P := P) ℰ Why D piv Src Cm M₀ Sat).prover x w).squeeze
        ((wideLayoutChk (P := P) ℰ Why D piv Src Cm M₀ Sat).halt x) 𝒲)
      (fun ω => wideRows₁ (header := header) Why D Src Cm M₀ 𝒦 x w ω.1)
      (sqRows₂ (P := P) ℰ Why D Src Cm M₀ 𝒦 (stage₁ G K₀ K₁ (R.nh + (ℰ).np)) (stage₂ G K₀)
        (stage₃ G K₀ K₁) x w)
      (stage₁ G K₀ K₁ (R.nh + (ℰ).np)).sum (stage₂ G K₀).sum (stage₃ G K₀ K₁).sum
      Rounds.flagStop (stop₂ G h₁) (stop₃ G K₀ K₁ h₂) ((ω, a), t₂, t₃) ((ω, a'), s₂, s₃) :=
  sq_loopParts_coded_chk_of R β k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv ser serO Src cnt dec Cm M₀ Sat hq
    hk (length_stage₁ G K₀ K₁ _) (wide_stage₁ _).ge x w ω a a' t₂ s₂ t₃ s₃

end CodedRuns

section SameRuns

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
  (Src : Source p Fp Fq2 Stmt Hd (Fin G.pins → F128))

local notation "ℰ" => rustDecoder (Fp := Fp) R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ p

local notation "𝒦" => rustCode (Hd := Hd) (G := G) β k h₁ h₂ K₀ K₁ hq₀ hq₁

set_option quotPrecheck false in
local notation "𝒲" => stage₁ G K₀ K₁ (R.nh + (ℰ).np) ++ stage₂ G K₀ ++ stage₃ G K₀ K₁

variable [chk : PublicCheck S] in
attribute [local irreducible] Decoder.np in
/-- `sq_loopParts_rust` for the check of a `PublicCheck`: the same statement with `Decoder.goodChk`
in place of `Decoder.good`. `sq_loopParts_rust` is the case `PublicCheck.pruned`. -/
theorem sq_loopParts_rust_chk (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin G.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop) (hq : 0 < G.queries₁)
    (hk : ∀ g, groupWidth G K₀ K₁ g ≤ k) (x : Stmt) (w : Wit)
    (ω : ProverTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128))
    (a a' : Fin (𝒲).length → Fin k → Block) (t₂ s₂ : Fin (stage₂ G K₀).sum → Block)
    (t₃ s₃ : Fin (stage₃ G K₀ K₁).sum → Block) :
    LoopParts (optSer ser) (optSer serO)
      (sqOpened₁ ℰ 𝒦 (stage₁ G K₀ K₁ (R.nh + (ℰ).np)) (stage₂ G K₀) x)
      (fun _ _ _ z => lastOpenedOf 𝒦 (firstLeaf h₁ h₂) z)
      (((wideLayoutChk (P := P) ℰ Why D piv Src Cm M₀ Sat).prover x w).squeeze
        ((wideLayoutChk (P := P) ℰ Why D piv Src Cm M₀ Sat).halt x) 𝒲)
      (fun ω => wideRows₁ (header := header) Why D Src Cm M₀ 𝒦 x w ω.1)
      (sqRows₂ (P := P) ℰ Why D Src Cm M₀ 𝒦 (stage₁ G K₀ K₁ (R.nh + (ℰ).np)) (stage₂ G K₀)
        (stage₃ G K₀ K₁) x w)
      (stage₁ G K₀ K₁ (R.nh + (ℰ).np)).sum (stage₂ G K₀).sum (stage₃ G K₀ K₁).sum
      Rounds.flagStop (stop₂ G h₁) (stop₃ G K₀ K₁ h₂) ((ω, a), t₂, t₃) ((ω, a'), s₂, s₃) :=
  sq_loopParts_coded_chk R β k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv ser serO Src rustCnt (rustDec fq2) Cm
    M₀ Sat hq hk x w ω a a' t₂ s₂ t₃ s₃

attribute [local irreducible] Decoder.np in
/-- **The parts of the hashed prover of the decoder of the Rust do not read the shadow
blocks.** The parts of `sqProver₃` and `fullProver₃` and the rules `sqRules₃`, for
`rustDecoder`, `rustCode`, the widths `stage₁`, `stage₂`, `stage₃` and the stop rules `stop₂`,
`stop₃`, agree in two states with the same tape `ω` of the model and pads: whatever the wide
shadows `a`, `a'` and the shadow tapes `t₂`, `s₂`, `t₃`, `s₃` are. `hk`: no group squeezes
more than `k` blocks. `hq`: an opening of level 1 has a position. -/
theorem sq_loopParts_rust (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin G.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop) (hq : 0 < G.queries₁)
    (hk : ∀ g, groupWidth G K₀ K₁ g ≤ k) (x : Stmt) (w : Wit)
    (ω : ProverTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128))
    (a a' : Fin (𝒲).length → Fin k → Block) (t₂ s₂ : Fin (stage₂ G K₀).sum → Block)
    (t₃ s₃ : Fin (stage₃ G K₀ K₁).sum → Block) :
    LoopParts (optSer ser) (optSer serO)
      (sqOpened₁ ℰ 𝒦 (stage₁ G K₀ K₁ (R.nh + (ℰ).np)) (stage₂ G K₀) x)
      (fun _ _ _ z => lastOpenedOf 𝒦 (firstLeaf h₁ h₂) z)
      (((wideLayout (P := P) ℰ Why D piv Src Cm M₀ Sat).prover x w).squeeze
        ((wideLayout (P := P) ℰ Why D piv Src Cm M₀ Sat).halt x) 𝒲)
      (fun ω => wideRows₁ (header := header) Why D Src Cm M₀ 𝒦 x w ω.1)
      (sqRows₂ (P := P) ℰ Why D Src Cm M₀ 𝒦 (stage₁ G K₀ K₁ (R.nh + (ℰ).np)) (stage₂ G K₀)
        (stage₃ G K₀ K₁) x w)
      (stage₁ G K₀ K₁ (R.nh + (ℰ).np)).sum (stage₂ G K₀).sum (stage₃ G K₀ K₁).sum
      Rounds.flagStop (stop₂ G h₁) (stop₃ G K₀ K₁ h₂) ((ω, a), t₂, t₃) ((ω, a'), s₂, s₃) :=
  sq_loopParts_rust_chk (chk := PublicCheck.pruned S) R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv ser
    serO Src Cm M₀ Sat hq hk x w ω a a' t₂ s₂ t₃ s₃

end SameRuns

end Recovery

end PQZcash.Hinoki.ZK
