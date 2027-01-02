module

public import PQZcash.Hinoki.ZK.PlainColumnWork
public import PQZcash.Hinoki.ZK.LeafViewEndpoints

@[expose] public section

/-!
# The hit coins of the hashed prover

The leaf bound of a closed column of level 0 (`LeafView.roundsProver_leaf_guess_prob_le`) loses
one factor `|F128|` for each binding point and each DEEP point of the first round that falls on the
point of the column (`coinHits`). On average this costs `2 ^ (pins + deep₀ 0)` when these coins are
uniform and independent (`LeafView.expect_coinHits_le`). `LeafView.withPoints_hunif` shows this
for uniform wide challenges. The hashed prover's wide challenges are not uniform: they are the
squeezes of the transcript, regrouped by the widths of the rounds (`Rounds.regroup`), with
shadows for the blocks that a round does not squeeze. This file shows that the coins are still
uniform: each is one squeezed block of the first stage.

## Where the coins are

With the header reading `R₀.withPoints` and the widths `stage₁ G K₀ K₁ n` of the first stage,
`n = R₀.withPoints.nh + np`:

* binding point `i` is block `0` of header challenge `R₀.nh + i`, whose round squeezes one block,
  so it is squeezed block `R₀.nh + i`;
* DEEP point `m` of the first round is block `1 + pins + m` of the first challenge of the
  opening, whose round squeezes `groupWidth G K₀ K₁ 0 = 1 + pins + deep₀ 0` blocks
  (`groupWidth_zero_hits`), so it is squeezed block `n + 1 + pins + m`.

These are distinct places of the first stage (`hitPos_injective`).

## Results

* `Rounds.regroup_getD_eq`: block `j` of the wide challenge of round `i`, for `j` below the
  width of the round, is the squeezed block after the widths of the rounds before it.
* `groupWidth_zero_hits`: the first group of the opening squeezes exactly the hit coins after its
  first block: `groupWidth G K₀ K₁ 0 = 1 + pins + deep₀ 0`.
* `hitCoins_regroup`: the hit coins of the wide challenges are `f128OfBlock` of the squeezed
  blocks at `hitPos`.
* `hitCoins_regroup_uniform`: if the blocks of the first stage are uniform under a law, the hit
  coins are uniform and independent under it.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Fields Fold Peel Level Disclosures LayoutS Interactive CompactS
  NovelCoins GoodProb RustDecoder Novel Recovery Schedule BlockField

/-! ## A block of a regrouped challenge -/

namespace Rounds

variable {B : Type*} [Inhabited B] {k : ℕ}

/-- **Block `j` of the wide challenge of round `i` is a squeezed block**, for `j` below the
width of the round: the block after the widths of the `i` rounds before it. Conditional on the
round having a shadow (`hi`) and its squeezes being among `bs` (`hsum`). -/
theorem regroup_getD_eq (ws : List ℕ) (sh : List (Fin k → B)) (bs : List B) (i : ℕ)
    (hi : i < sh.length) (hsum : (ws.take (i + 1)).sum ≤ bs.length) (d : Fin k → B)
    (j : Fin k) (hj : (j : ℕ) < ws.getD i 0) :
    (regroup ws sh bs).getD i d j = bs.getD ((ws.take i).sum + j) default := by
  induction ws generalizing sh bs i with
  | nil =>
    rw [List.getD_nil] at hj
    omega
  | cons w ws ih =>
    cases sh with
    | nil => exact absurd hi (Nat.not_lt_zero _)
    | cons s sh =>
      rw [List.take_succ_cons, List.sum_cons] at hsum
      rw [regroup, ite_eq_left (by omega)]
      cases i with
      | zero =>
        rw [List.getD_cons_zero] at hj
        have hjb : (j : ℕ) < bs.length := by
          rw [List.take_zero, List.sum_nil] at hsum
          omega
        rw [List.getD_cons_zero, List.take_zero, List.sum_nil, Nat.zero_add]
        change (bs.take w).getD j (s j) = bs.getD j default
        rw [List.getD_eq_getElem _ _ (by rw [List.length_take]; omega),
          List.getD_eq_getElem _ _ hjb, List.getElem_take]
      | succ i =>
        rw [List.getD_cons_succ] at hj ⊢
        rw [ih sh (bs.drop w) i (Nat.lt_of_succ_lt_succ hi)
          (by rw [List.length_drop]; omega) hj, List.take_succ_cons, List.sum_cons,
          List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop,
          Nat.add_assoc]

end Rounds

/-! ## The first group of the opening -/

namespace RustDecoder

/-- **The first group of the opening squeezes its first block and the hit coins**: the fold
challenge, the `pins` coins of the binding and the `deep₀ 0` DEEP points of the first round.
This is the condition that the hit coins of the first round fall inside the squeezes of its
round (and so in a squeeze width of at most `k` blocks when every group width is). -/
theorem groupWidth_zero_hits (G : Geometry) (K₀ K₁ : ℕ) (k₀ : Fin G.lanes₀)
    (hk₀ : (k₀ : ℕ) = 0) : groupWidth G K₀ K₁ 0 = 1 + G.pins + G.deep₀ k₀ := by
  have hlt : 0 < G.lanes₀ := hk₀ ▸ k₀.isLt
  rw [groupWidth, ite_eq_left rfl, deepAt, dite_eq_left hlt]
  exact congrArg (1 + G.pins + G.deep₀ ·) (Fin.ext hk₀.symm)

end RustDecoder

/-! ## The hit coins of the regrouped squeezes -/

section Hits

open LeafView

variable {Stmt HC Hd : Type} {header : Stmt → HC → Hd} {G : Geometry} {k : ℕ} [NeZero k]
  (R₀ : HeaderReading Stmt HC Hd header G) (β : ℕ → F128) (h₁ h₂ K₀ K₁ : ℕ)
  (hq₀ : G.queries₀ ≤ 2 ^ h₁) (hq₁ : G.queries₁ ≤ 2 ^ h₂)

/-- The places among the squeezed blocks of the first stage of the hit coins: binding point `i`
at `R₀.nh + i`, DEEP point `m` of the first round at `n + 1 + pins + m`, for
`n = R₀.withPoints.nh + np` header rounds. -/
def hitPos (np : ℕ) (k₀ : Fin G.lanes₀) : Fin (G.pins + G.deep₀ k₀) → ℕ :=
  Fin.append (fun i => R₀.nh + i) (fun m => R₀.nh + G.pins + np + (1 + G.pins + m))

/-- The hit coins are at different places, so in `hitCoins_regroup_uniform` they are distinct
uniform blocks, hence independent. -/
theorem hitPos_injective (np : ℕ) (k₀ : Fin G.lanes₀) : Function.Injective (hitPos R₀ np k₀) := by
  intro a b hab
  induction a using Fin.addCases with
  | left i =>
    induction b using Fin.addCases with
    | left i' =>
      simp only [hitPos, Fin.append_left] at hab
      exact Fin.ext (by simp only [Fin.val_castAdd]; omega)
    | right m' =>
      simp only [hitPos, Fin.append_left, Fin.append_right] at hab
      omega
  | right m =>
    induction b using Fin.addCases with
    | left i' =>
      simp only [hitPos, Fin.append_left, Fin.append_right] at hab
      omega
    | right m' =>
      simp only [hitPos, Fin.append_right] at hab
      exact Fin.ext (by simp only [Fin.val_natAdd]; omega)

/-- The hit coins are among the squeezed blocks of the first stage, which are uniform in
`hitCoins_regroup_uniform`. -/
theorem hitPos_lt (np : ℕ) (k₀ : Fin G.lanes₀) (hk₀ : (k₀ : ℕ) = 0)
    (a : Fin (G.pins + G.deep₀ k₀)) :
    hitPos R₀ np k₀ a < (stage₁ G K₀ K₁ (R₀.withPoints.nh + np)).sum := by
  have hs : (stage₁ G K₀ K₁ (R₀.withPoints.nh + np)).sum =
      R₀.nh + G.pins + np + ((List.range (G.lanes₀ + 1)).map (groupWidth G K₀ K₁)).sum := by
    rw [stage₁, List.sum_append, List.sum_replicate, smul_eq_mul, mul_one]
    rfl
  have hlt : 0 < G.lanes₀ := hk₀ ▸ k₀.isLt
  have h0 : groupWidth G K₀ K₁ 0 ≤ ((List.range (G.lanes₀ + 1)).map (groupWidth G K₀ K₁)).sum :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩)
  rw [groupWidth_zero_hits G K₀ K₁ k₀ hk₀] at h0
  induction a using Fin.addCases with
  | left i =>
    simp only [hitPos, Fin.append_left]
    omega
  | right m =>
    simp only [hitPos, Fin.append_right]
    omega

/-- The rounds of the first stage before round `i ≤ n` are header rounds of one squeeze. With
`stage₁_getD` and `stage₁_take_succ_le`, it places the hit coins in `hitCoins_regroup`. -/
theorem stage₁_take_sum (n : ℕ) (ws : List ℕ) {i : ℕ} (hi : i ≤ n) :
    ((stage₁ G K₀ K₁ n ++ ws).take i).sum = i := by
  rw [stage₁, List.append_assoc,
    List.take_append_of_le_length (by rw [List.length_replicate]; exact hi),
    List.take_replicate, Nat.min_eq_left hi, List.sum_replicate, smul_eq_mul, mul_one]

/-- A header round squeezes one block, and the first group of the opening squeezes
`groupWidth 0` blocks. A step of `hitCoins_regroup`. -/
theorem stage₁_getD (n : ℕ) (ws : List ℕ) {i : ℕ} (hi : i ≤ n) :
    (stage₁ G K₀ K₁ n ++ ws).getD i 0 = if i < n then 1 else groupWidth G K₀ K₁ 0 := by
  rw [stage₁, List.append_assoc]
  split_ifs with h
  · rw [List.getD_append _ _ _ _ (by rw [List.length_replicate]; exact h),
      List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact h),
      List.getElem_replicate]
  · obtain rfl : i = n := by omega
    rw [List.getD_append_right _ _ _ _ (by rw [List.length_replicate]),
      List.length_replicate, Nat.sub_self, List.getD_append _ _ _ _
        (by simp only [List.length_map, List.length_range]; omega)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range
      (Nat.succ_pos _), Option.map_some, Option.getD_some]

/-- The first squeezes of the first stage: those up to the first group of the opening. It gives
the hypothesis `hsum` of `Rounds.regroup_getD_eq` in `hitCoins_regroup`. -/
theorem stage₁_take_succ_le (n : ℕ) (ws : List ℕ) {i : ℕ} (hi : i ≤ n) :
    ((stage₁ G K₀ K₁ n ++ ws).take (i + 1)).sum ≤ (stage₁ G K₀ K₁ n).sum := by
  rw [List.take_append_of_le_length (by rw [length_stage₁]; omega)]
  exact (List.take_sublist _ _).sum_le_sum fun _ _ => Nat.zero_le _

/-- **The hit coins of the wide challenges are squeezed blocks.** For the widths `stage₁ … n`
of the first stage followed by any widths `ws`, shadows `sh` for every round, and squeezes `bs`
that complete the first stage: the binding points and the DEEP points of the first round that
the decoder of the Rust reads from `regroup (stage₁ … n ++ ws) sh bs` are `f128OfBlock` of the
squeezes at `hitPos`. Conditional on `hkw`, no group wider than `k`. -/
theorem hitCoins_regroup (np : ℕ) (x : Stmt) (k₀ : Fin G.lanes₀) (hk₀ : (k₀ : ℕ) = 0)
    (hkw : ∀ g, groupWidth G K₀ K₁ g ≤ k) (ws : List ℕ) (sh : List (Fin k → Block))
    (hsh : (stage₁ G K₀ K₁ (R₀.withPoints.nh + np) ++ ws).length = sh.length) (bs : List Block)
    (hbs : (stage₁ G K₀ K₁ (R₀.withPoints.nh + np)).sum ≤ bs.length) :
    hitCoins (rustRawAt β h₁ h₂ K₀ K₁ hq₀ hq₁
      (R₀.withPoints.z (withPointsHeader header G.pins x
        (R₀.withPoints.decH fun i => blk ((Rounds.regroup
          (stage₁ G K₀ K₁ (R₀.withPoints.nh + np) ++ ws) sh bs).getD i default) 0)))
      (groupsOf G (R₀.withPoints.nh + np)
        (Rounds.regroup (stage₁ G K₀ K₁ (R₀.withPoints.nh + np) ++ ws) sh bs))) k₀ =
      fun a => f128OfBlock (bs.getD (hitPos R₀ np k₀ a) default) := by
  set n := R₀.withPoints.nh + np with hn
  have hn' : n = R₀.nh + G.pins + np := rfl
  have hlen : n < sh.length := by
    rw [← hsh, List.length_append, length_stage₁]
    omega
  have hblk : ∀ (c : Fin k → Block) (a : ℕ) (ha : a < k), blk c a = c ⟨a, ha⟩ :=
    fun c a ha => congrArg c (Fin.ext (Nat.mod_eq_of_lt ha))
  have hw₀ := groupWidth_zero_hits G K₀ K₁ k₀ hk₀
  have hk0 := hkw 0
  funext a
  induction a using Fin.addCases with
  | left i =>
    simp only [hitCoins, hitPos, Fin.append_left]
    change f128OfBlock (blk ((Rounds.regroup (stage₁ G K₀ K₁ n ++ ws) sh bs).getD
      (R₀.nh + i) default) 0) = f128OfBlock (bs.getD (R₀.nh + i) default)
    have hi : R₀.nh + i < n := by omega
    rw [hblk _ 0 (NeZero.pos k), Rounds.regroup_getD_eq _ sh bs _ (by omega)
      ((stage₁_take_succ_le K₀ K₁ n ws hi.le).trans hbs) default ⟨0, NeZero.pos k⟩
      (by rw [stage₁_getD K₀ K₁ n ws hi.le, ite_eq_left hi]; exact Nat.one_pos),
      stage₁_take_sum K₀ K₁ n ws hi.le, Nat.add_zero]
  | right m =>
    simp only [hitCoins, hitPos, Fin.append_right]
    have hg : 0 < G.groups := by unfold Geometry.groups; omega
    have hm : 1 + G.pins + m < k := by omega
    change slotF (grpAt (groupsOf G n (Rounds.regroup (stage₁ G K₀ K₁ n ++ ws) sh bs)) k₀)
        (deepSlot G.deep₀ (1 + G.pins) k₀ m) = _
    rw [slotF, deepSlot, ite_eq_left hk₀, hk₀, grpAt_of_lt _ hg, hblk _ _ hm]
    change f128OfBlock ((Rounds.regroup (stage₁ G K₀ K₁ n ++ ws) sh bs).getD (n + 0) default
      ⟨1 + G.pins + m, hm⟩) = _
    rw [Nat.add_zero, Rounds.regroup_getD_eq _ sh bs _ hlen
      ((stage₁_take_succ_le K₀ K₁ n ws le_rfl).trans hbs) default ⟨1 + G.pins + m, hm⟩
      (by rw [stage₁_getD K₀ K₁ n ws le_rfl, ite_eq_right (lt_irrefl n)]; simp only; omega),
      stage₁_take_sum K₀ K₁ n ws le_rfl]
    rfl

/-- **The hit coins of the hashed prover are uniform and independent.** Let a law `ν` give
uniform squeezes `c₁` of at least the first stage (`hν`, `hN`), followed by any squeezes
`rest` of the other stages (`hbs`), and let the wide challenges be `regroup` of them by the
widths `wsA` of the first stage followed by any widths (`hA`), with shadows `sh`. Then the
binding points and the DEEP points of the first round that the decoder of the Rust reads are
uniform: the hypothesis `hunif` of `LeafView.expect_coinHits_le`. Conditional on `hkw`, no group
wider than `k`. -/
theorem hitCoins_regroup_uniform {Θ : Type*} (np : ℕ) (x : Stmt) (k₀ : Fin G.lanes₀)
    (hk₀ : (k₀ : ℕ) = 0) (hkw : ∀ g, groupWidth G K₀ K₁ g ≤ k) (wsA ws : List ℕ)
    (hA : wsA = stage₁ G K₀ K₁ (R₀.withPoints.nh + np) ++ ws) (sh : List (Fin k → Block))
    (hsh : wsA.length = sh.length) (ν : PMF Θ) {N : ℕ}
    (hN : (stage₁ G K₀ K₁ (R₀.withPoints.nh + np)).sum ≤ N) (c₁ : Θ → Fin N → Block)
    (hν : ν.map c₁ = uniform _) (bsOf rest : Θ → List Block)
    (hbs : ∀ θ, bsOf θ = List.ofFn (c₁ θ) ++ rest θ) :
    ν.map (fun θ => hitCoins (rustRawAt β h₁ h₂ K₀ K₁ hq₀ hq₁
      (R₀.withPoints.z (withPointsHeader header G.pins x
        (R₀.withPoints.decH fun i => blk ((Rounds.regroup wsA sh (bsOf θ)).getD i default) 0)))
      (groupsOf G (R₀.withPoints.nh + np) (Rounds.regroup wsA sh (bsOf θ)))) k₀) =
      uniform (Fin (G.pins + G.deep₀ k₀) → F128) := by
  subst hA
  obtain rfl : bsOf = fun θ => List.ofFn (c₁ θ) ++ rest θ := funext hbs
  let ι : Fin (G.pins + G.deep₀ k₀) → Fin N :=
    fun a => ⟨hitPos R₀ np k₀ a, (hitPos_lt R₀ K₀ K₁ np k₀ hk₀ a).trans_le hN⟩
  have hι : Function.Injective ι := fun a b h =>
    hitPos_injective R₀ np k₀ (congrArg Fin.val h)
  have hfun : (fun θ => hitCoins (rustRawAt β h₁ h₂ K₀ K₁ hq₀ hq₁
      (R₀.withPoints.z (withPointsHeader header G.pins x
        (R₀.withPoints.decH fun i => blk ((Rounds.regroup
          (stage₁ G K₀ K₁ (R₀.withPoints.nh + np) ++ ws) sh
            (List.ofFn (c₁ θ) ++ rest θ)).getD i default) 0)))
      (groupsOf G (R₀.withPoints.nh + np)
        (Rounds.regroup (stage₁ G K₀ K₁ (R₀.withPoints.nh + np) ++ ws) sh
          (List.ofFn (c₁ θ) ++ rest θ)))) k₀) =
      (fun t a => f128OfBlock (t a)) ∘ (fun u => u ∘ ι) ∘ c₁ := by
    funext θ
    rw [hitCoins_regroup R₀ β h₁ h₂ K₀ K₁ hq₀ hq₁ np x k₀ hk₀ hkw ws sh hsh _
      (by rw [List.length_append, List.length_ofFn]; omega)]
    funext a
    simp only [Function.comp_apply]
    rw [List.getD_append _ _ _ _ (by rw [List.length_ofFn]; exact (ι a).isLt),
      getD_ofFn (c₁ θ) default (ι a).isLt]
  rw [hfun, ← PMF.map_comp, ← PMF.map_comp, hν, map_uniform_comp_injective ι hι,
    map_uniform_pi_map _ map_f128OfBlock]

/-! ## For any widths of the rounds of the header and of the step list -/

omit [NeZero k] in
/-- The squeezes before round `a` are fewer than those before a later round `b`, when every
round squeezes a block. -/
theorem take_sum_lt_take_sum {ws : List ℕ} (hpos : ∀ w ∈ ws, 0 < w) {a b : ℕ} (hab : a < b)
    (hb : b ≤ ws.length) : (ws.take a).sum < (ws.take b).sum := by
  induction ws generalizing a b with
  | nil => exact absurd (lt_of_lt_of_le hab hb) (Nat.not_lt_zero _)
  | cons w ws ih =>
    cases b with
    | zero => exact absurd hab (Nat.not_lt_zero _)
    | succ b =>
      cases a with
      | zero =>
        have := hpos w List.mem_cons_self
        rw [List.take_zero, List.sum_nil, List.take_succ_cons, List.sum_cons]
        omega
      | succ a =>
        rw [List.take_succ_cons, List.take_succ_cons, List.sum_cons, List.sum_cons]
        have := ih (fun v hv => hpos v (List.mem_cons_of_mem _ hv)) (Nat.lt_of_succ_lt_succ hab)
          (Nat.le_of_succ_le_succ hb)
        omega

omit [NeZero k] in
/-- The squeezes before a round are among all the squeezes. -/
theorem take_sum_le_sum (ws : List ℕ) (a : ℕ) : (ws.take a).sum ≤ ws.sum :=
  (List.take_sublist _ _).sum_le_sum fun _ _ => Nat.zero_le _

/-- The places among the squeezed blocks of the first stage of the hit coins, for any widths
`ws₀` of the rounds of the header and of the step list: binding point `i` is block `0` of
round `R₀.nh + i`, after the squeezes of the rounds before it, and DEEP point `m` of the first
round is at `1 + pins + m` after all the squeezes of these rounds. `hitPos` gives the same
places at rounds of one squeeze. -/
def hitPosOf (ws₀ : List ℕ) (k₀ : Fin G.lanes₀) : Fin (G.pins + G.deep₀ k₀) → ℕ :=
  Fin.append (fun i => (ws₀.take (R₀.nh + i)).sum) (fun m => ws₀.sum + (1 + G.pins + m))

omit [NeZero k] in
/-- The hit coins are at different places, when every round squeezes a block and the rounds
of the binding points are among the rounds `ws₀`. -/
theorem hitPosOf_injective {ws₀ : List ℕ} (hpos : ∀ w ∈ ws₀, 0 < w)
    (hlen : R₀.nh + G.pins ≤ ws₀.length) (k₀ : Fin G.lanes₀) :
    Function.Injective (hitPosOf R₀ ws₀ k₀) := by
  intro a b hab
  induction a using Fin.addCases with
  | left i =>
    induction b using Fin.addCases with
    | left i' =>
      simp only [hitPosOf, Fin.append_left] at hab
      refine Fin.ext ?_
      simp only [Fin.val_castAdd]
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have := take_sum_lt_take_sum hpos (a := R₀.nh + i) (b := R₀.nh + i') (by omega)
          (by omega)
        omega
      · have := take_sum_lt_take_sum hpos (a := R₀.nh + i') (b := R₀.nh + i) (by omega)
          (by omega)
        omega
    | right m' =>
      simp only [hitPosOf, Fin.append_left, Fin.append_right] at hab
      have := take_sum_le_sum ws₀ (R₀.nh + i)
      omega
  | right m =>
    induction b using Fin.addCases with
    | left i' =>
      simp only [hitPosOf, Fin.append_left, Fin.append_right] at hab
      have := take_sum_le_sum ws₀ (R₀.nh + i')
      omega
    | right m' =>
      simp only [hitPosOf, Fin.append_right] at hab
      exact Fin.ext (by simp only [Fin.val_natAdd]; omega)

omit [NeZero k] in
/-- The hit coins are among the squeezed blocks of the first stage, for any widths `ws₀`. -/
theorem hitPosOf_lt (ws₀ : List ℕ) (k₀ : Fin G.lanes₀) (hk₀ : (k₀ : ℕ) = 0)
    (a : Fin (G.pins + G.deep₀ k₀)) :
    hitPosOf R₀ ws₀ k₀ a < (stage₁Of G K₀ K₁ ws₀).sum := by
  have hs : (stage₁Of G K₀ K₁ ws₀).sum =
      ws₀.sum + ((List.range (G.lanes₀ + 1)).map (groupWidth G K₀ K₁)).sum := by
    rw [stage₁Of, List.sum_append]
  have hlt : 0 < G.lanes₀ := hk₀ ▸ k₀.isLt
  have h0 : groupWidth G K₀ K₁ 0 ≤ ((List.range (G.lanes₀ + 1)).map (groupWidth G K₀ K₁)).sum :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩)
  rw [groupWidth_zero_hits G K₀ K₁ k₀ hk₀] at h0
  induction a using Fin.addCases with
  | left i =>
    simp only [hitPosOf, Fin.append_left]
    have := take_sum_le_sum ws₀ (R₀.nh + i)
    omega
  | right m =>
    simp only [hitPosOf, Fin.append_right]
    omega

omit [NeZero k] in
/-- The squeezes of the rounds of the first stage before round `i`, for `i` a round of the
header or of the step list or the first group, are those of `ws₀` before it. -/
theorem stage₁Of_take_sum (ws₀ ws : List ℕ) {i : ℕ} (hi : i ≤ ws₀.length) :
    ((stage₁Of G K₀ K₁ ws₀ ++ ws).take i).sum = (ws₀.take i).sum := by
  rw [stage₁Of, List.append_assoc, List.take_append_of_le_length hi]

omit [NeZero k] in
/-- A round of the header or of the step list squeezes its width of `ws₀`, and the first
group of the opening squeezes `groupWidth 0` blocks. -/
theorem stage₁Of_getD (ws₀ ws : List ℕ) {i : ℕ} (hi : i ≤ ws₀.length) :
    (stage₁Of G K₀ K₁ ws₀ ++ ws).getD i 0 =
      if i < ws₀.length then ws₀.getD i 0 else groupWidth G K₀ K₁ 0 := by
  rw [stage₁Of, List.append_assoc]
  split_ifs with h
  · rw [List.getD_append _ _ _ _ h]
  · obtain rfl : i = ws₀.length := by omega
    rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_append _ _ _ _
        (by simp only [List.length_map, List.length_range]; omega)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range
      (Nat.succ_pos _), Option.map_some, Option.getD_some]

omit [NeZero k] in
/-- The first squeezes of the first stage, up to the first group of the opening. -/
theorem stage₁Of_take_succ_le (ws₀ ws : List ℕ) {i : ℕ} (hi : i ≤ ws₀.length) :
    ((stage₁Of G K₀ K₁ ws₀ ++ ws).take (i + 1)).sum ≤ (stage₁Of G K₀ K₁ ws₀).sum := by
  rw [List.take_append_of_le_length (by rw [length_stage₁Of]; omega)]
  exact (List.take_sublist _ _).sum_le_sum fun _ _ => Nat.zero_le _

/-- **The hit coins of the wide challenges are squeezed blocks, for any widths of the rounds
of the header and of the step list.** The statement of `hitCoins_regroup` for the first stage
`stage₁Of G K₀ K₁ ws₀`, with `ws₀` the widths of `R₀.withPoints.nh + np` rounds that each
squeeze a block (`hS`): the hit coins are `f128OfBlock` of the squeezes at `hitPosOf`. A round
that squeezes more than one block moves the places of the later coins and nothing else. -/
theorem hitCoins_regroup_of (np : ℕ) (x : Stmt) (k₀ : Fin G.lanes₀) (hk₀ : (k₀ : ℕ) = 0)
    (hkw : ∀ g, groupWidth G K₀ K₁ g ≤ k) {ws₀ : List ℕ}
    (hS : Singles ws₀ (R₀.withPoints.nh + np) k) (ws : List ℕ) (sh : List (Fin k → Block))
    (hsh : (stage₁Of G K₀ K₁ ws₀ ++ ws).length = sh.length) (bs : List Block)
    (hbs : (stage₁Of G K₀ K₁ ws₀).sum ≤ bs.length) :
    hitCoins (rustRawAt β h₁ h₂ K₀ K₁ hq₀ hq₁
      (R₀.withPoints.z (withPointsHeader header G.pins x
        (R₀.withPoints.decH fun i => blk ((Rounds.regroup
          (stage₁Of G K₀ K₁ ws₀ ++ ws) sh bs).getD i default) 0)))
      (groupsOf G (R₀.withPoints.nh + np)
        (Rounds.regroup (stage₁Of G K₀ K₁ ws₀ ++ ws) sh bs))) k₀ =
      fun a => f128OfBlock (bs.getD (hitPosOf R₀ ws₀ k₀ a) default) := by
  set n := R₀.withPoints.nh + np with hn
  have hn' : n = R₀.nh + G.pins + np := rfl
  have hl₀ : ws₀.length = n := hS.length
  have hlen : n < sh.length := by
    rw [← hsh, List.length_append, length_stage₁Of, hl₀]
    omega
  have hblk : ∀ (c : Fin k → Block) (a : ℕ) (ha : a < k), blk c a = c ⟨a, ha⟩ :=
    fun c a ha => congrArg c (Fin.ext (Nat.mod_eq_of_lt ha))
  have hw₀ := groupWidth_zero_hits G K₀ K₁ k₀ hk₀
  have hk0 := hkw 0
  funext a
  induction a using Fin.addCases with
  | left i =>
    simp only [hitCoins, hitPosOf, Fin.append_left]
    change f128OfBlock (blk ((Rounds.regroup (stage₁Of G K₀ K₁ ws₀ ++ ws) sh bs).getD
      (R₀.nh + i) default) 0) = f128OfBlock (bs.getD ((ws₀.take (R₀.nh + i)).sum) default)
    have hi : R₀.nh + i < ws₀.length := by omega
    rw [hblk _ 0 (NeZero.pos k), Rounds.regroup_getD_eq _ sh bs _ (by omega)
      ((stage₁Of_take_succ_le K₀ K₁ ws₀ ws hi.le).trans hbs) default ⟨0, NeZero.pos k⟩
      (by
        rw [stage₁Of_getD K₀ K₁ ws₀ ws hi.le, ite_eq_left hi, List.getD_eq_getElem _ _ hi]
        exact hS.pos _ (List.getElem_mem hi)),
      stage₁Of_take_sum K₀ K₁ ws₀ ws hi.le, Nat.add_zero]
  | right m =>
    simp only [hitCoins, hitPosOf, Fin.append_right]
    have hg : 0 < G.groups := by unfold Geometry.groups; omega
    have hm : 1 + G.pins + m < k := by omega
    change slotF (grpAt (groupsOf G n (Rounds.regroup (stage₁Of G K₀ K₁ ws₀ ++ ws) sh bs)) k₀)
        (deepSlot G.deep₀ (1 + G.pins) k₀ m) = _
    rw [slotF, deepSlot, ite_eq_left hk₀, hk₀, grpAt_of_lt _ hg, hblk _ _ hm]
    change f128OfBlock ((Rounds.regroup (stage₁Of G K₀ K₁ ws₀ ++ ws) sh bs).getD (n + 0) default
      ⟨1 + G.pins + m, hm⟩) = _
    rw [Nat.add_zero, ← hl₀, Rounds.regroup_getD_eq _ sh bs _ (by rw [hl₀]; exact hlen)
      ((stage₁Of_take_succ_le K₀ K₁ ws₀ ws le_rfl).trans hbs) default ⟨1 + G.pins + m, hm⟩
      (by
        rw [stage₁Of_getD K₀ K₁ ws₀ ws le_rfl, ite_eq_right (lt_irrefl _)]
        simp only
        omega),
      stage₁Of_take_sum K₀ K₁ ws₀ ws le_rfl, List.take_length]

/-- **The hit coins of the hashed prover are uniform and independent, for any widths of the
rounds of the header and of the step list.** The statement of `hitCoins_regroup_uniform` for
the first stage `stage₁Of G K₀ K₁ ws₀`, with `ws₀` the widths of `R₀.withPoints.nh + np`
rounds that each squeeze a block (`hS`). The hit coins are still distinct squeezed blocks
(`hitPosOf_injective`). -/
theorem hitCoins_regroup_uniform_of {Θ : Type*} (np : ℕ) (x : Stmt) (k₀ : Fin G.lanes₀)
    (hk₀ : (k₀ : ℕ) = 0) (hkw : ∀ g, groupWidth G K₀ K₁ g ≤ k) {ws₀ : List ℕ}
    (hS : Singles ws₀ (R₀.withPoints.nh + np) k) (wsA ws : List ℕ)
    (hA : wsA = stage₁Of G K₀ K₁ ws₀ ++ ws) (sh : List (Fin k → Block))
    (hsh : wsA.length = sh.length) (ν : PMF Θ) {N : ℕ}
    (hN : (stage₁Of G K₀ K₁ ws₀).sum ≤ N) (c₁ : Θ → Fin N → Block)
    (hν : ν.map c₁ = uniform _) (bsOf rest : Θ → List Block)
    (hbs : ∀ θ, bsOf θ = List.ofFn (c₁ θ) ++ rest θ) :
    ν.map (fun θ => hitCoins (rustRawAt β h₁ h₂ K₀ K₁ hq₀ hq₁
      (R₀.withPoints.z (withPointsHeader header G.pins x
        (R₀.withPoints.decH fun i => blk ((Rounds.regroup wsA sh (bsOf θ)).getD i default) 0)))
      (groupsOf G (R₀.withPoints.nh + np) (Rounds.regroup wsA sh (bsOf θ)))) k₀) =
      uniform (Fin (G.pins + G.deep₀ k₀) → F128) := by
  subst hA
  obtain rfl : bsOf = fun θ => List.ofFn (c₁ θ) ++ rest θ := funext hbs
  have hlen : R₀.nh + G.pins ≤ ws₀.length := by
    rw [hS.length]
    exact Nat.le_add_right _ _
  let ι : Fin (G.pins + G.deep₀ k₀) → Fin N :=
    fun a => ⟨hitPosOf R₀ ws₀ k₀ a, (hitPosOf_lt R₀ K₀ K₁ ws₀ k₀ hk₀ a).trans_le hN⟩
  have hι : Function.Injective ι := fun a b h =>
    hitPosOf_injective R₀ hS.pos hlen k₀ (congrArg Fin.val h)
  have hfun : (fun θ => hitCoins (rustRawAt β h₁ h₂ K₀ K₁ hq₀ hq₁
      (R₀.withPoints.z (withPointsHeader header G.pins x
        (R₀.withPoints.decH fun i => blk ((Rounds.regroup
          (stage₁Of G K₀ K₁ ws₀ ++ ws) sh
            (List.ofFn (c₁ θ) ++ rest θ)).getD i default) 0)))
      (groupsOf G (R₀.withPoints.nh + np)
        (Rounds.regroup (stage₁Of G K₀ K₁ ws₀ ++ ws) sh
          (List.ofFn (c₁ θ) ++ rest θ)))) k₀) =
      (fun t a => f128OfBlock (t a)) ∘ (fun u => u ∘ ι) ∘ c₁ := by
    funext θ
    rw [hitCoins_regroup_of R₀ β h₁ h₂ K₀ K₁ hq₀ hq₁ np x k₀ hk₀ hkw hS ws sh hsh _
      (by rw [List.length_append, List.length_ofFn]; omega)]
    funext a
    simp only [Function.comp_apply]
    rw [List.getD_append _ _ _ _ (by rw [List.length_ofFn]; exact (ι a).isLt),
      getD_ofFn (c₁ θ) default (ι a).isLt]
  rw [hfun, ← PMF.map_comp, ← PMF.map_comp, hν, map_uniform_comp_injective ι hι,
    map_uniform_pi_map _ map_f128OfBlock]

end Hits

end PQZcash.Hinoki.ZK
