module

public import PQZcash.Hinoki.ZK.PallasBridge

@[expose] public section

/-!
# The replay of rows 1 to 10 has a final claim on every log of the schedule

`Pallas.pallasCong` of `PallasBridge` is the congruence of `pallas_bridge` for the final claim
of the public replay, and the empty congruence when the replay has none. This file proves that
the replay has one on every log that the schedule of a profile reaches before row 15, in either
branch of the products. So on a run of the prover of `Pallas.bridge`, the congruence is the one
of the final claim.

## The hypothesis on the profile

`Profile.Shaped`: every group has a factor, and with four products or more the products fit
the cube of the product sumcheck. With fewer than four products the Rust runs one sacrifice for
each product (`Exchange::mul`, `masked_pallas.rs:240-251`, READ at `8fd5d966`) and no product
sumcheck, and `Profile.Shaped` then asks only that every group has a factor: the replay of
`PallasRows` has the sacrifice inside row 5 (`sacStep`), and row 10 does not ask for the checks
of row 9. The theorems below ask for `Profile.Shaped`.

`Profile.Batched` is the case of four products or more, and `recovery_batched` proves it for
the Recovery profile with the groups `[2, 3, 4, 5, 3]`. `Profile.Batched.shaped` and
`Profile.shaped_of_unbatched` give `Profile.Shaped` in the two branches.

`padTotal p` is the number of pad words of the reduction (`Layout::words`,
`masked_pallas.rs:72-79`). The final claim names words below `Pallas.padWords`, so the
theorems ask that `padTotal p ≤ padWords`.

## The proof

Two facts about every log, with no schedule: the forms of the state name pad words below its
count (`GBound.next`), and the count is the sum of `padCount` (`foldl_gnext_n`). Then the
guards of the steps are followed along the labels of the schedule (`Leads`): rows 2 and 3
leave the linear message and the point, rows 4 and 5 leave each group with its factors and its
product (`leads_terminal`), row 6 leaves the claim after the projection, rows 7 to 9 the checks
of the product sumcheck when the products are batched, and row 10 the final claim
(`finalStep_out_isSome`). No message is read: the statement holds for every log with these
labels, honest or not.

## Results

* `gfold_out_isSome`: the replay of a log before row 15 has a final claim.
* `Pallas.final_claim_before`: on a reachable state before row 15, `Pallas.pallasCong` is the
  congruence of the final claim, it holds, and the claim is the slot values of the witness
  under the final weights.
* `Pallas.incoming_shaped`: `Bridge.Incoming` by that route, and `Pallas.incoming_batched` its
  case of a batched profile.
-/

namespace PQZcash.Hinoki.ZK

namespace Checks

section Below

variable {K : Type} [Field K] [DecidableEq K] {n : ℕ}

omit [Field K] [DecidableEq K] in
/-- A form that names words below `n` names words below a larger bound. -/
theorem Affine.Below.mono {n' : ℕ} {a : Affine K} (h : a.Below n) (hn : n ≤ n') : a.Below n' :=
  fun x hx => (h x hx).trans_le hn

omit [DecidableEq K] in
/-- A message sent under pad word `i` names that word. -/
theorem Affine.below_unmask {i : ℕ} (h : i < n) (m : K) : (Affine.unmask m i).Below n := by
  simp [Affine.Below, Affine.unmask, h]

omit [DecidableEq K] in
/-- The form of a pad word names that word. -/
theorem Affine.below_word {i : ℕ} (h : i < n) : (Affine.word i : Affine K).Below n := by
  simp [Affine.Below, Affine.word, h]

omit [DecidableEq K] in
/-- A masked product names its three words. -/
theorem Affine.below_product {s : ℕ} (h : s + 2 < n) (x y : K) :
    (Affine.product x y s).Below n := by
  intro t ht
  simp only [Affine.product, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl <;> dsimp only <;> omega

omit [DecidableEq K] in
/-- A sum of forms names the words of its parts. -/
theorem Affine.below_sumScaled (l : List (K × Affine K)) (h : ∀ x ∈ l, x.2.Below n) :
    (Affine.sumScaled l).Below n := by
  induction l with
  | nil => exact Affine.below_const _ _
  | cons x l ih =>
    exact (ih fun y hy => h y (List.mem_cons_of_mem _ hy)).addScaled
      (h x (List.mem_cons_self ..)) _

omit [DecidableEq K] in
/-- The claim after a round of the gate sumcheck names the words of the claim before it and the
`d` words of the round. -/
theorem Affine.below_gateForm {d s : ℕ} (r : K) {claim : Affine K} (m : Fin d → K)
    (hc : claim.Below n) (hs : s + d ≤ n) : (Affine.gateForm r claim m s).Below n :=
  (hc.scale r).addScaled (Affine.below_sumScaled _ fun x hx => by
    simp only [List.mem_map, List.mem_finRange, true_and] at hx
    obtain ⟨k, rfl⟩ := hx
    exact Affine.below_unmask (by have := k.isLt; omega) _) 1

omit [DecidableEq K] in
/-- The claim after a round of the product sumcheck names the words of its three parts. -/
theorem Affine.below_roundForm (x : K) {claim constant quadratic : Affine K}
    (hc : claim.Below n) (h0 : constant.Below n) (h2 : quadratic.Below n) :
    (Affine.roundForm x claim constant quadratic).Below n :=
  ((hc.scale _).addScaled h0 _).addScaled h2 _

end Below

end Checks

namespace Recovery

open PQZcash.Oracle PQZcash.Fields Schedule Checks Finset

/-! ## The profile -/

/-- The number of pad words of the Pallas reduction, the third word of each triple included
(`Layout::words`, `masked_pallas.rs:72-79`). -/
def padTotal (p : Profile) : ℕ := ((pallasSteps p).map (padCount p)).sum

/-- The profiles whose products are checked by the batched product sumcheck, as the replay of
`PallasRows` models it. No field mentions a witness or a prover.

* `batched`: there are at least four products (`batch_products`, `masked_pallas.rs:40-44`).
* `group_pos`: every group has a factor.
* `products_le`: the products fit the cube of the product sumcheck (`arity`,
  `masked_pallas.rs:300-303`). -/
structure Profile.Batched (p : Profile) : Prop where
  /-- There are at least four products. -/
  batched : p.batched = true
  /-- Every group has a factor. -/
  group_pos : ∀ d ∈ p.groups, 0 < d
  /-- The products fit the cube of the product sumcheck. -/
  products_le : p.products ≤ 2 ^ p.batchRounds

/-- The profiles for which the replay of `PallasRows` has a final claim, in either branch of
the products. No field mentions a witness or a prover.

* `group_pos`: every group has a factor.
* `products_le`: with four products or more, the products fit the cube of the product sumcheck
  (`arity`, `masked_pallas.rs:300-303`, READ at `aebabca8`). Below four products there is no
  product sumcheck (`finish`, `masked_pallas.rs:372-374`, READ at `8fd5d966`), and nothing is
  asked. -/
structure Profile.Shaped (p : Profile) : Prop where
  /-- Every group has a factor. -/
  group_pos : ∀ d ∈ p.groups, 0 < d
  /-- With four products or more, the products fit the cube of the product sumcheck. -/
  products_le : p.batched = true → p.products ≤ 2 ^ p.batchRounds

/-- A batched profile has the shape. -/
theorem Profile.Batched.shaped {p : Profile} (h : p.Batched) : p.Shaped :=
  ⟨h.group_pos, fun _ => h.products_le⟩

/-- A profile below four products has the shape when every group has a factor. -/
theorem Profile.shaped_of_unbatched {p : Profile} (hb : p.batched = false)
    (hg : ∀ d ∈ p.groups, 0 < d) : p.Shaped :=
  ⟨hg, fun h => absurd (hb.symm.trans h) Bool.false_ne_true⟩

/-- The Recovery profile with the groups `[2, 3, 4, 5, 3]` is batched: it has 12 products. -/
theorem recovery_batched (slackBits : ℕ) : (Profile.recovery [2, 3, 4, 5, 3] slackBits).Batched :=
  ⟨rfl, (by decide : ∀ d ∈ [2, 3, 4, 5, 3], 0 < d), (by decide : 12 ≤ 2 ^ 4)⟩

/-- The Pallas reduction of Recovery has 143 pad words, for the groups `[2, 3, 4, 5, 3]`: 93 of
the messages, 36 of the 12 products, 8 of the rounds and 6 of the last sacrifice. -/
theorem recovery_padTotal (slackBits : ℕ) :
    padTotal (Profile.recovery [2, 3, 4, 5, 3] slackBits) = 143 :=
  (by decide : padTotal (Profile.recovery [2, 3, 4, 5, 3] 0) = 143)

/-! ## The words that the forms of the state name -/

section Bound

variable {Fp : Type} [Field Fp] [DecidableEq Fp] {p : Profile}

/-- Every form of the state names pad words below `k`, and the three words of every product are
below `k`. The final claim of row 10 is defined when its form names words below the count of the
state, and this is the invariant that gives it. -/
structure GBound (k : ℕ) (st : GState p Fp) : Prop where
  /-- The linear message. -/
  lin : st.lin.Below k
  /-- The claim of the gate sumcheck. -/
  claim : st.claim.Below k
  /-- The terminal factors. -/
  fac : ∀ g j, (st.fac g j).Below k
  /-- The products of the groups. -/
  prod : ∀ g, (st.prod g).Below k
  /-- The three words of a product. -/
  starts : ∀ s ∈ st.starts, s + 2 < k
  /-- The checks. -/
  checks : ∀ c ∈ st.checks, c.Below k
  /-- The claim after the projection. -/
  proj : ∀ a, st.proj = some a → a.Below k
  /-- The claim of the product sumcheck. -/
  bclaim : st.bclaim.Below k

namespace GBound

variable {k : ℕ} {st : GState p Fp}

omit [Field Fp] [DecidableEq Fp] in
/-- The bound holds for every larger `k'`. Used when a step raises the count of the state. -/
theorem mono {k' : ℕ} (h : GBound k st) (hk : k ≤ k') : GBound k' st where
  lin := h.lin.mono hk
  claim := h.claim.mono hk
  fac := fun g j => (h.fac g j).mono hk
  prod := fun g => (h.prod g).mono hk
  starts := fun s hs => (h.starts s hs).trans_le hk
  checks := fun c hc => (h.checks c hc).mono hk
  proj := fun a ha => (h.proj a ha).mono hk
  bclaim := h.bclaim.mono hk

omit [Field Fp] [DecidableEq Fp] in
/-- The bound does not read the count of the state. -/
theorem setN (h : GBound k st) (n : ℕ) : GBound k { st with n := n } :=
  ⟨h.lin, h.claim, h.fac, h.prod, h.starts, h.checks, h.proj, h.bclaim⟩

omit [Field Fp] [DecidableEq Fp] in
/-- The bound does not read `frozen`. -/
theorem setFrozen (h : GBound k st) (b : Bool) : GBound k { st with frozen := b } :=
  ⟨h.lin, h.claim, h.fac, h.prod, h.starts, h.checks, h.proj, h.bclaim⟩

omit [DecidableEq Fp] in
/-- The state of an empty log names no word. -/
theorem init (k : ℕ) (e : Fin p.eqLog → Fp) :
    GBound k { (GState.init : GState p Fp) with eq := e } where
  lin := Affine.below_const _ _
  claim := Affine.below_const _ _
  fac := fun _ _ => Affine.below_const _ _
  prod := fun _ => Affine.below_const _ _
  starts := fun s hs => by simp [GState.init] at hs
  checks := fun c hc => by simp [GState.init] at hc
  proj := fun a ha => by simp [GState.init] at ha
  bclaim := Affine.below_const _ _

omit [Field Fp] [DecidableEq Fp] in
/-- Forgetting what rows 4 to 10 left keeps the bound: the forms it keeps are unchanged, and it
leaves no product, check or projected claim. -/
theorem toRounds (h : GBound k st) : GBound k st.toRounds where
  lin := h.lin
  claim := h.claim
  fac := h.fac
  prod := h.prod
  starts := fun s hs => by simp [GState.toRounds] at hs
  checks := fun c hc => by simp [GState.toRounds] at hc
  proj := fun a ha => by simp [GState.toRounds] at ha
  bclaim := h.bclaim

omit [Field Fp] [DecidableEq Fp] in
/-- Forgetting what rows 6 to 10 left keeps the bound. -/
theorem toFactors (h : GBound k st) : GBound k st.toFactors where
  lin := h.lin
  claim := h.claim
  fac := h.fac
  prod := h.prod
  starts := h.starts
  checks := h.checks
  proj := fun a ha => by simp [GState.toFactors] at ha
  bclaim := h.bclaim

omit [Field Fp] [DecidableEq Fp] in
/-- The first word of product `i` is below the bound, with its two neighbours. -/
theorem start_lt (h : GBound k st) {i : ℕ} (hi : i < st.starts.length) :
    st.starts.getD i 0 + 2 < k :=
  h.starts _ (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)

omit [DecidableEq Fp] in
/-- The form of the first table of the product sumcheck names words below the bound: it reads
the first word of each product. -/
theorem leftForm (h : GBound k st) : st.leftForm.Below k :=
  Affine.below_sumScaled _ fun x hx => by
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    exact Affine.below_word (by have := h.start_lt hi; omega)

omit [DecidableEq Fp] in
/-- The form of the second table of the product sumcheck names words below the bound: it reads
the second word of each product. -/
theorem rightForm (h : GBound k st) : st.rightForm.Below k :=
  Affine.below_sumScaled _ fun x hx => by
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    exact Affine.below_word (by have := h.start_lt hi; omega)

omit [DecidableEq Fp] in
/-- The claim of the product sumcheck before its rounds names words below the bound: it reads
the third word of each product. -/
theorem mixForm (h : GBound k st) (mix : List Fp) : (st.mixForm mix).Below k :=
  Affine.below_sumScaled _ fun x hx => by
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    exact Affine.below_word (h.start_lt hi)

omit [DecidableEq Fp] in
/-- The final form names words below the bound, when the claim does. -/
theorem value (h : GBound k st) {a : Affine Fp} (ha : a.Below k) (η : Fp) :
    (st.value a η).Below k :=
  ha.addScaled (Affine.below_sumScaled _ fun x hx => by
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    exact h.checks _ (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)) 1

omit [DecidableEq Fp] in
/-- Row 2 names one more word. -/
theorem linStep (h : GBound st.n st) (gate : (Fin p.eqLog → Fp) → Gate Fp) (m : Fp) :
    GBound (st.n + 1) (linStep gate st m) :=
  { (h.mono (Nat.le_succ _)).toRounds with
    lin := Affine.below_unmask (Nat.lt_succ_self _) _
    claim := (Affine.below_const _ _).addScaled
      (Affine.below_unmask (Nat.lt_succ_self _) _) _ }

omit [DecidableEq Fp] in
/-- A round of row 3 names `degree` more words. -/
theorem gateStep (h : GBound st.n st) (m : Fin p.degree → Fp) (r : Fp) :
    GBound (st.n + p.degree) (gateStep st m r) :=
  { (h.mono (Nat.le_add_right _ _)).toRounds with
    claim := Affine.below_gateForm r m (h.claim.mono (Nat.le_add_right _ _)) le_rfl }

omit [DecidableEq Fp] in
/-- Row 4 names one more word. -/
theorem facStep (h : GBound st.n st) (g j : ℕ) (m : Fp) :
    GBound (st.n + 1) (facStep st g j m) :=
  { (h.mono (Nat.le_succ _)).toFactors with
    fac := fun g' j' => by
      change (if g' = g ∧ j' = j then Affine.unmask m st.n else st.fac g' j').Below _
      split
      · exact Affine.below_unmask (Nat.lt_succ_self _) _
      · exact (h.fac g' j').mono (Nat.le_succ _)
    prod := fun g' => by
      change (if g' = g ∧ j = 0 then Affine.unmask m st.n else st.prod g').Below _
      split
      · exact Affine.below_unmask (Nat.lt_succ_self _) _
      · exact (h.prod g').mono (Nat.le_succ _) }

omit [DecidableEq Fp] in
/-- Row 5 names three more words when it has operands, and none otherwise. -/
theorem opStep (h : GBound st.n st) (g j : ℕ) (o : Option (Fp × Fp)) (hk : st.n ≤ k)
    (ho : o.isSome = true → st.n + 3 ≤ k) : GBound k (opStep st g j o) := by
  have bad : GBound k
      { st.toFactors with count := fun g' => if g' = g then 0 else st.count g' } :=
    { (h.mono hk).toFactors with }
  match o with
  | none => exact bad
  | some (x, y) =>
    have h3 := ho rfl
    unfold Recovery.opStep
    dsimp only
    split
    · exact { (h.mono hk).toFactors with
        prod := fun g' => by
          change (if g' = g then Affine.product x y st.n else st.prod g').Below _
          split
          · exact Affine.below_product (by omega) _ _
          · exact (h.prod g').mono hk
        starts := fun s hs => by
          change s ∈ st.starts ++ [st.n] at hs
          rcases List.mem_append.1 hs with hs | hs
          · exact (h.starts s hs).trans_le hk
          · obtain rfl := List.mem_singleton.1 hs
            omega
        checks := fun c hc => by
          change c ∈ st.checks ++ [_, _] at hc
          rcases List.mem_append.1 hc with hc | hc
          · exact (h.checks c hc).mono hk
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl
            · exact (Affine.below_unmask (by omega) _).addScaled ((h.prod g).mono hk) _
            · exact (Affine.below_unmask (by omega) _).addScaled ((h.fac g j).mono hk) _ }
    · exact bad

omit [DecidableEq Fp] in
/-- The sacrifice of row 5 names the six words of its product. -/
theorem sacStep (h : GBound k st) (n : ℕ) (s : Option (Fp × Fp × Fp))
    (hs : s.isSome = true → n + 6 ≤ k) : GBound k (sacStep st n s) := by
  match s with
  | none => exact h
  | some (τ, d, e) =>
    have h6 := hs rfl
    exact { h with
      checks := fun c hc => by
        change c ∈ st.checks ++ [_, _, _] at hc
        rcases List.mem_append.1 hc with hc | hc
        · exact h.checks c hc
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl
          · exact ((Affine.below_const _ _).addScaled (Affine.below_word (by omega)) _).addScaled
              (Affine.below_word (by omega)) _
          · exact ((Affine.below_const _ _).addScaled (Affine.below_word (by omega)) _).addScaled
              (Affine.below_word (by omega)) _
          · exact ((((Affine.below_const _ _).addScaled (Affine.below_word (by omega))
              _).addScaled (Affine.below_word (by omega)) _).addScaled
                (Affine.below_word (by omega)) _).addScaled (Affine.below_word (by omega)) _ }

omit [DecidableEq Fp] in
/-- Row 6 names no new word. -/
theorem projStep (h : GBound k st) (η : Fp) : GBound k (projStep st η) := by
  unfold Recovery.projStep
  split
  · exact { h.toFactors with
      checks := fun c hc => by
        change c ∈ st.checks ++ [_] at hc
        rcases List.mem_append.1 hc with hc | hc
        · exact h.checks c hc
        · obtain rfl := List.mem_singleton.1 hc
          refine (Affine.below_sumScaled _ fun x hx => ?_).addScaled h.claim _
          simp only [List.mem_map, List.mem_range] at hx
          obtain ⟨g, -, rfl⟩ := hx
          exact h.prod g
      proj := fun a ha => by
        obtain rfl := Option.some.inj ha
        refine h.lin.addScaled (Affine.below_sumScaled _ fun x hx => ?_) _
        simp only [List.mem_map, List.mem_range] at hx
        obtain ⟨g, -, rfl⟩ := hx
        refine Affine.below_sumScaled _ fun y hy => ?_
        simp only [List.mem_map, List.mem_range] at hy
        obtain ⟨j, -, rfl⟩ := hy
        exact h.fac g j }
  · exact { h.toFactors with }

omit [DecidableEq Fp] in
/-- Row 7 names no new word. -/
theorem mixStep (h : GBound k st) (mix : List Fp) : GBound k (mixStep st mix) :=
  { h with bclaim := h.mixForm mix }

omit [DecidableEq Fp] in
/-- A round of row 8 names two more words. -/
theorem broundStep (h : GBound st.n st) (m₀ m₁ x : Fp) :
    GBound (st.n + 2) (broundStep st m₀ m₁ x) :=
  { h.mono (Nat.le_add_right _ _) with
    bclaim := Affine.below_roundForm x (h.bclaim.mono (Nat.le_add_right _ _))
      (Affine.below_unmask (by omega) _) (Affine.below_unmask (by omega) _) }

omit [DecidableEq Fp] in
/-- Row 9 names six more words. -/
theorem termStep (h : GBound st.n st) (x y τ d e : Fp) :
    GBound (st.n + 6) (termStep st x y τ d e) := by
  have h' := h.mono (Nat.le_add_right st.n 6)
  unfold Recovery.termStep
  split
  · exact { h' with
      checks := fun c hc => by
        change c ∈ st.checks ++ [_, _, _, _, _, _] at hc
        rcases List.mem_append.1 hc with hc | hc
        · exact h'.checks c hc
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
          · exact (Affine.below_unmask (by omega) _).addScaled h'.leftForm _
          · exact (Affine.below_unmask (by omega) _).addScaled h'.rightForm _
          · exact ((Affine.below_const _ _).addScaled (Affine.below_word (by omega)) _).addScaled
              (Affine.below_word (by omega)) _
          · exact ((Affine.below_const _ _).addScaled (Affine.below_word (by omega)) _).addScaled
              (Affine.below_word (by omega)) _
          · exact ((((Affine.below_const _ _).addScaled (Affine.below_word (by omega))
              _).addScaled (Affine.below_word (by omega)) _).addScaled
                (Affine.below_word (by omega)) _).addScaled (Affine.below_word (by omega)) _
          · exact (Affine.below_product (by omega) _ _).addScaled h'.bclaim _ }
  · exact { h' with }

omit [DecidableEq Fp] in
/-- Row 10 names no new word. -/
theorem finalStep (h : GBound k st) (N : ℕ) (η : Fp) : GBound k (finalStep N st η) :=
  { h with }

end GBound

end Bound

/-! ## Two facts about every log -/

section Fold

variable {Fp Fq2 : Type} [Field Fp] [DecidableEq Fp] [Field Fq2] [DecidableEq Fq2] {p : Profile}

/-- A record has operands, in either branch. -/
theorem opMsg_some (b : Bool) (rec : (opKind b).Record (sorts Fp Fq2)) :
    ∃ x y, opMsg b rec = some (x, y) := by
  cases b <;> exact ⟨_, _, rfl⟩

/-- The operands have at least the three pad words of a triple. -/
theorem three_le_opCount (b : Bool) : 3 ≤ opCount b := by
  cases b <;> decide

/-- A record with a sacrifice is of the branch below four products, which has six pad words. -/
theorem opCount_of_opSac (b : Bool) (rec : (opKind b).Record (sorts Fp Fq2))
    (h : (opSac b rec).isSome = true) : opCount b = 6 := by
  cases b with
  | true => cases h
  | false => rfl

/-- **Every form of the state names pad words below its count, after one more record.** No
honesty is asked: the record is any record. Each step names the words from the count of the
state on, as many as `padCount` gives its row. -/
theorem GBound.next (N : ℕ) (gate : (Fin p.eqLog → Fp) → Gate Fp) {st : GState p Fp}
    (h : GBound st.n st) (ev : Event p Fp Fq2) :
    GBound (gnext N gate st ev).n (gnext N gate st ev) := by
  cases hf : st.frozen with
  | true =>
    rw [gnext_of_frozen ev hf]
    exact (h.mono (Nat.le_add_right _ _)).setN _
  | false =>
    rw [gnext_of_live ev hf]
    refine GBound.setN ?_ _
    obtain ⟨l, rec⟩ := ev
    cases l with
    | headerWork => exact GBound.init _ _
    | pallasLinear => exact h.linStep gate _
    | pallasRound _ => exact h.gateStep _ _
    | terminalFactor g j => exact h.facStep g j _
    | productOperands g j =>
      exact GBound.sacStep (h.opStep g j _ (Nat.le_add_right _ _) fun _ =>
        Nat.add_le_add_left (three_le_opCount p.batched) _) _ _ fun hs =>
          Nat.add_le_add_left (opCount_of_opSac p.batched rec hs).ge _
    | projection => exact (h.mono (Nat.le_add_right _ _)).projStep _
    | batchMix => exact (h.mono (Nat.le_add_right _ _)).mixStep _
    | batchRound _ => exact h.broundStep _ _ _
    | batchTerminal => exact h.termStep _ _ _ _ _
    | pallasFinal => exact (h.mono (Nat.le_add_right _ _)).finalStep _ _
    | columns => exact (h.mono (Nat.le_add_right _ _)).setFrozen true
    | _ => exact h.mono (Nat.le_add_right _ _)

/-- The forms of the state after more records name pad words below its count. -/
theorem GBound.foldl (N : ℕ) (gate : (Fin p.eqLog → Fp) → Gate Fp) :
    ∀ (evs : List (Event p Fp Fq2)) {st : GState p Fp}, GBound st.n st →
      GBound (evs.foldl (gnext N gate) st).n (evs.foldl (gnext N gate) st)
  | [], _, h => h
  | ev :: evs, _, h => GBound.foldl N gate evs (h.next N gate ev)

/-- The count of the state after more records: each record adds `padCount` of its row. -/
theorem foldl_gnext_n (N : ℕ) (gate : (Fin p.eqLog → Fp) → Gate Fp) :
    ∀ (evs : List (Event p Fp Fq2)) (st : GState p Fp),
      (evs.foldl (gnext N gate) st).n = st.n + ((evs.map Sigma.fst).map (padCount p)).sum
  | [], _ => rfl
  | ev :: evs, st => by
    rw [List.foldl_cons, foldl_gnext_n N gate evs, List.map_cons, List.map_cons, List.sum_cons,
      ← Nat.add_assoc]
    rfl

/-- A stopped state keeps its final claim. -/
theorem foldl_gnext_frozen (N : ℕ) (gate : (Fin p.eqLog → Fp) → Gate Fp) :
    ∀ (evs : List (Event p Fp Fq2)) (st : GState p Fp), st.frozen = true →
      (evs.foldl (gnext N gate) st).out = st.out
  | [], _, _ => rfl
  | ev :: evs, st, h => by
    rw [List.foldl_cons, foldl_gnext_frozen N gate evs _ (by rw [gnext_of_frozen ev h]; exact h),
      gnext_of_frozen ev h]

omit [DecidableEq Fp] in
/-- **Row 10 gives a final claim** when the claim after the projection is there, the checks of
row 9 are there or the products are not batched, the forms name words below the count, and the
count is at most `N`. -/
theorem finalStep_out_isSome {N : ℕ} {st : GState p Fp} (hB : GBound st.n st)
    (hp : st.proj.isSome = true) (ht : st.tOk = true ∨ p.batched = false) (hn : st.n ≤ N)
    (η : Fp) :
    (finalStep N st η).out.isSome = true := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hp
  have hbel : ∀ x ∈ (st.value a η).terms, x.1 < st.n := hB.value (hB.proj a ha) η
  change (st.proj.bind fun a =>
    if (st.tOk = true ∨ p.batched = false) ∧ st.n ≤ N ∧
        ∀ x ∈ (st.value a η).terms, x.1 < st.n then
      some (st.value a η) else none).isSome = true
  rw [ha, Option.bind_some, ite_eq_left ⟨ht, hn, hbel⟩]
  rfl

/-! ## The guards along the labels -/

variable (Fq2) in
/-- Every log with the labels `L` takes a state of `pre` to a state of `post`. The messages of
the log are not read. -/
def Leads (N : ℕ) (gate : (Fin p.eqLog → Fp) → Gate Fp) (L : List Label)
    (pre post : GState p Fp → Prop) : Prop :=
  ∀ (st : GState p Fp) (evs : List (Event p Fp Fq2)), evs.map Sigma.fst = L → pre st →
    post (evs.foldl (gnext N gate) st)

namespace Leads

variable {N : ℕ} {gate : (Fin p.eqLog → Fp) → Gate Fp} {pre mid post : GState p Fp → Prop}

/-- No labels: the empty log leaves the state as it is, so `pre` must give `post`. -/
theorem nil (h : ∀ st, pre st → post st) : Leads Fq2 N gate [] pre post := by
  intro st evs he hp
  obtain rfl := List.map_eq_nil_iff.1 he
  exact h st hp

/-- The labels `L₁` then `L₂` go from `pre` to `post` through `mid`. -/
theorem append {L₁ L₂ : List Label} (h₁ : Leads Fq2 N gate L₁ pre mid)
    (h₂ : Leads Fq2 N gate L₂ mid post) : Leads Fq2 N gate (L₁ ++ L₂) pre post := by
  intro st evs he hp
  obtain ⟨e₁, e₂, rfl, he₁, he₂⟩ := List.map_eq_append_iff.1 he
  rw [List.foldl_append]
  exact h₂ _ e₂ he₂ (h₁ st e₁ he₁ hp)

/-- One row: a statement about one record with its label. -/
theorem single {l : Label}
    (h : ∀ (st : GState p Fp) (rec : (kind p l).Record (sorts Fp Fq2)), pre st →
      post (gnext N gate st (⟨l, rec⟩ : Event p Fp Fq2))) : Leads Fq2 N gate [l] pre post := by
  intro st evs he hp
  obtain ⟨ev, rfl, rfl⟩ := List.map_eq_singleton_iff.1 he
  exact h st ev.2 hp

/-- A stronger precondition and a weaker postcondition. -/
theorem weaken {L : List Label} {pre' post' : GState p Fp → Prop}
    (h : Leads Fq2 N gate L pre post) (hpre : ∀ st, pre' st → pre st)
    (hpost : ∀ st, post st → post' st) : Leads Fq2 N gate L pre' post' :=
  fun st evs he hp => hpost _ (h st evs he (hpre st hp))

/-- A loop: the lists `f 0` to `f (k - 1)` with an invariant indexed by the count. -/
theorem flatMap_range {f : ℕ → List Label} {inv : ℕ → GState p Fp → Prop} :
    ∀ k, (∀ i < k, Leads Fq2 N gate (f i) (inv i) (inv (i + 1))) →
      Leads Fq2 N gate ((List.range k).flatMap f) (inv 0) (inv k)
  | 0, _ => nil fun _ h => h
  | k + 1, h => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    exact (flatMap_range k fun i hi => h i (Nat.lt_succ_of_lt hi)).append
      (h k (Nat.lt_succ_self k))

/-- A loop of single rows. -/
theorem map_range {f : ℕ → Label} {inv : ℕ → GState p Fp → Prop} (k : ℕ)
    (h : ∀ i < k, Leads Fq2 N gate [f i] (inv i) (inv (i + 1))) :
    Leads Fq2 N gate ((List.range k).map f) (inv 0) (inv k) := by
  rw [List.map_eq_flatMap]
  exact flatMap_range (f := fun i => [f i]) k h

end Leads

/-! ### The states between the rows -/

/-- After `k` rounds of row 3: the linear message is there, and the point has `k` challenges. -/
def AfterRounds (k : ℕ) (st : GState p Fp) : Prop :=
  st.frozen = false ∧ st.linOk = true ∧ st.point.length = k ∧ st.starts = []

/-- The first `G` groups have their factors and the product of all of them. -/
def GroupsDone (G : ℕ) (st : GState p Fp) : Prop :=
  ∀ g < G, st.count g = p.groups.getD g 0 ∧ ∀ j < p.groups.getD g 0, st.facOk g j = true

/-- After the steps of the first `G` groups. -/
def AfterGroups (G : ℕ) (st : GState p Fp) : Prop :=
  st.frozen = false ∧ st.linOk = true ∧ st.point.length = p.gateRounds ∧ GroupsDone G st ∧
    st.starts.length = ((p.groups.take G).map (· - 1)).sum

/-- Inside group `G`, after its first `i + 1` factors and `i` products. -/
def InGroup (G i : ℕ) (st : GState p Fp) : Prop :=
  st.frozen = false ∧ st.linOk = true ∧ st.point.length = p.gateRounds ∧ GroupsDone G st ∧
    st.count G = i + 1 ∧ (∀ j ≤ i, st.facOk G j = true) ∧
    st.starts.length = ((p.groups.take G).map (· - 1)).sum + i

/-- After row 6: the claim after the projection is there. -/
def AfterProjection (st : GState p Fp) : Prop :=
  st.frozen = false ∧ st.proj.isSome = true ∧ st.starts.length = p.products

/-- After `k` rounds of row 8. -/
def AfterBatch (k : ℕ) (st : GState p Fp) : Prop :=
  st.frozen = false ∧ st.proj.isSome = true ∧ st.bOk = true ∧ st.bpoint.length = k

/-- Before row 10: the claim after the projection, and the checks of the last product of row 9
when the products are batched. -/
def AfterTerminal (st : GState p Fp) : Prop :=
  st.frozen = false ∧ st.proj.isSome = true ∧ (st.tOk = true ∨ p.batched = false)

variable (N : ℕ) (gate : (Fin p.eqLog → Fp) → Gate Fp)

variable (Fq2) in
/-- The slack row leaves an unfrozen state unfrozen. -/
theorem leads_slack :
    Leads Fq2 N gate [.slack] (fun st => st.frozen = false) (fun st => st.frozen = false) :=
  Leads.single fun st rec hf => by
    rw [gnext_of_live _ hf]
    exact hf

variable (Fq2) in
/-- The header work row leaves an unfrozen state unfrozen. -/
theorem leads_header :
    Leads Fq2 N gate [.headerWork] (fun st => st.frozen = false) (fun st => st.frozen = false) :=
  Leads.single fun st rec hf => by
    rw [gnext_of_live _ hf]
    rfl

variable (Fq2) in
/-- Row 2: the linear message is there, with no round yet. -/
theorem leads_linear :
    Leads Fq2 N gate [.pallasLinear] (fun st => st.frozen = false) (AfterRounds 0) :=
  Leads.single fun st rec hf => by
    rw [gnext_of_live _ hf]
    exact ⟨hf, rfl, rfl, rfl⟩

variable (Fq2) in
/-- A round of row 3 adds one challenge to the point. -/
theorem leads_round (k t : ℕ) :
    Leads Fq2 N gate [.pallasRound t] (AfterRounds k) (AfterRounds (k + 1)) :=
  Leads.single fun st rec ⟨hf, hl, hp, _⟩ => by
    rw [gnext_of_live _ hf]
    refine ⟨hf, hl, ?_, rfl⟩
    change (st.point ++ [rec.2 0]).length = k + 1
    rw [List.length_append, hp]
    rfl

variable (Fq2) in
/-- The first factor of group `G` starts its product. -/
theorem leads_first (G : ℕ) :
    Leads Fq2 N gate [.terminalFactor G 0] (AfterGroups G) (InGroup G 0) :=
  Leads.single fun st rec ⟨hf, hl, hp, hG, hs⟩ => by
    rw [gnext_of_live _ hf]
    refine ⟨hf, hl, hp, fun g hg => ?_, ?_, fun j hj => ?_, hs⟩
    · have hne : ¬(g = G ∧ (0 : ℕ) = 0) := fun h => absurd h.1 (Nat.ne_of_lt hg)
      refine ⟨?_, fun j hj => ?_⟩
      · change (if g = G ∧ (0 : ℕ) = 0 then 1 else st.count g) = _
        rw [ite_eq_right hne]
        exact (hG g hg).1
      · change (if g = G ∧ j = 0 then true else st.facOk g j) = true
        rw [ite_eq_right fun h => absurd h.1 (Nat.ne_of_lt hg)]
        exact (hG g hg).2 j hj
    · change (if G = G ∧ (0 : ℕ) = 0 then 1 else st.count G) = 0 + 1
      rw [ite_eq_left ⟨rfl, rfl⟩]
    · obtain rfl := Nat.le_zero.1 hj
      change (if G = G ∧ (0 : ℕ) = 0 then true else st.facOk G 0) = true
      rw [ite_eq_left ⟨rfl, rfl⟩]

variable (Fq2) in
/-- A further factor of group `G` leaves the count of the product as it was. -/
theorem leads_factor (G i : ℕ) :
    Leads Fq2 N gate [.terminalFactor G (i + 1)] (InGroup G i)
      (fun st => InGroup G i st ∧ st.facOk G (i + 1) = true) :=
  Leads.single fun st rec ⟨hf, hl, hp, hG, hc, hfac, hs⟩ => by
    rw [gnext_of_live _ hf]
    have hne : ∀ g, ¬(g = G ∧ i + 1 = 0) := fun g h => absurd h.2 (Nat.succ_ne_zero i)
    refine ⟨⟨hf, hl, hp, fun g hg => ⟨?_, fun j hj => ?_⟩, ?_, fun j hj => ?_, hs⟩, ?_⟩
    · change (if g = G ∧ i + 1 = 0 then 1 else st.count g) = _
      rw [ite_eq_right (hne g)]
      exact (hG g hg).1
    · change (if g = G ∧ j = i + 1 then true else st.facOk g j) = true
      rw [ite_eq_right fun h => absurd h.1 (Nat.ne_of_lt hg)]
      exact (hG g hg).2 j hj
    · change (if G = G ∧ i + 1 = 0 then 1 else st.count G) = i + 1
      rw [ite_eq_right (hne G)]
      exact hc
    · change (if G = G ∧ j = i + 1 then true else st.facOk G j) = true
      split
      · rfl
      · exact hfac j hj
    · change (if G = G ∧ i + 1 = i + 1 then true else st.facOk G (i + 1)) = true
      rw [ite_eq_left ⟨rfl, rfl⟩]

variable (Fq2) in
/-- The operands add factor `i + 1` to the product of group `G`, in either branch: a sacrifice
adds checks only. -/
theorem leads_operands (G i : ℕ) :
    Leads Fq2 N gate [.productOperands G (i + 1)]
      (fun st => InGroup G i st ∧ st.facOk G (i + 1) = true) (InGroup G (i + 1)) :=
  Leads.single fun st rec ⟨⟨hf, hl, hp, hG, hc, hfac, hs⟩, hnew⟩ => by
    rw [gnext_of_live _ hf]
    obtain ⟨x, y, hxy⟩ := opMsg_some p.batched rec
    have hgd : st.count G = i + 1 ∧ 0 < i + 1 ∧ st.facOk G (i + 1) = true :=
      ⟨hc, Nat.succ_pos i, hnew⟩
    obtain ⟨cs, e⟩ : ∃ cs,
        gstep N gate st (⟨.productOperands G (i + 1), rec⟩ : Event p Fp Fq2) =
          { st.toFactors with
            count := fun g' => if g' = G then i + 1 + 1 else st.count g'
            prod := fun g' => if g' = G then Affine.product x y st.n else st.prod g'
            starts := st.starts ++ [st.n]
            checks := cs } := by
      change ∃ cs, sacStep (opStep st G (i + 1) (opMsg p.batched rec)) st.n
        (opSac p.batched rec) = _
      rw [hxy]
      unfold opStep
      dsimp only
      rw [ite_eq_left hgd]
      cases opSac p.batched rec with
      | none => exact ⟨_, rfl⟩
      | some s =>
        obtain ⟨τ, d, e⟩ := s
        exact ⟨_, rfl⟩
    rw [e]
    refine ⟨hf, hl, hp, fun g hg => ⟨?_, (hG g hg).2⟩, ?_, fun j hj => ?_, ?_⟩
    · change (if g = G then i + 1 + 1 else st.count g) = _
      rw [ite_eq_right (Nat.ne_of_lt hg)]
      exact (hG g hg).1
    · change (if G = G then i + 1 + 1 else st.count G) = i + 1 + 1
      rw [ite_eq_left rfl]
    · rcases Nat.lt_or_ge j (i + 1) with h | h
      · exact hfac j (Nat.le_of_lt_succ h)
      · obtain rfl := Nat.le_antisymm hj h
        exact hnew
    · change (st.starts ++ [st.n]).length = _
      rw [List.length_append, hs]
      rfl

/-- The sum over one more group. -/
theorem sum_take_succ (l : List ℕ) (f : ℕ → ℕ) {G : ℕ} (hG : G < l.length) :
    ((l.take (G + 1)).map f).sum = ((l.take G).map f).sum + f (l.getD G 0) := by
  induction l generalizing G with
  | nil => simp at hG
  | cons a l ih =>
    cases G with
    | zero => simp
    | succ G =>
      have := ih (G := G) (by simpa using hG)
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.getD_cons_succ, this,
        Nat.add_assoc]

variable (Fq2) in
/-- The steps of group `G`: its first factor, then each further factor with its operands. -/
theorem leads_group {G d : ℕ} (hG : G < p.groups.length)
    (hd : p.groups.getD G 0 = d) (hpos : 0 < d) :
    Leads Fq2 N gate (groupSteps G d) (AfterGroups G) (AfterGroups (G + 1)) := by
  have hloop : Leads Fq2 N gate ((List.range (d - 1)).flatMap fun j =>
      [Label.terminalFactor G (j + 1), Label.productOperands G (j + 1)])
      (InGroup G 0) (InGroup G (d - 1)) :=
    Leads.flatMap_range (inv := fun i => InGroup G i) (d - 1) fun i _ =>
      (leads_factor Fq2 N gate G i).append (leads_operands Fq2 N gate G i)
  refine ((leads_first Fq2 N gate G).append hloop).weaken (fun _ h => h) ?_
  rintro st ⟨hf, hl, hp, hdone, hc, hfac, hs⟩
  refine ⟨hf, hl, hp, fun g hg => ?_, ?_⟩
  · rcases Nat.lt_or_ge g G with h | h
    · exact hdone g h
    · obtain rfl := Nat.le_antisymm (Nat.le_of_lt_succ hg) h
      rw [hd]
      exact ⟨by omega, fun j hj => hfac j (by omega)⟩
  · rw [sum_take_succ _ _ hG, hd, hs]

variable (Fq2) in
/-- **Rows 4 and 5 leave every group with its factors and its product**, in either branch of
the products. The steps of the
groups `ds` that follow the groups `pre` take the state after `pre` to the state after all
groups. -/
theorem leads_terminal (hg : ∀ d ∈ p.groups, 0 < d) :
    ∀ ds pre : List ℕ, p.groups = pre ++ ds →
      Leads Fq2 N gate (terminalSteps pre.length ds) (AfterGroups pre.length)
        (AfterGroups p.groups.length)
  | [], pre, h => by
    rw [h, List.append_nil]
    exact Leads.nil fun _ h => h
  | d :: ds, pre, h => by
    have ih := leads_terminal hg ds (pre ++ [d]) (by rw [h, List.append_assoc]; rfl)
    rw [List.length_append, List.length_singleton] at ih
    have hlen : pre.length < p.groups.length := by
      rw [h, List.length_append, List.length_cons]
      omega
    have hd : p.groups.getD pre.length 0 = d := by
      rw [h, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
      rfl
    exact (leads_group Fq2 N gate hlen hd
      (hg d (by rw [h]; exact List.mem_append_right _ (List.mem_cons_self ..)))).append ih

variable (Fq2) in
/-- Row 6: every group is ready, so the claim after the projection is defined. -/
theorem leads_projection (hg : ∀ d ∈ p.groups, 0 < d) :
    Leads Fq2 N gate [.projection] (AfterGroups p.groups.length) AfterProjection :=
  Leads.single fun st rec ⟨hf, hl, hp, hdone, hs⟩ => by
    rw [gnext_of_live _ hf]
    have hr : ready p st = true := by
      simp only [ready, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
      intro g hgl
      refine ⟨⟨hg _ ?_, (hdone g hgl).1⟩, (hdone g hgl).2⟩
      rw [List.getD_eq_getElem _ _ hgl]
      exact List.getElem_mem hgl
    have e : gstep N gate st (⟨.projection, rec⟩ : Event p Fp Fq2) = projStep st (rec 0) := rfl
    rw [e]
    unfold projStep
    rw [ite_eq_left ⟨hl, hp, hr⟩]
    refine ⟨hf, rfl, ?_⟩
    change st.starts.length = p.products
    rw [hs, List.take_length]
    rfl

variable (Fq2) in
/-- Row 7: the products fit the cube. -/
theorem leads_mix (hprod : p.products ≤ 2 ^ p.batchRounds) :
    Leads Fq2 N gate [.batchMix] AfterProjection (AfterBatch 0) :=
  Leads.single fun st rec ⟨hf, hp, hs⟩ => by
    rw [gnext_of_live _ hf]
    exact ⟨hf, hp, decide_eq_true (by rw [hs]; exact hprod), rfl⟩

variable (Fq2) in
/-- A round of row 8 adds one challenge to the point of the product sumcheck. -/
theorem leads_bround (k t : ℕ) :
    Leads Fq2 N gate [.batchRound t] (AfterBatch k) (AfterBatch (k + 1)) :=
  Leads.single fun st rec ⟨hf, hp, hb, hl⟩ => by
    rw [gnext_of_live _ hf]
    refine ⟨hf, hp, hb, ?_⟩
    change (st.bpoint ++ [rec.2 0]).length = k + 1
    rw [List.length_append, hl]
    rfl

variable (Fq2) in
/-- Row 9: the product sumcheck has all its rounds, so the checks of the last product are
there. -/
theorem leads_bterminal :
    Leads Fq2 N gate [.batchTerminal] (AfterBatch p.batchRounds) AfterTerminal :=
  Leads.single fun st rec ⟨hf, hp, hb, hl⟩ => by
    rw [gnext_of_live _ hf]
    have e : gstep N gate st (⟨.batchTerminal, rec⟩ : Event p Fp Fq2) =
        termStep st rec.1.1 rec.1.2 rec.2.1 rec.2.2.1.1 rec.2.2.1.2 := rfl
    rw [e]
    unfold termStep
    rw [ite_eq_left ⟨hb, hl⟩]
    exact ⟨hf, hp, Or.inl rfl⟩

/-- Rows 1 to 9, after the unused bits. Rows 7 to 9 are there when the products are batched
(`pallasSteps`). -/
def frontSteps (p : Profile) : List Label :=
  [.slack, .headerWork, .pallasLinear] ++ (List.range p.gateRounds).map .pallasRound ++
    terminalSteps 0 p.groups ++ [.projection] ++
    (if p.batched then
      [.batchMix] ++ (List.range p.batchRounds).map .batchRound ++ [.batchTerminal]
    else [])

/-- The schedule begins with rows 1 to 9, row 10 and row 11. -/
theorem schedule_eq_front (p : Profile) :
    schedule p = frontSteps p ++ [.pallasFinal] ++ [.columns] ++
      ((List.range p.logBits).map Label.fp64Round ++ [Label.context] ++ reductionSteps p ++
        ringSwitchSteps p) := by
  simp [schedule, pallasSteps, bridgeSteps, frontSteps]

/-- The pad words of rows 1 to 9 are all the pad words of the reduction. -/
theorem sum_padCount_front (p : Profile) :
    ((frontSteps p).map (padCount p)).sum = padTotal p := by
  simp [padTotal, pallasSteps, frontSteps, padCount]

variable (Fq2) in
/-- **Rows 1 to 9 leave the claim after the projection, and the checks of row 9 when the
products are batched**, on every log with their labels. Conditional on `hS : Profile.Shaped`. -/
theorem leads_front (hS : p.Shaped) :
    Leads Fq2 N gate (frontSteps p) (fun st => st.frozen = false) AfterTerminal := by
  have hrounds : Leads Fq2 N gate ((List.range p.gateRounds).map Label.pallasRound)
      (AfterRounds 0) (AfterRounds p.gateRounds) :=
    Leads.map_range (inv := fun k => AfterRounds k) p.gateRounds fun i _ =>
      leads_round Fq2 N gate i i
  have hterm : Leads Fq2 N gate (terminalSteps 0 p.groups) (AfterRounds p.gateRounds)
      (AfterGroups p.groups.length) :=
    (leads_terminal Fq2 N gate hS.group_pos p.groups [] rfl).weaken
      (fun st ⟨hf, hl, hp, hs⟩ => ⟨hf, hl, hp, fun g hg => absurd hg (Nat.not_lt_zero g), by
        rw [hs]
        rfl⟩) fun _ h => h
  have hbatch : Leads Fq2 N gate ((List.range p.batchRounds).map Label.batchRound)
      (AfterBatch 0) (AfterBatch p.batchRounds) :=
    Leads.map_range (inv := fun k => AfterBatch k) p.batchRounds fun i _ =>
      leads_bround Fq2 N gate i i
  have h3 : Leads Fq2 N gate [.slack, .headerWork, .pallasLinear] (fun st => st.frozen = false)
      (AfterRounds 0) :=
    (leads_slack Fq2 N gate).append ((leads_header Fq2 N gate).append (leads_linear Fq2 N gate))
  have hproj := (((h3.append hrounds).append hterm).append
    (leads_projection Fq2 N gate hS.group_pos))
  unfold frontSteps
  rcases Bool.eq_false_or_eq_true p.batched with hb | hb
  · rw [ite_eq_left hb]
    exact hproj.append (((leads_mix Fq2 N gate (hS.products_le hb)).append hbatch).append
      (leads_bterminal Fq2 N gate))
  · rw [ite_eq_right (fun h => Bool.false_ne_true (hb.symm.trans h)), List.append_nil]
    exact hproj.weaken (fun _ h => h) fun st ⟨hf, hp, _⟩ => ⟨hf, hp, Or.inr hb⟩

/-! ## The final claim -/

/-- A list that reaches `a` inside `A ++ B`, where `a` is not in `A`, begins with `A`. -/
theorem prefix_of_not_mem {α : Type} {X A B r : List α} {a : α} (h : X ++ a :: r = A ++ B)
    (ha : a ∉ A) : ∃ t, X = A ++ t := by
  rcases List.append_eq_append_iff.1 h with ⟨a', rfl, h'⟩ | ⟨c', rfl, -⟩
  · cases a' with
    | nil => exact ⟨[], by simp⟩
    | cons c cs =>
      obtain rfl := (List.cons.inj h').1
      exact absurd (List.mem_append_right _ (List.mem_cons_self ..)) ha
  · exact ⟨c', rfl⟩

/-- **The replay has a final claim on every log of the schedule before row 15.** For a profile
with `Profile.Shaped`, in either branch of the products, whose pad words are at most `N`, and
every log whose labels are those of the schedule up to some step before the Pallas quotient:
`out` of the state is `some`.

The log is any log with these labels: no message is read, and no prover is run. Conditional on
`hS : Profile.Shaped` and on `hN`, the room for the pad words. -/
theorem gfold_out_isSome (hS : p.Shaped) (hN : padTotal p ≤ N)
    (evs : List (Event p Fp Fq2)) (r : List Label)
    (h : evs.map Sigma.fst ++ Label.pallasQuotient :: r = schedule p) :
    (gfold N gate evs).out.isSome = true := by
  -- The log begins with rows 1 to 11.
  rw [schedule_eq_front p] at h
  have hnot : Label.pallasQuotient ∉ frontSteps p ++ [.pallasFinal] ++ [.columns] := by
    intro hmem
    have hsub : frontSteps p ++ [Label.pallasFinal] ++ [Label.columns] =
        Label.slack :: (pallasSteps p ++ [Label.columns]) := by
      simp [frontSteps, pallasSteps]
    rw [hsub] at hmem
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, reduceCtorEq,
      false_or] at hmem
    exact (pallasRow_pallasSteps p _ hmem).elim
  obtain ⟨t, ht⟩ := prefix_of_not_mem h hnot
  obtain ⟨e₁₂, e₃, rfl, he₁₂, -⟩ := List.map_eq_append_iff.1 ht
  obtain ⟨e₁, ec, rfl, he₁, hec⟩ := List.map_eq_append_iff.1 he₁₂
  obtain ⟨e₀, ef, rfl, he₀, hef⟩ := List.map_eq_append_iff.1 he₁
  obtain ⟨⟨lf, recf⟩, rfl, hlf⟩ := List.map_eq_singleton_iff.1 hef
  obtain ⟨⟨lc, recc⟩, rfl, hlc⟩ := List.map_eq_singleton_iff.1 hec
  obtain rfl : lf = Label.pallasFinal := hlf
  obtain rfl : lc = Label.columns := hlc
  -- The state after rows 1 to 9.
  have h9 := leads_front Fq2 N gate hS GState.init e₀ he₀ rfl
  obtain ⟨hf, hp, htk⟩ := h9
  have hbound : GBound (e₀.foldl (gnext N gate) GState.init).n
      (e₀.foldl (gnext N gate) GState.init) :=
    GBound.foldl N gate e₀ (GBound.init 0 fun _ => 0)
  have hn : (e₀.foldl (gnext N gate) GState.init).n = padTotal p := by
    rw [foldl_gnext_n, he₀, sum_padCount_front p]
    exact Nat.zero_add _
  -- Row 10 gives the claim, row 11 stops the state, and a stopped state keeps it.
  have hout := finalStep_out_isSome hbound hp htk (hn.trans_le hN) (recf 0)
  have hf₁ : (gnext N gate (e₀.foldl (gnext N gate) GState.init)
      (⟨.pallasFinal, recf⟩ : Event p Fp Fq2)).frozen = false := by
    rw [gnext_of_live _ hf]
    exact hf
  have hf₂ : (gnext N gate (gnext N gate (e₀.foldl (gnext N gate) GState.init)
      (⟨.pallasFinal, recf⟩ : Event p Fp Fq2)) (⟨.columns, recc⟩ : Event p Fp Fq2)).frozen =
        true := by
    rw [gnext_of_live _ hf₁]
    rfl
  rw [gfold, List.foldl_append, List.foldl_append, List.foldl_append, List.foldl_cons,
    List.foldl_nil, List.foldl_cons, List.foldl_nil, foldl_gnext_frozen N gate e₃ _ hf₂,
    gnext_of_live _ hf₁, gnext_of_live _ hf]
  exact hout

end Fold

/-! ## Along a run -/

section Data

variable {Fp Fq2 : Type} [Field Fp] [DecidableEq Fp] [Field Fq2] [DecidableEq Fq2]
  {Stmt Wit Hd Pins : Type} {p : Profile} {q m words : ℕ}
  (A : Pallas p words q m Fp Fq2 Stmt Wit Hd Pins)

/-- The replay of a `Pallas` has a final claim on every log of the schedule before row 15.
Conditional on `hS` and on `hpad`: the pad words of the reduction are at most `padWords`. -/
theorem Pallas.state_out_isSome (hS : p.Shaped) (hpad : padTotal p ≤ A.padWords)
    (ctx : Ctx Stmt Hd Pins) {evs : List (Event p Fp Fq2)} {r : List Label}
    (h : evs.map Sigma.fst ++ Label.pallasQuotient :: r = schedule p) :
    (A.state ctx evs).out.isSome = true :=
  gfold_out_isSome A.padWords (A.gate ctx) hS hpad evs r h

/-- **On a log of the schedule before row 15, `pallasCong` is the congruence of the final
claim.** There is a final claim `a`, and the congruence is that of `pallas_bridge` for `a` and
the masked column sums of row 11, with the modulus `m`. Its terms are the pad bits of the
columns and of the pad words. -/
theorem Pallas.pallasCong_eq (hS : p.Shaped) (hpad : padTotal p ≤ A.padWords)
    (ctx : Ctx Stmt Hd Pins) {evs : List (Event p Fp Fq2)} {r : List Label}
    (h : evs.map Sigma.fst ++ Label.pallasQuotient :: r = schedule p) :
    ∃ a, (A.state ctx evs).out = some a ∧
      A.pallasCong ctx evs =
        A.C.cong (A.bridgeTerms (bfold (A.columnTerms ctx) evs).masked a)
          (A.bridgeTarget (bfold (A.columnTerms ctx) evs).masked a) := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (A.state_out_isSome hS hpad ctx h)
  exact ⟨a, ha, by rw [Pallas.pallasCong, ha]⟩

end Data

section Reachable

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd Pins Why : Type} {p : Profile} {q m : ℕ}
  {P : Compiled p Fp Fq2 Stmt Hd Pins} {Src : Source p Fp Fq2 Stmt Hd Pins}
  {A : Pallas p P.witnessWords q m Fp Fq2 Stmt Wit Hd Pins}
  {ν : Laws (sorts Fp Fq2) HC} {Satisfies : Stmt → Wit → Prop} {header : Stmt → HC → Hd}

/-- **Before row 15 the congruence is that of the final claim, and it holds.** For the prover
`Rows.model` of the rows of `Pallas.bridge`, in either branch of the products, on every
reachable state before row 15 there is a final claim `a` of the replay such that:

* `Pallas.pallasCong` is the congruence of `pallas_bridge` for `a` and the masked column sums;
* that congruence holds for the committed bits;
* `a` names pad words below `padWords`, and on the pad words drawn its value is the slot values
  of the witness under the final weights.

Conditional on `hS : Profile.Shaped` and `hpad`, on the numbers `K` and `KB`, on the relation
`hrel`, and on the layouts `L` and `LP`. None is about a reachable state. -/
theorem Pallas.final_claim_before (hS : p.Shaped) (hpad : padTotal p ≤ A.padWords)
    (K : A.Public) (KB : (A.bridge P).Public) (hrel : A.Relation P Satisfies)
    (L : (A.bridge P).Layout P) (LP : A.Layout P) {r : List Label}
    {qs : Pub (sorts Fp Fq2) (kind p) Stmt Hd Pins} {t : Sec (sorts Fp Fq2) (kind p) Wit}
    (h : Reach (tableModel P ((A.bridge P).rows P).committed Src (((A.bridge P).rows P).model P))
      (replay (Why := Why) P header) ν Satisfies (schedule p) (.pallasQuotient :: r) qs t) :
    ∃ a, (A.state qs.reg qs.events).out = some a ∧
      A.pallasCong qs.reg qs.events =
        A.C.cong (A.bridgeTerms (bfold (A.columnTerms qs.reg) qs.events).masked a)
          (A.bridgeTarget (bfold (A.columnTerms qs.reg) qs.events).masked a) ∧
      (A.C.cong (A.bridgeTerms (bfold (A.columnTerms qs.reg) qs.events).masked a)
        (A.bridgeTarget (bfold (A.columnTerms qs.reg) qs.events).masked a)).Holds
          (((A.bridge P).rows P).bits P qs.reg.stmt t.wit t.pads) ∧
      (∀ x ∈ a.terms, x.1 < A.padWords) ∧
      a.eval (padVec t.pads) = ∑ s ∈ range A.slots,
        A.weights qs.reg qs.events s * A.values P qs.reg t.wit s := by
  obtain ⟨a, ha, hcong⟩ := A.pallasCong_eq hS hpad qs.reg (reach_labels h).1
  obtain ⟨-, I⟩ := A.reach_inv K hrel h
  obtain ⟨hN, -, heval⟩ := I.out a ha
  refine ⟨a, ha, hcong, ?_, hN, heval _ (agree_getD _)⟩
  rw [← hcong]
  exact A.pallas_before K KB hrel L LP h

/-- **`Bridge.Incoming` with the congruence of the final claim, in either branch of the
products.** The statement is that of `Pallas.incoming`. The difference is in what it says of the
model: with `hS : Profile.Shaped` and `hpad`, the congruence that holds before row 15 is the one
of `pallas_bridge` for the final claim of the replay (`Pallas.final_claim_before`), on every
reachable state, and never the empty one. -/
theorem Pallas.incoming_shaped (hS : p.Shaped) (hpad : padTotal p ≤ A.padWords)
    (K : A.Public) (KB : (A.bridge P).Public) (hrel : A.Relation P Satisfies)
    (L : (A.bridge P).Layout P) (LP : A.Layout P) :
    (A.bridge P).Incoming P
      (tableModel P ((A.bridge P).rows P).committed Src (((A.bridge P).rows P).model P))
      (replay (Why := Why) P header) ν Satisfies where
  pallas := fun h => by
    obtain ⟨a, -, hcong, hholds, -⟩ := A.final_claim_before hS hpad K KB hrel L LP h
    change (A.pallasCong _ _).Holds _
    rw [hcong]
    exact hholds
  other := (A.incoming K KB hrel L LP).other

/-- **`Bridge.Incoming` for a batched profile, with the congruence of the final claim.** The
statement is that of `Pallas.incoming`. The difference is in what it says of the model: with
`hB` and `hpad`, the congruence that holds before row 15 is the one of `pallas_bridge` for the
final claim of the replay (`Pallas.final_claim_before`), on every reachable state, and never the
empty one. -/
theorem Pallas.incoming_batched (hB : p.Batched) (hpad : padTotal p ≤ A.padWords)
    (K : A.Public) (KB : (A.bridge P).Public) (hrel : A.Relation P Satisfies)
    (L : (A.bridge P).Layout P) (LP : A.Layout P) :
    (A.bridge P).Incoming P
      (tableModel P ((A.bridge P).rows P).committed Src (((A.bridge P).rows P).model P))
      (replay (Why := Why) P header) ν Satisfies :=
  A.incoming_shaped hB.shaped hpad K KB hrel L LP

end Reachable

end Recovery

end PQZcash.Hinoki.ZK
