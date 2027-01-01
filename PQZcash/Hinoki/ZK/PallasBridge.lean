module

public import PQZcash.Hinoki.ZK.PallasCompute
public import PQZcash.Hinoki.ZK.PallasRows

@[expose] public section

/-!
# `Bridge.Incoming` as a theorem: the Pallas congruence along a run

`Fp64Rows` ends with `Bridge.Incoming`, two assumptions about the reachable states of the prover
of a `Bridge`: the lifted Pallas congruence holds before row 15, and the clear values of rows 2
to 5, 8 and 9 are defined. Here both are proved for the bridge `Pallas.bridge`, whose Pallas
side is the model of `PallasRows`.

## The objects

`Pallas` is the data of such a bridge: the witness words and the addresses that a `Bridge` has,
and for the Pallas side the relation `gate`, the limbs of the witness slots, the canonical
representatives `C`, the addresses `pallasPad` of the pad words, and the pad word `padAt r` at
each place `r` of the congruence. From them:

* `clearOf`, `Pallas.other`: the clear values of rows 2 to 5, 8 and 9, from the committed bits
  before their pads, the pad words drawn so far and the log (`notes/schedule.md`, "Seventh
  pass").
* `Pallas.columnTerms`: each limb against the digits of the final weight of its slot.
* `Pallas.pallasCong`: the congruence of `pallas_bridge` (`pcs/bitz/mod.rs:325-358`, read at
  `8fd5d966`) for the final claim of the replay. When the replay has no final claim it is the
  empty congruence. `PallasRowsMini` has a log on which the replay has one.

## What is proved

`PInv.next`: one record of an honest step keeps the invariant `PInv` of the replay, with no run.
`Pallas.bridge_holds`: the congruence holds on bits that have the pads at their addresses, from
the final claim, with no run. `PallasRowsMini` uses these two on a log that is written out.

`Pallas.reach_inv`: the invariant `PInv` of the replay holds on every reachable state.
`Pallas.pallas_before`: so the congruence holds before row 15. `Pallas.incoming`: so
`Bridge.Incoming` holds. The model is of the designed prover with placement S, not of the Rust
at `aebabca8`.

## What it is conditional on

* `Pallas.Public`: numbers of the key and of the field.
* `Pallas.Relation`: for a satisfying witness the gate sums to minus its constant minus its
  linear part. This is the relation in the form that the sumcheck proves, and says nothing of a
  prover.
* `Bridge.Public` and `Bridge.Layout` of `Fp64Rows`, and `Pallas.Layout`: the bits at
  `pallasPad i` are the canonical representative of pad word `i`.
-/

namespace PQZcash.Hinoki.ZK.Recovery

open PQZcash.Oracle PQZcash.Fields Schedule Checks Finset

/-! ## What the steps keep -/

section Steps

variable {Fp : Type} [Field Fp] {p : Profile}

/-- The first table reads the first pad of each product only. -/
theorem GState.tableA_congr (st : GState p Fp) {π π' : ℕ → Fp}
    (h : ∀ s ∈ st.starts, π s = π' s) : st.tableA π = st.tableA π' := by
  funext k
  by_cases hk : k < st.starts.length
  · simp only [GState.tableA, hk, ↓reduceIte]
    exact h _ (by rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk)
  · simp only [GState.tableA, hk, ↓reduceIte]

/-- The second table reads the second pad of each product only. -/
theorem GState.tableB_congr (st : GState p Fp) {π π' : ℕ → Fp}
    (h : ∀ s ∈ st.starts, π (s + 1) = π' (s + 1)) : st.tableB π = st.tableB π' := by
  funext k
  by_cases hk : k < st.starts.length
  · simp only [GState.tableB, hk, ↓reduceIte]
    rw [h _ (by rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk)]
  · simp only [GState.tableB, hk, ↓reduceIte]

/-- The form of the first table at the point of the product sumcheck reads the first pad of
each product only, as `GState.tableA_congr` does for the table. The bridge uses it to replace
the pads by the log's pad words. -/
theorem GState.eval_leftForm_congr (st : GState p Fp) {π π' : ℕ → Fp}
    (h : ∀ s ∈ st.starts, π s = π' s) : st.leftForm.eval π = st.leftForm.eval π' := by
  rw [GState.leftForm, Affine.eval_sumScaled, Affine.eval_sumScaled, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun k hk => ?_
  have hk' := List.mem_range.1 hk
  simp only [Function.comp_apply, Affine.eval_word]
  rw [h _ (by rw [List.getD_eq_getElem _ _ hk']; exact List.getElem_mem hk')]

/-- The form of the second table reads the second pad of each product only; the companion of
`GState.eval_leftForm_congr`. -/
theorem GState.eval_rightForm_congr (st : GState p Fp) {π π' : ℕ → Fp}
    (h : ∀ s ∈ st.starts, π (s + 1) = π' (s + 1)) :
    st.rightForm.eval π = st.rightForm.eval π' := by
  rw [GState.rightForm, Affine.eval_sumScaled, Affine.eval_sumScaled, List.map_map,
    List.map_map]
  congr 1
  refine List.map_congr_left fun k hk => ?_
  have hk' := List.mem_range.1 hk
  simp only [Function.comp_apply, Affine.eval_word]
  rw [h _ (by rw [List.getD_eq_getElem _ _ hk']; exact List.getElem_mem hk')]

/-- `opStep` leaves the flag `frozen` as it was. With the next three lemmas it gives
`gstep_frozen`: only row 11 sets the flag. -/
theorem opStep_frozen (st : GState p Fp) (g j : ℕ) (o : Option (Fp × Fp)) :
    (opStep st g j o).frozen = st.frozen := by
  cases o with
  | none => rfl
  | some xy =>
    obtain ⟨x, y⟩ := xy
    unfold opStep
    dsimp only
    split <;> rfl

/-- `sacStep` leaves the flag `frozen` as it was; a case of `gstep_frozen`. -/
theorem sacStep_frozen (st : GState p Fp) (n : ℕ) (s : Option (Fp × Fp × Fp)) :
    (sacStep st n s).frozen = st.frozen := by
  match s with
  | none => rfl
  | some (τ, d, e) => rfl

/-- `projStep` leaves the flag `frozen` as it was; a case of `gstep_frozen`. -/
theorem projStep_frozen (st : GState p Fp) (η : Fp) : (projStep st η).frozen = st.frozen := by
  unfold projStep
  split <;> rfl

/-- `termStep` leaves the flag `frozen` as it was; a case of `gstep_frozen`. -/
theorem termStep_frozen (st : GState p Fp) (x y τ d e : Fp) :
    (termStep st x y τ d e).frozen = st.frozen := by
  unfold termStep
  split <;> rfl

end Steps

section Fold

variable {Fp Fq2 : Type} [Field Fp] [DecidableEq Fp] [Field Fq2] [DecidableEq Fq2] {p : Profile}

/-- Only row 11 stops the state. -/
theorem gstep_frozen (N : ℕ) (gate : (Fin p.eqLog → Fp) → Gate Fp) (st : GState p Fp)
    (l : Label) (rec : (kind p l).Record (sorts Fp Fq2))
    (h : (gstep N gate st (⟨l, rec⟩ : Event p Fp Fq2)).frozen = true)
    (hf : st.frozen = false) : l = .columns := by
  cases l <;> first
    | rfl
    | (exfalso
       simp [gstep, linStep, gateStep, facStep, mixStep, broundStep, finalStep,
         GState.toRounds, GState.toFactors, GState.init, opStep_frozen, sacStep_frozen,
         projStep_frozen, termStep_frozen, hf] at h)

/-- Once the state is frozen, a record only advances the count `n` of pad words. -/
theorem gnext_of_frozen {N : ℕ} {gate : (Fin p.eqLog → Fp) → Gate Fp} {st : GState p Fp}
    (ev : Event p Fp Fq2) (h : st.frozen = true) :
    gnext N gate st ev = { st with n := st.n + padCount p ev.1 } := by
  unfold gnext
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]

/-- Before the state is frozen, a record takes the step `gstep` of its row, and the count `n`
of pad words advances by the pad words of the record. -/
theorem gnext_of_live {N : ℕ} {gate : (Fin p.eqLog → Fp) → Gate Fp} {st : GState p Fp}
    (ev : Event p Fp Fq2) (h : st.frozen = false) :
    gnext N gate st ev = { gstep N gate st ev with n := st.n + padCount p ev.1 } := by
  unfold gnext
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [h]; exact Bool.false_ne_true))]

/-- The masked operands are the clear operands under the two pads, in either branch, and the
pad words begin with the two pads and their product. -/
theorem op_sent {Why Q : Type} (b : Bool) (rule : (opKind b).Rule (sorts Fp Fq2) Q Why) (q : Q)
    (x y : Fp) (c : (opKind b).Pad (sorts Fp Fq2) × (opKind b).VCoin (sorts Fp Fq2))
    (e : (opKind b).Record (sorts Fp Fq2))
    (hsent : (opKind b).Sent rule q (opClear b x y) c e) (X Y : Fp)
    (ho : opMsg b e = some (X, Y)) :
    ∃ u₀ u₁ rest, opPads b c.1 = u₀ :: u₁ :: (u₀ * u₁) :: rest ∧ X = x + u₀ ∧ Y = y + u₁ := by
  cases b with
  | false =>
    obtain ⟨-, rfl⟩ := hsent
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ho)
    exact ⟨c.1.1.1, c.1.1.2, _, rfl, rfl, rfl⟩
  | true =>
    obtain ⟨-, rfl⟩ := hsent
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ho)
    exact ⟨c.1 0, c.1 1, [], rfl, rfl, rfl⟩

/-- The sacrifice of a record below four products: the six pad words are the two triples, and
the differences are `a - τ * a'` and `b - b'` for the challenge `τ` of the record
(`Triple.respond`). -/
theorem sac_sent {Why Q : Type} (b : Bool) (rule : (opKind b).Rule (sorts Fp Fq2) Q Why) (q : Q)
    (x y : Fp) (c : (opKind b).Pad (sorts Fp Fq2) × (opKind b).VCoin (sorts Fp Fq2))
    (e : (opKind b).Record (sorts Fp Fq2))
    (hsent : (opKind b).Sent rule q (opClear b x y) c e) (τ d e' : Fp)
    (hs : opSac b e = some (τ, d, e')) :
    ∃ u₀ u₁ w₀ w₁, opPads b c.1 = [u₀, u₁, u₀ * u₁, w₀, w₁, w₀ * w₁] ∧ d = u₀ - τ * w₀ ∧
      e' = u₁ - w₁ := by
  cases b with
  | true => cases hs
  | false =>
    obtain ⟨-, rfl⟩ := hsent
    obtain ⟨rfl, hde⟩ := Prod.mk.inj (Option.some.inj hs)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hde
    exact ⟨c.1.1.1, c.1.1.2, c.1.2.1, c.1.2.2, rfl, rfl, rfl⟩

/-- Row 11 is in the log before row 15. -/
theorem columns_before_quotient {X r : List Label}
    (h : X ++ Label.pallasQuotient :: r = schedule p) : Label.columns ∈ X := by
  have hs : schedule p = (Label.slack :: (pallasSteps p ++ [Label.columns])) ++
      ((List.range p.logBits).map Label.fp64Round ++ [Label.context] ++ reductionSteps p ++
        ringSwitchSteps p) := by
    simp [schedule, bridgeSteps]
  have h1 : X <+: schedule p := ⟨_, h⟩
  have h2 : (Label.slack :: (pallasSteps p ++ [Label.columns])) <+: schedule p := ⟨_, hs.symm⟩
  rcases List.prefix_or_prefix_of_prefix h1 h2 with ⟨s, hXs⟩ | hP
  · cases s with
    | nil =>
      rw [List.append_nil] at hXs
      rw [hXs]
      simp
    | cons a s =>
      have h3 : X ++ (a :: (s ++ ((List.range p.logBits).map Label.fp64Round ++ [Label.context] ++
          reductionSteps p ++ ringSwitchSteps p))) = X ++ Label.pallasQuotient :: r := by
        rw [h, hs, ← hXs]
        simp
      obtain rfl := (List.cons.inj (List.append_cancel_left h3)).1
      have hmem : Label.pallasQuotient ∈ Label.slack :: (pallasSteps p ++ [Label.columns]) := by
        rw [← hXs]
        simp
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, reduceCtorEq,
        false_or] at hmem
      exact (pallasRow_pallasSteps p _ hmem).elim
  · exact hP.subset (by simp)

end Fold

/-! ## One step of an honest prover, without a run -/

section Next

variable {Fp Fq2 : Type} [Field Fp] [DecidableEq Fp] [Field Fq2] [DecidableEq Fq2] {p : Profile}

/-- The clear values of rows 2 to 5, 8 and 9 from the state `st` of the replay, the slot values
`v` and the pad words `π` drawn so far: a model by reading of `masked_pallas.rs` and
`pallas_gate_sumcheck/mod.rs` (`notes/schedule.md`, "Seventh pass"). Row 2 is the linear part,
a round of row 3 the sent coefficients of the round polynomial of the bound tables, row 4 a
table at the point. Rows 5 and 9 are the values of the public forms on the pad words drawn, as
the Rust computes them, and a round of row 8 is `dotRound` of the tables of pad words. The
clear values of row 5 are the same two operands in both branches of the products. -/
def clearOf (gate : (Fin p.eqLog → Fp) → Gate Fp) (slots : ℕ) (v : ℕ → Fp)
    (st : GState p Fp) (π : ℕ → Fp) : (l : Label) → Option ((kind p l).Clear (sorts Fp Fq2))
  | .pallasLinear => some fun _ => (gate st.eq).linear slots v
  | .pallasRound _ => some (sentRound p.degree p.groups
      (p.gateRounds - st.point.length - 1) fun g j =>
        bindAll st.point ((gate st.eq).table slots v g j))
  | .terminalFactor g j => some fun _ => tableAt st.point ((gate st.eq).table slots v g j)
  | .productOperands g j => some (opClear p.batched ((st.prod g).eval π) ((st.fac g j).eval π))
  | .batchRound _ => some (dotRound (p.batchRounds - st.bpoint.length - 1)
      (bindAll st.bpoint (st.tableA π)) (bindAll st.bpoint (st.tableB π)))
  | .batchTerminal => some (st.leftForm.eval π, st.rightForm.eval π)
  | .productPair _ _ => some fun _ => 0
  | .pallasPoint => some ()
  | .pallasEvals => some fun _ => 0
  | .gkrKids _ => some fun _ => 0
  | .gkrPoint => some ()
  | .gkrEvals => some fun _ => 0
  | .gkrFinishPoint => some ()
  | _ => none

/-- **One step keeps the invariant of the replay.** For a state whose count is the number of
pad words `l` drawn: after a record `e` of the row `lab` with the draws `c.1`, the count is the
number of words drawn and `PInv` holds. It is a statement about one step, with no run.

Conditional on `hd`, `hdeg`: numbers of the profile. On `hrel`: the relation, as the gate
sumcheck proves it. On `hs`: on rows 2 to 5, 8 and 9 the record is that of the clear values
`clearOf` under the draws (`Kind.Sent`). -/
theorem PInv.next {gate : (Fin p.eqLog → Fp) → Gate Fp} {slots N : ℕ} {v : ℕ → Fp}
    (hd : 0 < p.degree) (hdeg : ∀ k ∈ p.groups, k ≤ p.degree)
    (hrel : ∀ e : Fin p.eqLog → Fp, gateSum p.groups p.gateRounds ((gate e).table slots v) =
      -(gate e).constant - (gate e).linear slots v)
    {st : GState p Fp} {l : List Fp} (hn : st.n = l.length) (I : PInv gate slots N v st l)
    {Q Why : Type} (lab : Label) (rule : (kind p lab).Rule (sorts Fp Fq2) Q Why) (q : Q)
    (c : (kind p lab).Pad (sorts Fp Fq2) × (kind p lab).VCoin (sorts Fp Fq2))
    (e : (kind p lab).Record (sorts Fp Fq2))
    (hs : PallasMessage lab → ∃ v', clearOf gate slots v st (fun i => l.getD i 0) lab = some v' ∧
      (kind p lab).Sent rule q v' c e) :
    (gnext N gate st (⟨lab, e⟩ : Event p Fp Fq2)).n =
        (l ++ padWordsOf (⟨lab, c.1⟩ : PadEv (sorts Fp Fq2) (kind p))).length ∧
      PInv gate slots N v (gnext N gate st (⟨lab, e⟩ : Event p Fp Fq2))
        (l ++ padWordsOf (⟨lab, c.1⟩ : PadEv (sorts Fp Fq2) (kind p))) := by
  refine ⟨by rw [List.length_append, length_padWordsOf, ← hn]; rfl, ?_⟩
  have I' := I.mono (padWordsOf (⟨lab, c.1⟩ : PadEv (sorts Fp Fq2) (kind p)))
  have key : PInv gate slots N v
      (if st.frozen = true then st else gstep N gate st (⟨lab, e⟩ : Event p Fp Fq2))
      (l ++ padWordsOf (⟨lab, c.1⟩ : PadEv (sorts Fp Fq2) (kind p))) := by
    by_cases hf : st.frozen = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hf)]
      exact I'
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hf)]
      cases lab with
      | headerWork => exact PInv.header _
      | pallasLinear =>
        obtain ⟨v', hv, hsent⟩ := hs trivial
        have hv' : some (fun _ : Fin 1 =>
            (gate st.eq).linear slots
              v) = some v' := hv
        obtain rfl := Option.some.inj hv'
        obtain ⟨-, rfl⟩ := hsent
        refine PInv.linear (hrel _) fun π hπ => ?_
        have h0 : π st.n = c.1 0 := by
          rw [hn]
          exact hπ.right 0 Nat.zero_lt_one
        rw [h0]
        exact add_sub_cancel_right _ _
      | pallasRound i =>
        obtain ⟨v', hv, hsent⟩ := hs trivial
        have hv' : some (sentRound p.degree p.groups
            (p.gateRounds - st.point.length - 1) fun g j =>
              bindAll st.point
                ((gate st.eq).table slots
                  v g j)) = some v' := hv
        rw [sentRound_eq] at hv'
        obtain rfl := Option.some.inj hv'
        obtain ⟨-, rfl⟩ := hsent
        refine PInv.round hd hdeg I' _ fun π hπ => funext fun k => ?_
        have hk : π (st.n + k) = c.1 k := by
          rw [hn]
          exact (hπ.right k (by rw [length_padWordsOf]; exact k.isLt)).trans
            (List.getElem_ofFn ..)
        change _ - π (st.n + k) = _
        rw [hk]
        exact add_sub_cancel_right _ _
      | terminalFactor g j =>
        obtain ⟨v', hv, hsent⟩ := hs trivial
        have hv' : some (fun _ : Fin 1 => tableAt st.point
            ((gate st.eq).table slots
              v g j)) = some v' := hv
        obtain rfl := Option.some.inj hv'
        obtain ⟨-, rfl⟩ := hsent
        refine PInv.factor I' fun π hπ => ?_
        have h0 : π st.n = c.1 0 := by
          rw [hn]
          exact hπ.right 0 Nat.zero_lt_one
        rw [h0]
        exact add_sub_cancel_right _ _
      | productOperands g j =>
        obtain ⟨v', hv, hsent⟩ := hs trivial
        have hv' : some (opClear p.batched
            ((st.prod g).eval (fun i => l.getD i 0))
            ((st.fac g j).eval (fun i => l.getD i 0))) = some v' := hv
        obtain rfl := Option.some.inj hv'
        refine PInv.sacrifice (PInv.operands I' _ fun x y ho hc0 hj hf' => ?_) _ _
          fun τ d e' hsac π hπ => ?_
        · obtain ⟨u₀, u₁, rest, hpads, rfl, rfl⟩ := op_sent p.batched _ q _ _ c e hsent x y ho
          have hl : padWordsOf (⟨.productOperands g j, c.1⟩ : PadEv (sorts Fp Fq2) (kind p)) =
              u₀ :: u₁ :: (u₀ * u₁) :: rest := hpads
          rw [hl]
          refine ⟨by rw [List.length_append, hn]; simp only [List.length_cons]; omega,
            fun π hπ => ?_⟩
          have h0 : π st.n = u₀ := by
            rw [hn]
            exact hπ.right 0 (by simp)
          have h1 : π (st.n + 1) = u₁ := by
            rw [hn]
            exact hπ.right 1 (by simp)
          have h2 : π (st.n + 2) = u₀ * u₁ := by
            rw [hn]
            exact hπ.right 2 (by simp)
          have hp : (st.prod g).eval π =
              (st.prod g).eval (fun i => l.getD i 0) :=
            (I.prod g (by rw [hc0]; exact hj) π hπ.left).trans
              (I.prod g (by rw [hc0]; exact hj) _ (agree_getD _)).symm
          have hq : (st.fac g j).eval π =
              (st.fac g j).eval (fun i => l.getD i 0) :=
            (I.fac g j hf' π hπ.left).trans (I.fac g j hf' _ (agree_getD _)).symm
          rw [h0, h1, h2, hp, hq]
          exact ⟨rfl, rfl, rfl⟩
        · obtain ⟨u₀, u₁, w₀, w₁, hpads, rfl, rfl⟩ :=
            sac_sent p.batched _ q _ _ c e hsent τ d e' hsac
          have hl : padWordsOf (⟨.productOperands g j, c.1⟩ : PadEv (sorts Fp Fq2) (kind p)) =
              [u₀, u₁, u₀ * u₁, w₀, w₁, w₀ * w₁] := hpads
          rw [hl] at hπ
          have h0 : π st.n = u₀ := by
            rw [hn]
            exact hπ.right 0 (by simp)
          have h1 : π (st.n + 1) = u₁ := by
            rw [hn]
            exact hπ.right 1 (by simp)
          have h2 : π (st.n + 2) = u₀ * u₁ := by
            rw [hn]
            exact hπ.right 2 (by simp)
          have h3 : π (st.n + 3) = w₀ := by
            rw [hn]
            exact hπ.right 3 (by simp)
          have h4 : π (st.n + 4) = w₁ := by
            rw [hn]
            exact hπ.right 4 (by simp)
          have h5 : π (st.n + 5) = w₀ * w₁ := by
            rw [hn]
            exact hπ.right 5 (by simp)
          rw [h0, h1, h2, h3, h4, h5]
          exact ⟨rfl, rfl, rfl, rfl⟩
      | projection => exact PInv.projection I' _
      | batchMix => exact PInv.mixing I' _
      | batchRound i =>
        obtain ⟨v', hv, hsent⟩ := hs trivial
        have hv' : some (dotRound
            (p.batchRounds - st.bpoint.length - 1)
            (bindAll st.bpoint
              (st.tableA (fun i => l.getD i 0)))
            (bindAll st.bpoint
              (st.tableB (fun i => l.getD i 0)))) = some v' := hv
        obtain rfl := Option.some.inj hv'
        obtain ⟨-, rfl⟩ := hsent
        refine PInv.bround I' _ fun π hπ => ?_
        have h0 : π st.n = c.1 0 := by
          rw [hn]
          exact hπ.right 0 Nat.zero_lt_two
        have h1 : π (st.n + 1) = c.1 1 := by
          rw [hn]
          exact hπ.right 1 Nat.one_lt_two
        have hA : st.tableA π =
            st.tableA (fun i => l.getD i 0) :=
          GState.tableA_congr _ fun s hs => hπ.left.eq (agree_getD _)
            (by have := (I.starts s hs).1; omega)
        have hB : st.tableB π =
            st.tableB (fun i => l.getD i 0) :=
          GState.tableB_congr _ fun s hs => hπ.left.eq (agree_getD _)
            (by have := (I.starts s hs).1; omega)
        rw [h0, h1, hA, hB]
        funext k
        match k with
        | 0 => exact add_sub_cancel_right _ _
        | 1 => exact add_sub_cancel_right _ _
      | batchTerminal =>
        obtain ⟨v', hv, hsent⟩ := hs trivial
        have hv' : some (st.leftForm.eval (fun i => l.getD i 0),
            st.rightForm.eval (fun i => l.getD i 0)) = some v' := hv
        obtain rfl := Option.some.inj hv'
        obtain ⟨-, rfl⟩ := hsent
        refine PInv.terminal I' fun π hπ => ?_
        have h0 : π st.n = c.1.1.1 := by
          rw [hn]
          exact hπ.right 0 (by simp [padWordsOf])
        have h1 : π (st.n + 1) = c.1.1.2 := by
          rw [hn]
          exact hπ.right 1 (by simp [padWordsOf])
        have h2 : π (st.n + 2) = c.1.1.1 * c.1.1.2 := by
          rw [hn]
          exact hπ.right 2 (by simp [padWordsOf])
        have h3 : π (st.n + 3) = c.1.2.1 := by
          rw [hn]
          exact hπ.right 3 (by simp [padWordsOf])
        have h4 : π (st.n + 4) = c.1.2.2 := by
          rw [hn]
          exact hπ.right 4 (by simp [padWordsOf])
        have h5 : π (st.n + 5) = c.1.2.1 * c.1.2.2 := by
          rw [hn]
          exact hπ.right 5 (by simp [padWordsOf])
        have hL : st.leftForm.eval π =
            st.leftForm.eval (fun i => l.getD i 0) :=
          GState.eval_leftForm_congr _ fun s hs => hπ.left.eq (agree_getD _)
            (by have := (I.starts s hs).1; omega)
        have hR : st.rightForm.eval π =
            st.rightForm.eval (fun i => l.getD i 0) :=
          GState.eval_rightForm_congr _ fun s hs => hπ.left.eq (agree_getD _)
            (by have := (I.starts s hs).1; omega)
        rw [h0, h1, h2, h3, h4, h5, hL, hR]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      | pallasFinal => exact PInv.final I' (by rw [List.length_append, hn]; rfl) _
      | columns => exact I'.setFrozen true
      | _ => exact I'
  exact key.setN _

end Next

/-! ## The data of a bridge with a modelled Pallas side -/

section Data

variable {Fp Fq2 : Type} [Field Fp] [DecidableEq Fp] [Field Fq2] [DecidableEq Fq2]
  {Stmt Wit Hd Pins : Type} {p : Profile} {q m : ℕ}

/-- The data of a bridge whose rows 2 to 5, 8, 9, 11 and 15 are computed: what a `Bridge` has
for the fp64 side, and the public data of the Pallas side. -/
structure Pallas (p : Profile) (words q m : ℕ) (Fp Fq2 Stmt Wit Hd Pins : Type) [Field Fp]
    [DecidableEq Fp] [Field Fq2] [DecidableEq Fq2] where
  /-- The packed witness words, from the statement, the witness and the draws so far. -/
  words : Stmt → Wit → List (PadEv (sorts Fp Fq2) (kind p)) → Fin words → F128
  /-- The two coordinates of the field of the fp64 sumcheck. -/
  X : Quadratic Fq2 q
  /-- The number of data columns. -/
  active : ℕ
  /-- The address of the first pad bit of a fold. -/
  foldPad : Fin p.folds → ℕ
  /-- The address of the first pad bit of a column sum. -/
  columnPad : Fin p.columns → ℕ
  /-- The address of the first bit of pad `k` of round `t`, at `2 * t + k`. -/
  roundPad : ℕ → ℕ
  /-- The address of the first pad bit of the Pallas quotient. -/
  quotientPad : ℕ
  /-- The canonical representatives of the Pallas field, below `m`. -/
  C : Canon Fp m
  /-- The number of bits of a limb and of a digit (`LIMB_BITS`, `pcs/bitz/mod.rs:29`). -/
  limbBits : ℕ
  /-- The number of digits of a weight (`LIMBS`, `pcs/bitz/mod.rs:30`). -/
  digits : ℕ
  /-- The number of witness slots. -/
  slots : ℕ
  /-- The limbs of the witness slots in the committed bits. -/
  limbs : Ctx Stmt Hd Pins → List Limb
  /-- The batched relation at an equation point. -/
  gate : Ctx Stmt Hd Pins → (Fin p.eqLog → Fp) → Gate Fp
  /-- The number of pad words of the Pallas reduction (`Layout::words`,
  `masked_pallas.rs:72-79`). -/
  padWords : ℕ
  /-- The address of the first bit of pad word `i`, in the order of the draws. -/
  pallasPad : ℕ → ℕ
  /-- The pad word whose terms are at place `r` of the Pallas congruence. The Rust lists the
  terms of the pad words by word index, so by address (`pallas_bridge`,
  `pcs/bitz/mod.rs:346-356`, read at `8fd5d966`). It is `id` when pad word `i` of the draws is
  word `i` of the layout. -/
  padAt : ℕ → ℕ
  /-- A place below `padWords` holds a pad word below `padWords`. -/
  padAt_lt : ∀ r, r < padWords → padAt r < padWords
  /-- Two places below `padWords` hold different pad words. -/
  padAt_inj : ∀ r, r < padWords → ∀ r', r' < padWords → padAt r = padAt r' → r = r'

namespace Pallas

variable {words : ℕ} (A : Pallas p words q m Fp Fq2 Stmt Wit Hd Pins)

/-- The state of the public replay after a log. -/
def state (ctx : Ctx Stmt Hd Pins) (evs : List (Event p Fp Fq2)) : GState p Fp :=
  gfold A.padWords (A.gate ctx) evs

/-- The final weights of the witness slots after a log. -/
def weights (ctx : Ctx Stmt Hd Pins) (evs : List (Event p Fp Fq2)) (s : ℕ) : Fp :=
  (A.state ctx evs).words (A.gate ctx (A.state ctx evs).eq) s

/-- The terms of each column sum of row 11: the limbs against the digits of the final weights
(`proof/prover.rs:86-95`, `fp64_bit_sumcheck.rs:138-148`). -/
def columnTerms (ctx : Ctx Stmt Hd Pins) (evs : List (Event p Fp Fq2)) (k : Fin p.columns) :
    List (ℕ × ℕ) :=
  colTerms A.limbBits A.digits (A.limbs ctx) (fun s => A.C.val (A.weights ctx evs s)) k

/-- The terms of the bridge in the field: the pad bits of each masked column sum with the power
of the radix, and the bits of each pad word with minus its weight in the final claim `a`
(`pallas_bridge`, `pcs/bitz/mod.rs:325-358`, read at `8fd5d966`). The pad words come in the
order of the places: place `r` has the terms of pad word `padAt r`. The congruence has no tree of
its own: its terms are leaves of the trees of its three fingerprints, in the order of this list
(`Cong.fingerprint`, `Cong.leaves`). -/
def bridgeTerms (masked : Xor.Words fun _ : Fin p.columns => p.columnBits) (a : Affine Fp) :
    List (ℕ × Fp) :=
  (List.finRange p.columns).flatMap (fun k =>
      signedBits (A.columnPad k) (((2 : Fp) ^ A.limbBits) ^ (k : ℕ)) (masked k)) ++
    (List.range A.padWords).flatMap fun r =>
      signedBits (A.pallasPad (A.padAt r)) (-(a.weight (A.padAt r))) (0 : BitVec 256)

/-- A sum over the places of the Pallas congruence is the sum over the pad words: the places
below `padWords` hold each pad word below `padWords` once. -/
theorem sum_padAt {M : Type} [AddCommMonoid M] (g : ℕ → M) :
    ∑ r ∈ range A.padWords, g (A.padAt r) = ∑ i ∈ range A.padWords, g i := by
  have hinj : Set.InjOn A.padAt (range A.padWords : Finset ℕ) := fun r hr r' hr' h =>
    A.padAt_inj r (mem_range.mp (mem_coe.mp hr)) r' (mem_range.mp (mem_coe.mp hr')) h
  have himg : (range A.padWords).image A.padAt = range A.padWords :=
    eq_of_subset_of_card_le
      (fun i hi => by
        obtain ⟨r, hr, rfl⟩ := mem_image.mp hi
        exact mem_range.mpr (A.padAt_lt r (mem_range.mp hr)))
      (le_of_eq (card_image_of_injOn hinj).symm)
  calc ∑ r ∈ range A.padWords, g (A.padAt r)
      = ∑ i ∈ (range A.padWords).image A.padAt, g i := (sum_image hinj).symm
    _ = ∑ i ∈ range A.padWords, g i := by rw [himg]

/-- The target of the bridge: the announced part of the final claim, minus the masked column
sums with the powers of the radix. -/
def bridgeTarget (masked : Xor.Words fun _ : Fin p.columns => p.columnBits) (a : Affine Fp) :
    Fp :=
  a.announced - ∑ k : Fin p.columns, ((2 : Fp) ^ A.limbBits) ^ (k : ℕ) * ((masked k).toNat : Fp)

/-- The lifted Pallas congruence of row 15, from the log: the bridge for the final claim of the
replay and the masked column sums of row 11. It is the empty congruence when the replay has no
final claim. -/
def pallasCong (ctx : Ctx Stmt Hd Pins) (evs : List (Event p Fp Fq2)) : Cong :=
  match (A.state ctx evs).out with
  | some a =>
    A.C.cong (A.bridgeTerms (bfold (A.columnTerms ctx) evs).masked a)
      (A.bridgeTarget (bfold (A.columnTerms ctx) evs).masked a)
  | none => ⟨[], m, 0⟩

/-- **The bridge in the field.** The terms of the bridge sum to its target on bits `b` when the
masked column sums are the integers `S` under their pads, the pad bits are at their addresses,
and the integers `S` with the powers of the radix are the value of the final claim on the pad
words `π`. Conditional on `hm`: a representative fits 256 bits. On `hN`, `hlen`: the claim names
pad words below `padWords` that are among the `len` words whose bits are known. -/
theorem fieldSum_bridgeTerms (hm : m ≤ 2 ^ 256) {b : ℕ → Bool}
    {masked colPad : Xor.Words fun _ : Fin p.columns => p.columnBits} {S : Fin p.columns → ℕ}
    {a : Affine Fp} {π : ℕ → Fp} {len : ℕ} (hS : ∀ k, S k < 2 ^ p.columnBits)
    (hmask : ∀ k, masked k = BitVec.ofNat p.columnBits (S k) ^^^ colPad k)
    (hcol : ∀ (k : Fin p.columns) (j : Fin p.columnBits),
      b (A.columnPad k + j) = (colPad k).getLsbD j)
    (hpad : ∀ i, i < len → ∀ j : Fin 256,
      b (A.pallasPad i + j) = (BitVec.ofNat 256 (A.C.val (π i))).getLsbD j)
    (hN : ∀ x ∈ a.terms, x.1 < A.padWords) (hlen : ∀ x ∈ a.terms, x.1 < len)
    (hval : ∑ k : Fin p.columns, ((2 : Fp) ^ A.limbBits) ^ (k : ℕ) * (S k : Fp) = a.eval π) :
    fieldSum b (A.bridgeTerms masked a) = A.bridgeTarget masked a := by
  have h1 : ∑ k : Fin p.columns, fieldSum b (signedBits (A.columnPad k)
      (((2 : Fp) ^ A.limbBits) ^ (k : ℕ)) (masked k)) =
      ∑ k : Fin p.columns, ((2 : Fp) ^ A.limbBits) ^ (k : ℕ) * (S k : Fp) -
        ∑ k : Fin p.columns, ((2 : Fp) ^ A.limbBits) ^ (k : ℕ) * ((masked k).toNat : Fp) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [hmask k, fieldSum_signedBits_masked b _ _ (hS k) _ (hcol k), mul_sub]
  have h2 : ∀ i,
      fieldSum b (signedBits (A.pallasPad i) (-(a.weight i)) (0 : BitVec 256)) =
        -(a.weight i * π i) := by
    intro i
    by_cases hi : i < len
    · rw [fieldSum_signedBits_zero b _ _ _ (hpad i hi), BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt ((A.C.val_lt _).trans_le hm), A.C.cast_val, neg_mul]
    · rw [Affine.weight_eq_zero a i fun x hx => by have := hlen x hx; omega, neg_zero,
        fieldSum_signedBits_weight_zero, zero_mul, neg_zero]
  rw [bridgeTerms, fieldSum_append, fieldSum_finRange, h1, fieldSum_flatMap, sum_map_range',
    sum_congr rfl fun r _ => h2 (A.padAt r), A.sum_padAt fun i => -(a.weight i * π i),
    sum_neg_distrib, bridgeTarget, hval, Affine.eval_eq_dense π a A.padWords hN,
    Finset.sum_range]
  ring

/-- Each weight of the Pallas congruence is at most its modulus: the bound `hpw` of
`Bridge.shape`. -/
theorem pallas_weight (ctx : Ctx Stmt Hd Pins) (evs : List (Event p Fp Fq2)) :
    ∀ t ∈ (A.pallasCong ctx evs).terms, t.2 ≤ (A.pallasCong ctx evs).modulus := by
  intro t ht
  cases hout : (A.state ctx evs).out with
  | none =>
    rw [pallasCong, hout] at ht
    exact absurd ht List.not_mem_nil
  | some a =>
    rw [pallasCong, hout] at ht ⊢
    exact (A.C.cong_weight _ _ t ht).le

/-- The Pallas congruence has at most the pad bits of the columns and of `padWords` pad words
as terms, on every log. With `quotientBits` this gives the bound `hpc` of `Bridge.shape`. -/
theorem pallas_length (ctx : Ctx Stmt Hd Pins) (evs : List (Event p Fp Fq2)) :
    (A.pallasCong ctx evs).terms.length ≤ p.columns * p.columnBits + A.padWords * 256 := by
  cases hout : (A.state ctx evs).out with
  | none =>
    rw [pallasCong, hout]
    exact Nat.zero_le _
  | some a =>
    rw [pallasCong, hout]
    refine (A.C.cong_length _ _).trans (le_of_eq ?_)
    rw [bridgeTerms, List.length_append,
      length_flatMap_finRange _ p.columnBits (fun k => length_signedBits _ _ _)]
    simp [List.length_flatMap, length_signedBits]

/-- The terms of a column sum read bits of the limbs only. With the limbs in the data columns
this is `column_address` of `Bridge.Public`. -/
theorem columnTerms_address {N : ℕ} (h : ∀ ctx, ∀ l ∈ A.limbs ctx, l.address + l.width ≤ N)
    (ctx : Ctx Stmt Hd Pins) (evs : List (Event p Fp Fq2)) (k : Fin p.columns) :
    ∀ t ∈ A.columnTerms ctx evs k, t.1 < N :=
  colTerms_address (h ctx)

/-- The numbers of the key and of the field that the Pallas side needs. No field mentions a
witness or a prover.

* `degree_pos`, `group_le`: a round of row 3 has a message, and no group has more factors than
  a round has messages (`Layout::new`, `pallas_gate_sumcheck/mod.rs:92-144`).
* `modulus_le`, `digits_le`: a representative fits 256 bits and `digits` digits.
* `slot_lt`, `limb_pos`: the limbs name the first `slots` slots, and a limb with the digits of
  a weight stays in the columns. -/
structure Public : Prop where
  /-- A round of row 3 has a message. -/
  degree_pos : 0 < p.degree
  /-- No group has more factors than a round has messages. -/
  group_le : ∀ k ∈ p.groups, k ≤ p.degree
  /-- A representative fits 256 bits. -/
  modulus_le : m ≤ 2 ^ 256
  /-- A representative has `digits` digits. -/
  digits_le : m ≤ 2 ^ (A.limbBits * A.digits)
  /-- The limbs name the first `slots` slots. -/
  slot_lt : ∀ ctx, ∀ l ∈ A.limbs ctx, l.slot < A.slots
  /-- A limb with the digits of a weight stays in the columns. -/
  limb_pos : ∀ ctx, ∀ l ∈ A.limbs ctx, l.pos + A.digits ≤ p.columns

/-- **The congruence of the bridge from the final claim**, with no run. On bits `b` whose
data bits are `b₀`: when the final claim `a` is the slot values of `b₀` under the weights `W` on
the pad words `π`, the masked column sums are the limbs against the digits of `W` under their
pads, and the pad bits of the columns and of the pad words are at their addresses, the
congruence of `pallas_bridge` holds.

Conditional on the numbers `K`. The column sums with the powers of the radix are the slot
values under the weights (`sum_colTerms`, `sum_slotVal`), and that is the value of the claim. -/
theorem bridge_holds (K : A.Public) (ctx : Ctx Stmt Hd Pins) {b b₀ : ℕ → Bool} {W : ℕ → Fp}
    {masked colPad : Xor.Words fun _ : Fin p.columns => p.columnBits} {a : Affine Fp}
    {π : ℕ → Fp} {len : ℕ}
    (hS : ∀ k : Fin p.columns, termSum b₀ (colTerms A.limbBits A.digits (A.limbs ctx)
      (fun s => A.C.val (W s)) k) < 2 ^ p.columnBits)
    (hmask : ∀ k : Fin p.columns, masked k = BitVec.ofNat p.columnBits (termSum b₀
      (colTerms A.limbBits A.digits (A.limbs ctx) (fun s => A.C.val (W s)) k)) ^^^ colPad k)
    (hcol : ∀ (k : Fin p.columns) (j : Fin p.columnBits),
      b (A.columnPad k + j) = (colPad k).getLsbD j)
    (hpad : ∀ i, i < len → ∀ j : Fin 256,
      b (A.pallasPad i + j) = (BitVec.ofNat 256 (A.C.val (π i))).getLsbD j)
    (hN : ∀ x ∈ a.terms, x.1 < A.padWords) (hlen : ∀ x ∈ a.terms, x.1 < len)
    (heval : a.eval π =
      ∑ s ∈ range A.slots, W s * (slotVal A.limbBits b₀ (A.limbs ctx) s : Fp)) :
    (A.C.cong (A.bridgeTerms masked a) (A.bridgeTarget masked a)).Holds b := by
  have hW : ∀ l ∈ A.limbs ctx,
      A.C.val (W l.slot) < 2 ^ (A.limbBits * A.digits) :=
    fun l _ => (A.C.val_lt _).trans_le K.digits_le
  have hdig := sum_colTerms b₀ A.limbBits A.digits
    p.columns (fun s => A.C.val (W s)) (A.limbs ctx)
    (K.limb_pos ctx) hW
  have e3 := sum_slotVal (K := Fp) A.limbBits b₀
    A.slots W (A.limbs ctx) (K.slot_lt ctx)
  have e6 : ∑ k ∈ range p.columns, ((2 : Fp) ^ A.limbBits) ^ k *
      ((termSum b₀
        (colTerms A.limbBits A.digits (A.limbs ctx)
          (fun s => A.C.val (W s)) k) : ℕ) : Fp) =
      (((A.limbs ctx).map fun l => 2 ^ (A.limbBits * l.pos) *
        limbVal b₀ l *
          A.C.val (W l.slot)).sum : ℕ) := by
    rw [← hdig, Nat.cast_sum]
    exact sum_congr rfl fun k _ => by
      push_cast
      rw [pow_mul]
  have hval : ∑ k : Fin p.columns, ((2 : Fp) ^ A.limbBits) ^ (k : ℕ) *
      ((termSum b₀ (colTerms A.limbBits A.digits (A.limbs ctx)
        (fun s => A.C.val (W s)) k) : ℕ) : Fp) = a.eval π := by
    rw [heval]
    refine Eq.trans ?_ e3.symm
    refine (Fin.sum_univ_eq_sum_range (fun k : ℕ => ((2 : Fp) ^ A.limbBits) ^ k *
      ((termSum b₀ (colTerms A.limbBits A.digits (A.limbs ctx)
        (fun s => A.C.val (W s)) k) : ℕ) : Fp)) p.columns).trans (e6.trans ?_)
    rw [Nat.cast_list_sum, List.map_map]
    congr 1
    refine List.map_congr_left fun l _ => ?_
    simp only [Function.comp_apply]
    push_cast
    rw [A.C.cast_val]
    ring
  exact A.C.cong_holds (A.fieldSum_bridgeTerms K.modulus_le hS hmask hcol hpad hN hlen hval)

/-- Once row 11 has come, the terms it left are those of the final weights. -/
theorem terms_of_frozen (ctx : Ctx Stmt Hd Pins) : ∀ evs : List (Event p Fp Fq2),
    (A.state ctx evs).frozen = true →
      (bfold (A.columnTerms ctx) evs).terms = A.columnTerms ctx evs := by
  intro evs
  induction evs using List.reverseRecOn with
  | nil =>
    intro h
    cases h
  | append_singleton evs ev ih =>
    intro h
    obtain ⟨l, rec⟩ := ev
    have e1 : A.state ctx (evs ++ [⟨l, rec⟩]) =
        gnext A.padWords (A.gate ctx) (A.state ctx evs) ⟨l, rec⟩ := gfold_concat _ _ _ _
    rw [bfold_concat]
    cases hf : (A.state ctx evs).frozen with
    | true =>
      have e2 : A.columnTerms ctx (evs ++ [⟨l, rec⟩]) = A.columnTerms ctx evs := by
        funext k
        exact (congrArg (fun st : GState p Fp =>
          colTerms A.limbBits A.digits (A.limbs ctx)
            (fun s => A.C.val (st.words (A.gate ctx st.eq) s)) k)
          (e1.trans (gnext_of_frozen ⟨l, rec⟩ hf)) :)
      rw [e2]
      cases l <;> first
        | rfl
        | exact ih hf
    | false =>
      rw [e1, gnext_of_live _ hf] at h
      obtain rfl := gstep_frozen _ _ _ _ _ h hf
      have e2 : A.columnTerms ctx (evs ++ [⟨.columns, rec⟩]) = A.columnTerms ctx evs := by
        funext k
        exact (congrArg (fun st : GState p Fp =>
          colTerms A.limbBits A.digits (A.limbs ctx)
            (fun s => A.C.val (st.words (A.gate ctx st.eq) s)) k)
          (e1.trans (gnext_of_live ⟨.columns, rec⟩ hf)) :)
      rw [e2]
      rfl

/-- A log with row 11 has stopped the state. -/
theorem frozen_of_columns (ctx : Ctx Stmt Hd Pins) : ∀ evs : List (Event p Fp Fq2),
    Label.columns ∈ evs.map Sigma.fst → (A.state ctx evs).frozen = true := by
  intro evs
  induction evs using List.reverseRecOn with
  | nil =>
    intro h
    simp at h
  | append_singleton evs ev ih =>
    intro h
    obtain ⟨l, rec⟩ := ev
    have e1 : A.state ctx (evs ++ [⟨l, rec⟩]) =
        gnext A.padWords (A.gate ctx) (A.state ctx evs) ⟨l, rec⟩ := gfold_concat _ _ _ _
    rw [e1]
    cases hf : (A.state ctx evs).frozen with
    | true =>
      rw [gnext_of_frozen _ hf]
      exact hf
    | false =>
      rw [gnext_of_live _ hf]
      rw [List.map_append, List.mem_append] at h
      rcases h with h | h
      · rw [ih h] at hf
        cases hf
      · simp only [List.map_cons, List.map_nil, List.mem_singleton] at h
        subst h
        rfl

end Pallas

end Data

/-! ## The rows and the bridge -/

section Rows

variable {Fp Fq2 : Type} [Field Fp] [DecidableEq Fp] [Field Fq2] [DecidableEq Fq2]
  {Stmt Wit Hd Pins : Type} {p : Profile} {q m : ℕ}
  (P : Compiled p Fp Fq2 Stmt Hd Pins)
  (A : Pallas p P.witnessWords q m Fp Fq2 Stmt Wit Hd Pins)

/-- The values of the witness slots: the limbs in the committed bits before their pads
(`Slot::read`, `circuit/relation/mod.rs:284-290`). -/
def Pallas.values (ctx : Ctx Stmt Hd Pins) (w : Wit) (s : ℕ) : Fp :=
  (slotVal A.limbBits (committedBit P (A.words ctx.stmt w [])) (A.limbs ctx) s : Fp)

/-- The clear values of rows 2 to 5, 8 and 9: `clearOf` on the state of the replay after the
log, the slot values of the witness and the pad words drawn so far. -/
def Pallas.other (l : Label) (qs : Pub (sorts Fp Fq2) (kind p) Stmt Hd Pins)
    (s : Sec (sorts Fp Fq2) (kind p) Wit) : Option ((kind p l).Clear (sorts Fp Fq2)) :=
  clearOf (A.gate qs.reg) A.slots (A.values P qs.reg s.wit) (A.state qs.reg qs.events)
    (padVec s.pads) l

/-- The bridge whose Pallas side is the model of this file. -/
def Pallas.bridge : Bridge p P.witnessWords q Fp Fq2 Stmt Wit Hd Pins where
  words := A.words
  columnTerms := A.columnTerms
  pallas := A.pallasCong
  other := A.other P
  X := A.X
  active := A.active
  foldPad := A.foldPad
  columnPad := A.columnPad
  roundPad := A.roundPad
  quotientPad := A.quotientPad

/-- The relation, in the form that the gate sumcheck proves: for a satisfying witness, the sum
of the gate over the cube is minus the constant minus the linear part
(`masked_pallas.rs:399-401`), at every equation point. It is a statement about the compiled
relation and the slot values, and holds no fact about a prover. -/
def Pallas.Relation (Satisfies : Stmt → Wit → Prop) : Prop :=
  ∀ (ctx : Ctx Stmt Hd Pins) (w : Wit), Satisfies ctx.stmt w → ∀ e : Fin p.eqLog → Fp,
    gateSum p.groups p.gateRounds ((A.gate ctx e).table A.slots (A.values P ctx w)) =
      -(A.gate ctx e).constant - (A.gate ctx e).linear A.slots (A.values P ctx w)

/-- Where the witness words keep the pad words of the Pallas reduction: the 256 bits at
`pallasPad i` are the canonical representative of pad word `i` in the order of the draws, the
third word of a triple included (`pcs/bitz/mod.rs:179-198`). This is a statement about the
prover's packing of its witness, asked of draws whose labels begin the schedule. -/
structure Pallas.Layout : Prop where
  /-- The bits of pad word `i` are at `pallasPad i + j`. -/
  pad : ∀ x w pads, pads.map Sigma.fst <+: schedule p →
    ∀ i, i < (padList pads).length → ∀ j : Fin 256,
      ((A.bridge P).rows P).bits P x w pads (A.pallasPad i + j) =
        (BitVec.ofNat 256 (A.C.val (padVec pads i))).getLsbD j

end Rows

/-! ## The invariant along a run -/

section Reachable

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd Pins Why : Type} {p : Profile} {q m : ℕ}
  {P : Compiled p Fp Fq2 Stmt Hd Pins} {Src : Source p Fp Fq2 Stmt Hd Pins}
  (A : Pallas p P.witnessWords q m Fp Fq2 Stmt Wit Hd Pins)
  {ν : Laws (sorts Fp Fq2) HC} {Satisfies : Stmt → Wit → Prop} {header : Stmt → HC → Hd}

variable {A}

/-- **The invariant of the replay holds on every reachable state.** For the prover `Rows.model`
of the rows of `Pallas.bridge`: the count of the state is the number of pad words drawn, and
`PInv` holds for the slot values of the witness and the pad words drawn.

Conditional on the numbers `K` and on the relation `hrel`. Each row is its step of `PInv`, with
the message read off `Kind.Sent`: the clear value of `Pallas.other` under the pads of the
draw. -/
theorem Pallas.reach_inv (K : A.Public) (hrel : A.Relation P Satisfies) {r : List Label}
    {qs : Pub (sorts Fp Fq2) (kind p) Stmt Hd Pins} {t : Sec (sorts Fp Fq2) (kind p) Wit}
    (h : Reach (tableModel P ((A.bridge P).rows P).committed Src (((A.bridge P).rows P).model P))
      (replay (Why := Why) P header) ν Satisfies (schedule p) r qs t) :
    (A.state qs.reg qs.events).n = (padList t.pads).length ∧
      PInv (A.gate qs.reg) A.slots A.padWords (A.values P qs.reg t.wit)
        (A.state qs.reg qs.events) (padList t.pads) := by
  induction h with
  | start hw hhc pins => exact ⟨rfl, PInv.header fun _ => 0⟩
  | @step l r qs qs' t t' c h₀ hc hdone ih =>
    obtain ⟨v, e, hv, hadm, hsent, rfl, rfl⟩ := step_done hdone
    obtain ⟨hn, I⟩ := ih
    have e1 : A.state qs.reg (qs.events ++ [⟨l, e⟩]) =
        gnext A.padWords (A.gate qs.reg) (A.state qs.reg qs.events) ⟨l, e⟩ :=
      gfold_concat _ _ _ _
    change (A.state qs.reg (qs.events ++ [⟨l, e⟩])).n =
        (padList (t.pads ++ [⟨l, c.1⟩])).length ∧
      PInv (A.gate qs.reg) A.slots A.padWords (A.values P qs.reg t.wit)
        (A.state qs.reg (qs.events ++ [⟨l, e⟩])) (padList (t.pads ++ [⟨l, c.1⟩]))
    rw [e1, padList_concat]
    refine PInv.next K.degree_pos K.group_le (hrel qs.reg t.wit (reach_satisfies h₀)) hn I l
      _ qs c e fun hl => ⟨v, ?_, hsent⟩
    cases l <;> first
      | exact hl.elim
      | exact hv

/-- **The lifted Pallas congruence holds before row 15.** For the prover `Rows.model` of the
rows of `Pallas.bridge`, on every reachable state before row 15, `Pallas.pallasCong` holds for
the committed bits. This is the field `pallas` of `Bridge.Incoming`.

Conditional on the numbers `K` and `KB`, on the relation `hrel`, and on the layouts `L` and `LP`
of the witness words. No hypothesis is about a reachable state. The final claim of the replay
is the slot values under the final weights (`Pallas.reach_inv`); the column sums of row 11 with
the powers of the radix are the same integer (`sum_colTerms`); and the masked sums are those
under their pads (`Bridge.reach_inv`). -/
theorem Pallas.pallas_before (K : A.Public) (KB : (A.bridge P).Public)
    (hrel : A.Relation P Satisfies) (L : (A.bridge P).Layout P) (LP : A.Layout P)
    {r : List Label} {qs : Pub (sorts Fp Fq2) (kind p) Stmt Hd Pins}
    {t : Sec (sorts Fp Fq2) (kind p) Wit}
    (h : Reach (tableModel P ((A.bridge P).rows P).committed Src (((A.bridge P).rows P).model P))
      (replay (Why := Why) P header) ν Satisfies (schedule p) (.pallasQuotient :: r) qs t) :
    (A.pallasCong qs.reg qs.events).Holds
      (((A.bridge P).rows P).bits P qs.reg.stmt t.wit t.pads) := by
  cases hout : (A.state qs.reg qs.events).out with
  | none =>
    rw [Pallas.pallasCong, hout]
    exact Nat.zero_mod _
  | some a =>
    rw [Pallas.pallasCong, hout]
    obtain ⟨hn, I⟩ := A.reach_inv K hrel h
    obtain ⟨hN, hlen, heval⟩ := I.out a hout
    have BI := (A.bridge P).reach_inv KB L h
    obtain ⟨hq, ht⟩ := reach_labels h
    have hpre : t.pads.map Sigma.fst <+: schedule p := ⟨_, ht⟩
    have hterms := A.terms_of_frozen qs.reg qs.events
      (A.frozen_of_columns qs.reg qs.events (columns_before_quotient hq))
    have hc := BI.column
    rw [show (bfold ((A.bridge P).columnTerms qs.reg) qs.events).terms =
      A.columnTerms qs.reg qs.events from hterms] at hc
    have hlt := BI.column_lt
    rw [show (bfold ((A.bridge P).columnTerms qs.reg) qs.events).terms =
      A.columnTerms qs.reg qs.events from hterms] at hlt
    exact A.bridge_holds K qs.reg hlt hc (L.column _ _ _ hpre)
      (fun i hi j => LP.pad _ _ _ hpre i hi j) hN hlen (heval _ (agree_getD _))

/-- **`Bridge.Incoming` holds for the bridge of a modelled Pallas side.** The Pallas congruence
before row 15 is `Pallas.pallas_before`, and the clear values of rows 2 to 5, 8 and 9 are
defined by `Pallas.other`.

Conditional on the numbers `K` and `KB`, on the relation `hrel`, and on the layouts `L` and
`LP`. None of them is about a reachable state of the prover. -/
theorem Pallas.incoming (K : A.Public) (KB : (A.bridge P).Public)
    (hrel : A.Relation P Satisfies) (L : (A.bridge P).Layout P) (LP : A.Layout P) :
    (A.bridge P).Incoming P
      (tableModel P ((A.bridge P).rows P).committed Src (((A.bridge P).rows P).model P))
      (replay (Why := Why) P header) ν Satisfies where
  pallas := fun h => A.pallas_before K KB hrel L LP h
  other := fun {l} _ _ _ _ hl => by
    cases l <;> first
      | exact hl.elim
      | rfl

end Reachable

end PQZcash.Hinoki.ZK.Recovery
