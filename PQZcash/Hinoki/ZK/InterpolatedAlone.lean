module

public import PQZcash.Hinoki.ZK.Claim
public import PQZcash.Hinoki.ZK.InterpolatedSteps

@[expose] public section

/-!
# Products checked at one point, as a protocol by itself

`InterpolatedSteps.lean` has the step list of the variant of `zakura-core/common` pull request
1474 for every profile, and proves its theorems under the obligations of an honest prover. No
prover of that list is modelled. This file models the new steps alone, with a prover and a
verifier that do what the pull request describes, and proves the obligations for them. So the
steps of the variant, in the kinds of `Schedule.Kind`, have an honest prover whose claim holds:
the claim chain of the new check closes.

## The protocol

The statement is `n` elements of the binary field, and the witness is two factors of each. The
nodes `y` are `2 * n + 1` distinct elements.

* `kids i`, for `i < n`: the prover sends the two factors of product `i` under two fresh pads
  `(a i, b i)`.
* `point`: the verifier draws the point `ρ`. The run stops when `ρ` is a node
  (`Interpolated.pointRule`).
* `evals`: the prover sends the two evaluations at `ρ` of the interpolations through the `n`
  pairs of pads and one more pair `(a n, b n)`, which is the draw of this step. The record of
  the step is the pair divided by the weight of the last node, as in `InterpolatedSteps.lean`.
* `finish`: the verifier draws `n + 3` batch weights.

The committed words are the `n + 1` left pads, the `n + 1` right pads, and the `2 * n + 1`
values `Interpolated.products` of the product of the two interpolations at the nodes: `4 * n + 3`
words. The final claim batches `n + 3` forms with the weights: for each product the check
`Interpolated.productCheck` against the public product, and the three forms
`Interpolated.evalChecks` at the point. The query is the linear part of the batched form and
the target is the negation of its public part.

## Results

* `Alone.honest`: the prover and the replay satisfy `Schedule.Honest` on the list, for distinct
  nodes. Its `claim` is proved from the records and the draws that a completed run leaves: each
  product check vanishes (`eval_productCheck`), and the three forms vanish because the committed
  product values interpolate to the product of the two evaluations (`valueAt_products`).
* `Alone.simulated`: so the prefix is simulated from the statement, with the stop at a node,
  when every header is possible. It is `Schedule.simulated`.
* `eval_eq_add_linear`: a form is its public part plus its linear part. `reach_satisfies`: a
  reachable state has a satisfying witness, for every schedule.

## What is not proved

* **This is not Hinoki's prover.** The required claim of each product is a public constant
  here. In Hinoki it is a form in earlier masks, the children come from the layers of the
  product trees, and the batched claim goes on to the binary gates and trace packing. No
  theorem relates this list to `Interpolated.schedule` or to `Recovery.schedule`.
* **Only the binary field.** The Pallas side has the same steps, but its forms join a claim
  over the Pallas field that is not the final claim of a `Replay`.
* **No opening.** The query has no word with coefficient one, so the theorems of the opening
  layer do not apply to this list.
* **Soundness** of the check, and that the nodes and the forms are those of the Rust.
-/

namespace PQZcash.Hinoki.ZK.Interpolated

open PQZcash.Oracle PQZcash.Fields Schedule Recovery Checks

/-! ## The linear part of a form -/

section Linear

variable {K : Type} [CommRing K]

/-- The linear part of a form, as a linear map of the words. -/
def linear (a : Affine K) : (ℕ → K) →ₗ[K] K :=
  (a.terms.map fun x => x.2 • (LinearMap.proj x.1 : (ℕ → K) →ₗ[K] K)).sum

/-- The value of a form is its public part plus its linear part. -/
theorem eval_eq_add_linear (a : Affine K) (mask : ℕ → K) :
    a.eval mask = a.announced + linear a mask := by
  obtain ⟨v, ts⟩ := a
  simp only [Affine.eval, linear]
  congr 1
  induction ts with
  | nil => simp
  | cons x ts ih => simp [ih]

end Linear

/-! ## A reachable state has a satisfying witness -/

section Reach

variable {Φ Γ : Type} {𝔖 : Sorts Φ Γ} [𝔖.Finite] {L : Type} {kind : L → Kind Φ Γ}
  {Stmt Wit HC Hd Pins Why Data : Type} [AddCommGroup Data] [Module 𝔖.B Data]
  {M : ProverModel 𝔖 kind Stmt Wit Hd Pins Data} {R : Replay 𝔖 kind Stmt HC Hd Pins Why Data}
  {ν : Laws 𝔖 HC} {Satisfies : Stmt → Wit → Prop} {sch : List L}

/-- A reachable state has a satisfying witness, for every schedule. -/
theorem reach_satisfies {r : List L} {q : Pub 𝔖 kind Stmt Hd Pins} {t : Sec 𝔖 kind Wit}
    (h : Reach M R ν Satisfies sch r q t) : Satisfies q.reg.stmt t.wit := by
  induction h with
  | start hw _ _ => exact hw
  | step _ _ hdone ih =>
    obtain ⟨v, e, -, -, -, rfl, rfl⟩ := step_done hdone
    exact ih

end Reach

namespace Alone

/-! ## The list -/

/-- The steps of the check by itself. -/
inductive Label where
  /-- The masked factors of product `i`. -/
  | kids (i : ℕ)
  /-- The point. -/
  | point
  /-- The two evaluations at the point. -/
  | evals
  /-- The batch weights. -/
  | finish

/-- The shape of each step, for `n` products: the kinds that `Interpolated.kind` gives the same
steps of the product trees. -/
def kind (n : ℕ) : Label → Kind FieldCode CoinCode
  | .kids _ => .mask .f128 2 .none
  | .point => .coins (.f128 1)
  | .evals => .mask .f128 2 .none
  | .finish => .coins (.f128 (n + 3))

/-- The steps in order. -/
def schedule (n : ℕ) : List Label :=
  (List.range n).map .kids ++ [.point, .evals, .finish]

/-- The statement holds the product of the two factors of each of the `n` pairs. -/
def Satisfies (n : ℕ) (x : ℕ → F128) (w : ℕ → F128 × F128) : Prop :=
  ∀ i < n, x i = (w i).1 * (w i).2

variable {Fp Fq2 : Type} [Field Fp] [DecidableEq Fp] [Field Fq2] [DecidableEq Fq2] {n : ℕ}
  {HC Hd Pins : Type}

/-! ## Reading the log and the draws -/

/-- The masked factors of a `kids` record. -/
def kidOf : Ev (sorts Fp Fq2) (kind n) → Option (F128 × F128)
  | ⟨.kids _, m⟩ => some (m.1 0, m.1 1)
  | _ => none

/-- The point of a `point` record. -/
def pointOf : Ev (sorts Fp Fq2) (kind n) → Option F128
  | ⟨.point, c⟩ => some (c 0)
  | _ => none

/-- The pair of an `evals` record. -/
def evalsOf : Ev (sorts Fp Fq2) (kind n) → Option (F128 × F128)
  | ⟨.evals, m⟩ => some (m.1 0, m.1 1)
  | _ => none

/-- The weights of a `finish` record. -/
def batchOf : Ev (sorts Fp Fq2) (kind n) → Option (List F128)
  | ⟨.finish, c⟩ => some (List.ofFn c)
  | _ => none

/-- The pair of pads of a draw: of a `kids` step, or of the `evals` step. -/
def padOf : PadEv (sorts Fp Fq2) (kind n) → Option (F128 × F128)
  | ⟨.kids _, u⟩ => some (u 0, u 1)
  | ⟨.evals, u⟩ => some (u 0, u 1)
  | _ => none

/-- The masked factors of product `i` in a log. -/
def kid (es : List (Ev (sorts Fp Fq2) (kind n))) (i : ℕ) : F128 × F128 :=
  (es.filterMap kidOf).getD i (0, 0)

/-- The point of a log. -/
def point (es : List (Ev (sorts Fp Fq2) (kind n))) : F128 :=
  (es.filterMap pointOf).head?.getD 0

/-- The recorded pair of the evaluations of a log. -/
def sentPair (es : List (Ev (sorts Fp Fq2) (kind n))) : F128 × F128 :=
  (es.filterMap evalsOf).head?.getD (0, 0)

/-- The batch weights of a log. -/
def batch (es : List (Ev (sorts Fp Fq2) (kind n))) : List F128 :=
  (es.filterMap batchOf).head?.getD []

/-- Pair `j` of pads among the draws: the pads of product `j`, and after them the last pair. -/
def factor (pads : List (PadEv (sorts Fp Fq2) (kind n))) (j : ℕ) : F128 × F128 :=
  (pads.filterMap padOf).getD j (0, 0)

/-! ## The committed words -/

/-- The committed words: the `n + 1` left pads, the `n + 1` right pads, and the `2 * n + 1`
values at the nodes of the product of the two interpolations. -/
noncomputable def words (y : Fin (2 * n + 1) → F128)
    (pads : List (PadEv (sorts Fp Fq2) (kind n))) (k : ℕ) : F128 :=
  if k < n + 1 then (factor pads k).1
  else if k < 2 * (n + 1) then (factor pads (k - (n + 1))).2
  else if h : k - 2 * (n + 1) < 2 * n + 1 then
    products y (fun j : Fin (n + 1) => (factor pads j).1)
      (fun j : Fin (n + 1) => (factor pads j).2) ⟨k - 2 * (n + 1), h⟩
  else 0

/-- The first `n + 1` words are the left pads. -/
theorem words_left (y : Fin (2 * n + 1) → F128) (pads : List (PadEv (sorts Fp Fq2) (kind n)))
    (j : Fin (n + 1)) : words y pads (0 + (j : ℕ)) = (factor pads j).1 := by
  rw [words, Nat.zero_add]
  simp only [j.2, ↓reduceIte]

/-- The next `n + 1` words are the right pads. -/
theorem words_right (y : Fin (2 * n + 1) → F128) (pads : List (PadEv (sorts Fp Fq2) (kind n)))
    (j : Fin (n + 1)) : words y pads (n + 1 + (j : ℕ)) = (factor pads j).2 := by
  have h1 : ¬ n + 1 + (j : ℕ) < n + 1 := by omega
  have h2 : n + 1 + (j : ℕ) < 2 * (n + 1) := by omega
  have h3 : n + 1 + (j : ℕ) - (n + 1) = j := by omega
  rw [words]
  simp only [h1, h2, h3, ↓reduceIte]

/-- The last `2 * n + 1` words are the product values. -/
theorem words_product (y : Fin (2 * n + 1) → F128)
    (pads : List (PadEv (sorts Fp Fq2) (kind n))) (j : Fin (2 * n + 1)) :
    words y pads (2 * (n + 1) + (j : ℕ)) =
      products y (fun j : Fin (n + 1) => (factor pads j).1)
        (fun j : Fin (n + 1) => (factor pads j).2) j := by
  have h1 : ¬ 2 * (n + 1) + (j : ℕ) < n + 1 := by omega
  have h2 : ¬ 2 * (n + 1) + (j : ℕ) < 2 * (n + 1) := by omega
  have h3 : 2 * (n + 1) + (j : ℕ) - 2 * (n + 1) = j := by omega
  have h4 : 2 * (n + 1) + (j : ℕ) - 2 * (n + 1) < 2 * n + 1 := by omega
  rw [words]
  simp only [h1, h2, h4, ↓reduceIte, ↓reduceDIte]
  exact congrArg _ (Fin.ext h3)

/-! ## The prover and the verifier -/

/-- The forms of the verifier: for each product its check against the public product, and the
three forms at the point. The two evaluations are the recorded pair times the weight of the
last node. -/
noncomputable def checks (y : Fin (2 * n + 1) → F128)
    (q : Pub (sorts Fp Fq2) (kind n) (ℕ → F128) Hd Pins) : List (Affine F128) :=
  (List.range n).map (fun i =>
      productCheck i (n + 1 + i) (2 * (n + 1) + i) (.read (kid q.events i).1 i)
        (.read (kid q.events i).2 (n + 1 + i)) (.const (q.reg.stmt i))) ++
    evalChecks 0 (n + 1) (2 * (n + 1)) y (point q.events)
      (weight (low y) (point q.events) (Fin.last n) * (sentPair q.events).1)
      (weight (low y) (point q.events) (Fin.last n) * (sentPair q.events).2)

/-- The batched form of the final claim. -/
noncomputable def total (y : Fin (2 * n + 1) → F128)
    (q : Pub (sorts Fp Fq2) (kind n) (ℕ → F128) Hd Pins) : Affine F128 :=
  finishAffine (.const 0) (checks y q) (batch q.events)

/-- The verifier: the point step stops at a node, no other step stops, and the final claim is
that the batched form vanishes on the committed words. -/
noncomputable def replay (header : (ℕ → F128) → HC → Hd) (y : Fin (2 * n + 1) → F128) :
    Replay (sorts Fp Fq2) (kind n) (ℕ → F128) HC Hd Pins Unit (ℕ → F128) where
  header := header
  rule
    | .kids _ => fun _ _ _ => none
    | .point => fun _ c => pointRule y (c 0)
    | .evals => fun _ _ _ => none
    | .finish => fun _ _ => none
  query q := linear (total y q)
  target q := -(total y q).announced

/-- The prover: the clear values of product `i` are its two factors, and those of the
evaluations are `normal` of the pads drawn so far at the point of the log. The committed vector
is `words` of the draws. -/
noncomputable def model (y : Fin (2 * n + 1) → F128) :
    ProverModel (sorts Fp Fq2) (kind n) (ℕ → F128) (ℕ → F128 × F128) Hd Pins (ℕ → F128) where
  clear
    | .kids i, _, t => some ![(t.wit i).1, (t.wit i).2]
    | .point, _, _ => some ()
    | .evals, q, t =>
        some ![normal (low y) (point q.events) fun j : Fin n => (factor t.pads j).1,
          normal (low y) (point q.events) fun j : Fin n => (factor t.pads j).2]
    | .finish, _, _ => some ()
  data _ _ pads := words y pads

/-! ## The records and the draws of a completed run -/

/-- A map that an extractor sends to `none` leaves nothing. -/
theorem filterMap_map_none {α β γ : Type} (f : β → Option γ) (g : α → β) (l : List α)
    (h : ∀ i, f (g i) = none) : (l.map g).filterMap f = [] := by
  rw [List.filterMap_map]
  exact List.filterMap_eq_nil_iff.mpr fun a _ => h a

/-- A map that an extractor reads everywhere is read as a map. -/
theorem filterMap_map_some {α β γ : Type} (f : β → Option γ) (g : α → β) (k : α → γ)
    (l : List α) (h : ∀ i, f (g i) = some (k i)) : (l.map g).filterMap f = l.map k := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.map_cons, List.filterMap_cons_some (h i), ih, List.map_cons]

/-- What a completed masked step recorded: the clear values under the pads, and the coins. -/
theorem sent_mask {Φ Γ : Type} {𝔖 : Sorts Φ Γ} {Q Why : Type} {φ : Φ} {c : Γ} {m : ℕ}
    {rule : (Kind.mask φ m c : Kind Φ Γ).Rule 𝔖 Q Why} {q : Q} {v : Fin m → 𝔖.El φ}
    {cn : (Fin m → 𝔖.El φ) × 𝔖.Coin c} {e : (Fin m → 𝔖.El φ) × 𝔖.Coin c}
    (h : (Kind.mask φ m c : Kind Φ Γ).Sent rule q v cn e) : e = (v + cn.1, cn.2) :=
  h.2

variable [Fintype Fp] [Fintype Fq2]

/-- **After the `kids` steps the log holds the masked factors.** If the schedule is the steps
`kids i` for `i` in `pre`, without repetition, and then `rest`, a reachable state with `rest`
remaining has one record for each `i`, the two factors of the witness under the pads `u i`, and
the draws are these pads. -/
theorem reach_kids (header : (ℕ → F128) → HC → Hd) (y : Fin (2 * n + 1) → F128)
    {ν : Laws (sorts Fp Fq2) HC} (pre : List ℕ) :
    pre.Nodup → ∀ {rest : List Label} {q : Pub (sorts Fp Fq2) (kind n) (ℕ → F128) Hd Pins}
      {t : Sec (sorts Fp Fq2) (kind n) (ℕ → F128 × F128)},
      schedule n = pre.map Label.kids ++ rest →
      Reach (model y) (replay header y) ν (Satisfies n) (schedule n) rest q t →
      ∃ u : ℕ → Fin 2 → F128,
        q.events = pre.map (fun i => ⟨.kids i, (![(t.wit i).1, (t.wit i).2] + u i, ())⟩) ∧
          t.pads = pre.map fun i => ⟨.kids i, u i⟩ := by
  induction pre using List.reverseRecOn with
  | nil =>
    intro _ rest q t hsch h
    obtain ⟨hev, hpd⟩ := reach_labels h
    have hsch' : schedule n = rest := by simpa using hsch
    rw [hsch'] at hev hpd
    exact ⟨fun _ => 0, by simpa using hev, by simpa using hpd⟩
  | append_singleton pre k ih =>
    intro hnd rest q t hsch h
    have hsch' : schedule n = pre.map Label.kids ++ Label.kids k :: rest := by simpa using hsch
    obtain ⟨q₀, t₀, v, c, e, h₀, hv, hs, rfl, rfl⟩ := reach_prev hsch' h
    have hnd' : pre.Nodup := hnd.of_append_left
    have hk : k ∉ pre := fun hmem =>
      List.disjoint_of_nodup_append hnd hmem (List.mem_singleton_self k)
    obtain ⟨u, hE, hP⟩ := ih hnd' hsch' h₀
    obtain rfl : (![(t₀.wit k).1, (t₀.wit k).2] : Fin 2 → F128) = v := Option.some.inj hv
    obtain rfl : e = _ := sent_mask hs
    have hne : ∀ i ∈ pre, Function.update u k c.1 i = u i := fun i hi =>
      Function.update_of_ne (fun hik : i = k => hk (hik ▸ hi)) _ _
    refine ⟨Function.update u k c.1, ?_, ?_⟩
    · change q₀.events ++ [_] = _
      rw [hE, List.map_append, List.map_singleton]
      congr 1
      · exact List.map_congr_left fun i hi =>
          congrArg (fun z : Fin 2 → F128 =>
            (⟨Label.kids i, (![(t₀.wit i).1, (t₀.wit i).2] + z, ())⟩ :
              Ev (sorts Fp Fq2) (kind n))) (hne i hi).symm
      · exact congrArg (fun z : Fin 2 → F128 =>
          [(⟨Label.kids k, (![(t₀.wit k).1, (t₀.wit k).2] + z, ())⟩ :
            Ev (sorts Fp Fq2) (kind n))]) (Function.update_self k c.1 u).symm
    · change t₀.pads ++ [_] = _
      rw [hP, List.map_append, List.map_singleton]
      congr 1
      · exact List.map_congr_left fun i hi =>
          congrArg (fun z : Fin 2 → F128 =>
            (⟨Label.kids i, z⟩ : PadEv (sorts Fp Fq2) (kind n))) (hne i hi).symm
      · exact congrArg (fun z : Fin 2 → F128 =>
          [(⟨Label.kids k, z⟩ : PadEv (sorts Fp Fq2) (kind n))])
          (Function.update_self k c.1 u).symm

omit [Fintype Fp] [Fintype Fq2] in
/-- **The final claim, from the log and the draws as lists.** Let the log hold the factors `w`
under the pads `u`, the point `c₁ 0`, which is no node, the pair `normal` of the pads under the
last pair `d`, and the batch weights, and let the draws be these pads. Then the committed words
satisfy the final claim. -/
theorem claim_of_lists {y : Fin (2 * n + 1) → F128} (hy : Function.Injective y)
    {q : Pub (sorts Fp Fq2) (kind n) (ℕ → F128) Hd Pins}
    {pads : List (PadEv (sorts Fp Fq2) (kind n))} {w : ℕ → F128 × F128}
    (u : ℕ → Fin 2 → F128) (c₁ : Fin 1 → F128) (d : Fin 2 → F128) (e₃ : Fin (n + 3) → F128)
    (hsat : Satisfies n q.reg.stmt w) (hρ : pointRule (Why := Unit) y (c₁ 0) = none)
    (hq : q.events = (List.range n).map (fun i =>
        (⟨.kids i, (![(w i).1, (w i).2] + u i, ())⟩ : Ev (sorts Fp Fq2) (kind n))) ++
      [⟨.point, c₁⟩,
        ⟨.evals, (![normal (low y) (c₁ 0) fun j : Fin n => u j 0,
          normal (low y) (c₁ 0) fun j : Fin n => u j 1] + d, ())⟩, ⟨.finish, e₃⟩])
    (hpads : pads = (List.range n).map (fun i =>
        (⟨.kids i, u i⟩ : PadEv (sorts Fp Fq2) (kind n))) ++
      [⟨.point, ()⟩, ⟨.evals, d⟩, ⟨.finish, ()⟩]) :
    linear (total y q) (words y pads) = -(total y q).announced := by
  have hw := weight_last_ne_zero_of_pointRule hy hρ
  have hkid : ∀ i, i < n → kid q.events i = ((w i).1 + u i 0, (w i).2 + u i 1) := by
    intro i hi
    rw [kid, hq, List.filterMap_append, filterMap_map_some kidOf _
      (fun i => ((w i).1 + u i 0, (w i).2 + u i 1)) _ (fun _ => rfl)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append, hi]
  have hpt : point q.events = c₁ 0 := by
    rw [point, hq, List.filterMap_append, filterMap_map_none pointOf _ _ (fun _ => rfl)]
    rfl
  have hsp : sentPair q.events =
      (normal (low y) (c₁ 0) (fun j : Fin n => u j 0) + d 0,
        normal (low y) (c₁ 0) (fun j : Fin n => u j 1) + d 1) := by
    rw [sentPair, hq, List.filterMap_append, filterMap_map_none evalsOf _ _ (fun _ => rfl)]
    rfl
  have htail : ([⟨.point, ()⟩, ⟨.evals, d⟩, ⟨.finish, ()⟩] :
      List (PadEv (sorts Fp Fq2) (kind n))).filterMap padOf = [(d 0, d 1)] := rfl
  have hfac : ∀ j, j < n → factor pads j = (u j 0, u j 1) := by
    intro j hj
    rw [factor, hpads, List.filterMap_append, htail, filterMap_map_some padOf _
      (fun i => (u i 0, u i 1)) _ (fun _ => rfl)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append, hj]
  have hlast : factor pads n = (d 0, d 1) := by
    rw [factor, hpads, List.filterMap_append, htail, filterMap_map_some padOf _
      (fun i => (u i 0, u i 1)) _ (fun _ => rfl)]
    simp [List.getD_eq_getElem?_getD]
  have ha : (fun j : Fin (n + 1) => (factor pads j).1) =
      Fin.snoc (fun j : Fin n => u j 0) (d 0) := by
    funext j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [Fin.snoc_last, Fin.val_last, hlast]
    · rw [Fin.snoc_castSucc, Fin.val_castSucc, hfac j j.2]
  have hb : (fun j : Fin (n + 1) => (factor pads j).2) =
      Fin.snoc (fun j : Fin n => u j 1) (d 1) := by
    funext j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [Fin.snoc_last, Fin.val_last, hlast]
    · rw [Fin.snoc_castSucc, Fin.val_castSucc, hfac j j.2]
  have hu : weight (low y) (point q.events) (Fin.last n) * (sentPair q.events).1 =
      valueAt (low y) (point q.events) (fun j : Fin (n + 1) => (factor pads j).1) := by
    rw [hpt, hsp, ha]
    exact weight_mul_normal_add hw _ _
  have hv : weight (low y) (point q.events) (Fin.last n) * (sentPair q.events).2 =
      valueAt (low y) (point q.events) (fun j : Fin (n + 1) => (factor pads j).2) := by
    rw [hpt, hsp, hb]
    exact weight_mul_normal_add hw _ _
  have h0 : (total y q).eval (words y pads) = 0 := by
    rw [total, checks, hu, hv, eval_finishAffine_evalChecks (words y pads) (.const 0) _ _ ?_ hy
      _ _ (point q.events) (words_left y pads) (words_right y pads) (words_product y pads)]
    · simp [Affine.eval, Affine.const]
    · intro c hc
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
      have hi' : i < n := List.mem_range.mp hi
      have hf := hfac i hi'
      rw [hkid i hi']
      refine eval_productCheck (words y pads) i (n + 1 + i) (2 * (n + 1) + i)
        (.const (q.reg.stmt i)) (w i).1 (w i).2 (u i 0) (u i 1) ?_ ?_ ?_ ?_
      · have h1 : words y pads (0 + i) = (factor pads i).1 := words_left y pads ⟨i, by omega⟩
        rw [Nat.zero_add] at h1
        exact h1.trans (by rw [hf])
      · exact (words_right y pads ⟨i, by omega⟩).trans
          (show (factor pads i).2 = u i 1 by rw [hf])
      · exact (words_product y pads ⟨i, by omega⟩).trans
          ((products_low hy _ _ ⟨i, by omega⟩).trans
            (show (factor pads i).1 * (factor pads i).2 = u i 0 * u i 1 by rw [hf]))
      · rw [show (Affine.const (q.reg.stmt i)).eval (words y pads) = q.reg.stmt i by
          simp [Affine.eval, Affine.const]]
        exact hsat i hi'
  rw [eval_eq_add_linear] at h0
  exact eq_neg_of_add_eq_zero_right h0

/-- **The prover of the check by itself is honest.** For distinct nodes, the model and the
replay of this file satisfy `Schedule.Honest` on the list: the clear values of each step are
defined, and after a completed run the committed words satisfy the final claim. The claim holds
because the check of each product vanishes on the pads and their product, and the three forms
at the point vanish on the pads and the product values (`eval_finishAffine_evalChecks`, which
rests on `valueAt_products`).

It is about this list only. The module docstring says what it does not model. -/
theorem honest (header : (ℕ → F128) → HC → Hd) {y : Fin (2 * n + 1) → F128}
    (hy : Function.Injective y) (ν : Laws (sorts Fp Fq2) HC) :
    Honest (model (Hd := Hd) (Pins := Pins) y) (replay header y) ν (Satisfies n)
      (schedule n) where
  ready := fun {l _ _ _} _ => by cases l <;> exact ⟨_, rfl, trivial⟩
  claim := fun {q t} h => by
    have hsat := reach_satisfies h
    obtain ⟨q₃, t₃, v₃, c₃, e₃, h₃, -, -, rfl, rfl⟩ :=
      reach_last (pre := (List.range n).map Label.kids ++ [.point, .evals]) (l := .finish)
        (by simp [schedule]) h
    obtain ⟨q₂, t₂, v₂, c₂, e₂, h₂, hv₂, hs₂, rfl, rfl⟩ :=
      reach_prev (pre := (List.range n).map Label.kids ++ [.point]) (l := .evals)
        (r := [.finish]) (by simp [schedule]) h₃
    obtain ⟨q₁, t₁, v₁, c₁, e₁, h₁, -, hs₁, rfl, rfl⟩ :=
      reach_prev (pre := (List.range n).map Label.kids) (l := .point)
        (r := [.evals, .finish]) rfl h₂
    obtain ⟨u, hK, hP⟩ := reach_kids header y (List.range n) List.nodup_range rfl h₁
    have hρ : pointRule (Why := Unit) y (c₁.2 0) = none := hs₁.1
    obtain rfl : e₁ = c₁.2 := hs₁.2
    obtain rfl : e₂ = _ := sent_mask hs₂
    have hpt : point (q₁.push [⟨.point, c₁.2⟩]).events = c₁.2 0 := by
      change point (q₁.events ++ [_]) = _
      rw [point, hK, List.filterMap_append, filterMap_map_none pointOf _ _ (fun _ => rfl)]
      rfl
    have hfac : ∀ j : Fin n, factor (t₁.push ⟨.point, c₁.1⟩).pads j = (u j 0, u j 1) := by
      intro j
      change factor (t₁.pads ++ [_]) j = _
      rw [factor, hP, List.filterMap_append, filterMap_map_some padOf _
        (fun i => (u i 0, u i 1)) _ (fun _ => rfl)]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append, j.2]
    obtain rfl : (![normal (low y) (c₁.2 0) fun j : Fin n => u j 0,
        normal (low y) (c₁.2 0) fun j : Fin n => u j 1] : Fin 2 → F128) = v₂ := by
      rw [← Option.some.inj hv₂]
      change _ = ![normal (low y) (point (q₁.push [⟨.point, c₁.2⟩]).events) _,
        normal (low y) (point (q₁.push [⟨.point, c₁.2⟩]).events) _]
      rw [hpt]
      simp only [hfac]
    refine claim_of_lists hy u c₁.2 c₂.1 e₃ hsat hρ ?_ ?_
    · change ((q₁.events ++ [_]) ++ [_]) ++ [_] = _
      rw [hK]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      rfl
    · change ((t₁.pads ++ [_]) ++ [_]) ++ [_] = _
      rw [hP]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      rfl

/-- **The check by itself is simulated.** For distinct nodes, the prefix game of the list has a
simulator that reads the statement only, when every header is possible. The simulator stops at
a point that is a node as the real run does. It is `Schedule.simulated` with `honest`. -/
theorem simulated (header : (ℕ → F128) → HC → Hd) {y : Fin (2 * n + 1) → F128}
    (hy : Function.Injective y) (ν : Laws (sorts Fp Fq2) HC)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, header x hc = hd) :
    (game (model (Hd := Hd) (Pins := Pins) y) (replay header y) (schedule n)).Simulated
      (tapes ν (schedule n)) (Satisfies n) :=
  Schedule.simulated (honest header hy ν) hall

end Alone

end PQZcash.Hinoki.ZK.Interpolated

end
