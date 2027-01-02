module

public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.LinearCombination
public import PQZcash.Fields.Binary128
public import PQZcash.Hinoki.ZK.Stage

@[expose] public section

/-!
# Trace packing: sampling a trace-zero word

The ring-switching stage of Hinoki sends 128 words of the binary field that all have trace zero,
and then one blinded combination of the seeds that mask them. This file proves that the verifier's
view of that stage can be produced without the prover's private state. It follows
`pcs/ring_switch/trace_packing.rs::reduce`.

## Setting

`B` is a finite field of characteristic two with `2 ^ n` elements, and `ι` is a finite index type.
In Hinoki `B` has `2 ^ 128` elements and `ι` has 128 elements.

* `hilbert s = s ^ 2 + s` is the mask of a seed `s`.
* `tr n x` is the sum of `x ^ 2 ^ j` for `j < n`, the trace of `x` down to the field of two
  elements. The Rust computes the trace of a basis word by the same sum.

## The algebra

`hilbert` is additive and two-to-one (`hilbert_eq_zero_iff`), and its values have trace zero
(`tr_hilbert`). A count shows that every word of trace zero is a value of `hilbert`
(`exists_hilbert_eq`).

## The stage

The private state gives a clear word `Z i` for each index. The incoming invariant is that every
`Z i` has trace zero. Hinoki's honest prover satisfies it when the claim before the stage holds.
That fact is not proved here.

* `real`: draw seeds `s` and a blind `r`. Send `Z i + hilbert (s i)`. The verifier checks the
  traces and answers with batch weights `δ`. Send `r + ∑ i, s i * δ i`. The verifier answers with
  a scalar `η`. Each answer comes from a kernel that reads everything public so far and may abort.
* `simLaw`: draw seeds and send their masks, then send a uniform word. It reads no private state.
* `trace_view_hvzk_capstone`: the two have the same law, aborts included. The simulated run never
  fails the trace check, so neither does the real one.
* `stage`, `stage_hvzk` and `simStage` state this as a `StageHVZK`, with the simulator as a function
  on explicit coins when the verifier computes its answers from two tapes.

## The packed claim

`Opened` is the outgoing invariant: the two messages are the honest functions of the seeds and the
blind, and the last private word is the square of the blind. From it, `Opened.packedTarget_eq` gives
the verifier's target as a linear form in the seeds, the blind and its square, with weight `1` on
the square. `reduce_packed_capstone` is the same equation with the clear words expanded as in the
Rust, over the witness words and the sumcheck masks.

## Why this trace

`tr` is the power sum, with values `0` and `1` in `B` (`tr_eq_zero_or_eq_one`). It is the formula
in `TraceBasis::new`, and its proofs need only the Frobenius map and a count of roots. Mathlib's
`Algebra.trace (ZMod 2) B` would need an algebra structure on `B` and the Galois theory of finite
fields. The two are not compared here.
-/

namespace PQZcash.Hinoki.ZK.Trace

open PQZcash.Oracle

variable {B : Type*}

/-! ## The mask of a seed and the trace -/

section Ring

variable [CommRing B]

/-- The mask of a seed: `s ^ 2 + s`. The Rust computes it as `seed * seed + seed`. -/
def hilbert (s : B) : B :=
  s ^ 2 + s

/-- The trace as a power sum: `x + x ^ 2 + x ^ 4 + …`, with `n` terms. For a field with `2 ^ n`
elements this is the trace down to the field of two elements. -/
def tr (n : ℕ) (x : B) : B :=
  ∑ j ∈ Finset.range n, x ^ 2 ^ j

/-- The trace of zero is zero. -/
@[simp] theorem tr_zero (n : ℕ) : tr n (0 : B) = 0 := by
  simp [tr]

variable [CharP B 2]

/-- The mask is additive in characteristic two. -/
theorem hilbert_add (a b : B) : hilbert (a + b) = hilbert a + hilbert b := by
  simp only [hilbert, CharTwo.add_sq]
  ring

/-- The trace is additive in characteristic two. -/
theorem tr_add (n : ℕ) (x y : B) : tr n (x + y) = tr n x + tr n y := by
  simp only [tr, add_pow_char_pow, Finset.sum_add_distrib]

/-- Squaring commutes with the trace in characteristic two. -/
theorem tr_sq_eq (n : ℕ) (x : B) : tr n x ^ 2 = tr n (x ^ 2) := by
  rw [tr, CharTwo.sum_sq]
  exact Finset.sum_congr rfl fun j _ => by rw [← pow_mul, ← pow_mul, mul_comm]

/-- The trace as an additive map. -/
def trHom (n : ℕ) : B →+ B where
  toFun := tr n
  map_zero' := tr_zero n
  map_add' := tr_add n

end Ring

section Field

variable [Field B] [CharP B 2]

/-- **The mask is two-to-one.** A seed has mask zero exactly when it is `0` or `1`. -/
theorem hilbert_eq_zero_iff (s : B) : hilbert s = 0 ↔ s = 0 ∨ s = 1 := by
  rw [show hilbert s = s * (s + 1) by simp only [hilbert]; ring, mul_eq_zero, CharTwo.add_eq_zero]

/-- Two seeds have the same mask exactly when they are equal or differ by one. -/
theorem hilbert_eq_hilbert_iff (a b : B) : hilbert a = hilbert b ↔ a = b ∨ a = b + 1 := by
  rw [← CharTwo.add_eq_zero, ← hilbert_add, hilbert_eq_zero_iff, CharTwo.add_eq_zero,
    CharTwo.add_eq_iff_eq_add, add_comm]

variable [Fintype B] {n : ℕ}

omit [CharP B 2] in
/-- The trace does not change when its argument is squared. The squares of the `n` terms are the
same terms moved by one place, because `x ^ 2 ^ n = x` in a field with `2 ^ n` elements. -/
theorem tr_sq (hn : Fintype.card B = 2 ^ n) (x : B) : tr n (x ^ 2) = tr n x := by
  have hshift : tr n (x ^ 2) = ∑ j ∈ Finset.range n, x ^ 2 ^ (j + 1) :=
    Finset.sum_congr rfl fun j _ => by rw [← pow_mul, ← pow_succ']
  have hlast : x ^ 2 ^ n = x := by rw [← hn, FiniteField.pow_card]
  have h := Finset.sum_range_succ' (fun j => x ^ 2 ^ j) n
  rw [Finset.sum_range_succ, hlast, pow_zero, pow_one] at h
  rw [hshift]
  exact (add_right_cancel h).symm

/-- **A mask has trace zero.** -/
theorem tr_hilbert (hn : Fintype.card B = 2 ^ n) (s : B) : tr n (hilbert s) = 0 := by
  rw [hilbert, tr_add, tr_sq hn, CharTwo.add_self_eq_zero]

/-- The trace is `0` or `1`. -/
theorem tr_eq_zero_or_eq_one (hn : Fintype.card B = 2 ^ n) (x : B) : tr n x = 0 ∨ tr n x = 1 := by
  rw [← hilbert_eq_zero_iff, hilbert, tr_sq_eq, tr_sq hn, CharTwo.add_self_eq_zero]

omit [CharP B 2] in
/-- At most half of the field has trace zero. The words of trace zero are roots of the polynomial
`X + X ^ 2 + … + X ^ 2 ^ m`, which is not zero and has degree at most `2 ^ m`. -/
theorem card_tr_eq_zero_le [DecidableEq B] (m : ℕ) :
    (Finset.univ.filter fun x : B => tr (m + 1) x = 0).card ≤ 2 ^ m := by
  open Polynomial in
  set p : B[X] := ∑ j ∈ Finset.range (m + 1), X ^ 2 ^ j with hp
  have heval : ∀ x : B, p.eval x = tr (m + 1) x := fun x => by
    simp [hp, tr, Polynomial.eval_finsetSum]
  have hdeg : p.natDegree ≤ 2 ^ m :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => by
      rw [Polynomial.natDegree_X_pow]
      exact Nat.pow_le_pow_right (by norm_num) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  -- The coefficient of `X` is `1`, so `p` is not zero.
  have hcoeff : p.coeff 1 = 1 := by
    rw [hp, Polynomial.finsetSum_coeff, Finset.sum_eq_single 0]
    · simp
    · intro j _ hj
      simp only [Polynomial.coeff_X_pow, (Nat.one_lt_two_pow hj).ne, ↓reduceIte]
    · simp
  by_contra hlt
  have hzero : p = 0 :=
    Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' p _
      (fun x hx => by rw [heval]; exact (Finset.mem_filter.mp hx).2)
      (hdeg.trans_lt (not_le.mp hlt))
  rw [hzero, Polynomial.coeff_zero] at hcoeff
  exact zero_ne_one hcoeff

/-- **Every word of trace zero is a mask.** The masks have trace zero. There are at least
`2 ^ n / 2` masks, since the mask is two-to-one, and at most `2 ^ n / 2` words of trace zero. -/
theorem exists_hilbert_eq (hn : Fintype.card B = 2 ^ n) {z : B} (hz : tr n z = 0) :
    ∃ s, hilbert s = z := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
    have := Fintype.one_lt_card (α := B)
    rw [hn, h0] at this
    exact absurd this (by norm_num)
  set K : Finset B := Finset.univ.filter fun x : B => tr (m + 1) x = 0 with hK
  set I : Finset B := Finset.univ.image hilbert with hI
  have hsub : I ⊆ K := fun x hx => by
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, tr_hilbert hn s⟩
  -- Each mask has at most two seeds.
  have hfibre : ∀ b ∈ I, (Finset.univ.filter fun a : B => hilbert a = b).card ≤ 2 := by
    intro b hb
    obtain ⟨a₀, -, rfl⟩ := Finset.mem_image.mp hb
    refine (Finset.card_le_card (t := {a₀, a₀ + 1}) fun a ha => ?_).trans Finset.card_le_two
    have := (hilbert_eq_hilbert_iff a a₀).mp (Finset.mem_filter.mp ha).2
    simpa using this
  have hcard : 2 ^ (m + 1) ≤ 2 * I.card := by
    rw [← hn, ← Finset.card_univ]
    exact Finset.card_le_mul_card_image _ 2 hfibre
  have hle : K.card ≤ I.card := by
    have hK' : K.card ≤ 2 ^ m := card_tr_eq_zero_le m
    rw [pow_succ] at hcard
    omega
  have hmem : z ∈ I := by
    rw [Finset.eq_of_subset_of_card_le hsub hle]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
  obtain ⟨s, -, hs⟩ := Finset.mem_image.mp hmem
  exact ⟨s, hs⟩

end Field

/-! ## The transcript and the verifier's side -/

variable {ι Pref σ σ' P' E V₁ V₂ : Type*}

/-- The public transcript of a completed run of the stage. -/
@[ext]
structure Transcript (ι B : Type*) where
  /-- The masked words `U i`, sent first. Each has trace zero in an honest run. -/
  values : ι → B
  /-- The batch weights `δ i`, the verifier's first answer. -/
  delta : ι → B
  /-- The blinded combination `A` of the seeds, sent second. -/
  blinded : B
  /-- The scalar `η`, the verifier's second answer. -/
  eta : B

/-- What is public about a run that stopped early. -/
inductive Abort (ι B E : Type*) where
  /-- The verifier found a word whose trace is not zero. -/
  | trace (values : ι → B)
  /-- The verifier aborted with `e` instead of answering with batch weights. -/
  | weights (values : ι → B) (e : E)
  /-- The verifier aborted with `e` instead of answering with the scalar. -/
  | scalar (values delta : ι → B) (blinded : B) (e : E)

/-- The end of a run: the transcript with the verifier's scalar, or its abort. -/
def close (values delta : ι → B) (blinded : B) :
    Result E B → Result (Abort ι B E) (Transcript ι B)
  | .done eta => .done ⟨values, delta, blinded, eta⟩
  | .abort e => .abort (.scalar values delta blinded e)

/-- The run after the verifier's first answer. On batch weights `δ` the prover sends
`respond δ` and the verifier answers from the kernel `chalη`. An abort ends the run. -/
noncomputable def afterWeights (chalη : Pref → (ι → B) → (ι → B) → B → PMF (Result E B))
    (pre : Pref) (values : ι → B) (respond : (ι → B) → B) :
    Result E (ι → B) → PMF (Result (Abort ι B E) (Transcript ι B))
  | .done delta =>
    (chalη pre values delta (respond delta)).map (close values delta (respond delta))
  | .abort e => PMF.pure (.abort (.weights values e))

/-- The run after the words `values` passed the trace check. The verifier answers from the
kernel `chalδ`, and `afterWeights` follows. -/
noncomputable def converse (chalδ : Pref → (ι → B) → PMF (Result E (ι → B)))
    (chalη : Pref → (ι → B) → (ι → B) → B → PMF (Result E B)) (pre : Pref) (values : ι → B)
    (respond : (ι → B) → B) : PMF (Result (Abort ι B E) (Transcript ι B)) :=
  (chalδ pre values).bind (afterWeights chalη pre values respond)

/-- The verifier's side of the stage, for a prover that sends `values` and then `respond δ`. The
verifier rejects at once if some word has a trace other than zero. Otherwise the run is
`converse`. -/
noncomputable def interact [CommRing B] [DecidableEq B] [Fintype ι] (n : ℕ)
    (chalδ : Pref → (ι → B) → PMF (Result E (ι → B)))
    (chalη : Pref → (ι → B) → (ι → B) → B → PMF (Result E B)) (pre : Pref) (values : ι → B)
    (respond : (ι → B) → B) : PMF (Result (Abort ι B E) (Transcript ι B)) :=
  if ∀ i, tr n (values i) = 0 then converse chalδ chalη pre values respond
  else PMF.pure (.abort (.trace values))

/-- Words of trace zero pass the verifier's check. -/
theorem interact_of_tr_eq_zero [CommRing B] [DecidableEq B] [Fintype ι] {n : ℕ}
    (chalδ : Pref → (ι → B) → PMF (Result E (ι → B)))
    (chalη : Pref → (ι → B) → (ι → B) → B → PMF (Result E B)) (pre : Pref) {values : ι → B}
    (respond : (ι → B) → B) (h : ∀ i, tr n (values i) = 0) :
    interact n chalδ chalη pre values respond = converse chalδ chalη pre values respond :=
  ite_eq_left_of_eq_true _ _ (eq_true h)

/-- A completed run holds the words that were sent and the response to its own batch weights. -/
theorem eq_of_done_mem_support_interact [CommRing B] [DecidableEq B] [Fintype ι] {n : ℕ}
    {chalδ : Pref → (ι → B) → PMF (Result E (ι → B))}
    {chalη : Pref → (ι → B) → (ι → B) → B → PMF (Result E B)} {pre : Pref} {values : ι → B}
    {respond : (ι → B) → B} {t : Transcript ι B}
    (h : .done t ∈ (interact n chalδ chalη pre values respond).support) :
    t.values = values ∧ t.blinded = respond t.delta := by
  rw [interact] at h
  split_ifs at h
  · rw [converse, PMF.mem_support_bind_iff] at h
    obtain ⟨res, -, h⟩ := h
    cases res with
    | abort e => simp [afterWeights] at h
    | done delta =>
      rw [afterWeights, PMF.mem_support_map_iff] at h
      obtain ⟨res, -, h⟩ := h
      cases res with
      | abort e => simp [close] at h
      | done eta =>
        obtain rfl := Result.done.inj h
        exact ⟨rfl, rfl⟩
  · simp at h

/-! ## The two experiments -/

section Experiments

variable [Fintype ι]

/-- The honest prover's first message: each clear word plus the mask of its seed. -/
def announce [CommRing B] (Z seeds : ι → B) : ι → B :=
  fun i => Z i + hilbert (seeds i)

/-- The honest prover's second message for the seeds `pad.1`, the blind `pad.2` and the batch
weights `delta`. The Rust computes it as `blind + dot(seeds, delta)`. -/
def respond [CommRing B] (pad : (ι → B) × B) (delta : ι → B) : B :=
  pad.2 + ∑ i, pad.1 i * delta i

variable [Field B] [CharP B 2] [Fintype B] [DecidableEq B] [DecidableEq ι] {n : ℕ}

omit [Fintype ι] [DecidableEq B] [DecidableEq ι] in
/-- The honest first message has trace zero when the clear words do. -/
theorem tr_announce (hn : Fintype.card B = 2 ^ n) {Z : ι → B} (hZ : ∀ i, tr n (Z i) = 0)
    (seeds : ι → B) (i : ι) : tr n (announce Z seeds i) = 0 := by
  rw [announce, tr_add, hZ, tr_hilbert hn, add_zero]

/-- The real stage, for clear words `Z`. It draws the seeds and the blind, sends `announce Z` of
the seeds, and answers the batch weights with `respond`. It returns the outcome and the draws,
which stay private. -/
noncomputable def real (n : ℕ) (chalδ : Pref → (ι → B) → PMF (Result E (ι → B)))
    (chalη : Pref → (ι → B) → (ι → B) → B → PMF (Result E B)) (Z : ι → B) (pre : Pref) :
    PMF (Result (Abort ι B E) (Transcript ι B) × ((ι → B) × B)) :=
  (uniform ((ι → B) × B)).bind fun pad =>
    (interact n chalδ chalη pre (announce Z pad.1) (respond pad)).map fun out => (out, pad)

/-- The verifier's view of the real stage. -/
noncomputable def realView (n : ℕ) (chalδ : Pref → (ι → B) → PMF (Result E (ι → B)))
    (chalη : Pref → (ι → B) → (ι → B) → B → PMF (Result E B)) (Z : ι → B) (pre : Pref) :
    PMF (Result (Abort ι B E) (Transcript ι B)) :=
  (real n chalδ chalη Z pre).map Prod.fst

/-- The simulated stage. It draws seeds `c.1` and sends their masks, then sends the uniform word
`c.2` whatever the batch weights are. Its arguments are public. It does not run the trace check,
which masks always pass. -/
noncomputable def simLaw (chalδ : Pref → (ι → B) → PMF (Result E (ι → B)))
    (chalη : Pref → (ι → B) → (ι → B) → B → PMF (Result E B)) (pre : Pref) :
    PMF (Result (Abort ι B E) (Transcript ι B)) :=
  (uniform ((ι → B) × B)).bind fun c =>
    converse chalδ chalη pre (fun i => hilbert (c.1 i)) fun _ => c.2

omit [CharP B 2] [DecidableEq B] [DecidableEq ι] [Fintype ι] in
/-- **The blind makes the second message uniform.** Take a response of the form `r + c δ` with a
fresh uniform blind `r`, where `c` may depend on the batch weights and on secrets. The run has the
same law as one with a uniform response. The blind is drawn before the weights, so the proof
first moves its draw after the verifier's first answer. -/
theorem bind_uniform_converse_add (chalδ : Pref → (ι → B) → PMF (Result E (ι → B)))
    (chalη : Pref → (ι → B) → (ι → B) → B → PMF (Result E B)) (pre : Pref) (values : ι → B)
    (c : (ι → B) → B) :
    ((uniform B).bind fun r => converse chalδ chalη pre values fun delta => r + c delta) =
      (uniform B).bind fun a => converse chalδ chalη pre values fun _ => a := by
  simp only [converse]
  rw [PMF.bind_comm, PMF.bind_comm (uniform B)]
  refine congrArg _ (funext fun res => ?_)
  cases res with
  | abort e => rfl
  | done delta =>
    exact bind_uniform_equiv (Equiv.addRight (c delta)) fun a =>
      (chalη pre values delta a).map (close values delta a)

/-- **Perfect HVZK of trace packing.** If every clear word `Z i` has trace zero, the view of the
real stage has the law of the simulated stage, for all verifier kernels. The view holds both
prover messages, both answers, and any abort. Stepped through in the body. -/
theorem trace_view_hvzk_capstone (hn : Fintype.card B = 2 ^ n)
    (chalδ : Pref → (ι → B) → PMF (Result E (ι → B)))
    (chalη : Pref → (ι → B) → (ι → B) → B → PMF (Result E B)) {Z : ι → B}
    (hZ : ∀ i, tr n (Z i) = 0) (pre : Pref) :
    realView n chalδ chalη Z pre = simLaw chalδ chalη pre := by
  -- Each clear word is the mask of some `z i`. The proof uses `z`. The simulator does not.
  choose z hz using fun i => exists_hilbert_eq hn (hZ i)
  have hmask : ∀ seeds : ι → B, announce Z seeds = fun i => hilbert ((z + seeds) i) := fun seeds =>
    funext fun i => by rw [announce, ← hz i, Pi.add_apply, hilbert_add]
  -- The honest words pass the trace check, so the check leaves the real run.
  have hview : realView n chalδ chalη Z pre =
      (uniform (ι → B)).bind fun seeds => (uniform B).bind fun r =>
        converse chalδ chalη pre (announce Z seeds) fun delta =>
          r + ∑ i, seeds i * delta i := by
    have hfst : ∀ (q : PMF (Result (Abort ι B E) (Transcript ι B))) (pad : (ι → B) × B),
        (q.map fun out => (out, pad)).map Prod.fst = q := fun q pad => by
      rw [PMF.map_comp]
      exact PMF.map_id q
    simp only [realView, real, PMF.map_bind, hfst,
      interact_of_tr_eq_zero _ _ _ _ (tr_announce hn hZ _)]
    rw [bind_uniform_prod]
    rfl
  -- First the blind, then the translation of the seeds by `z`.
  rw [hview, simLaw, bind_uniform_prod]
  simp only [bind_uniform_converse_add, hmask]
  exact bind_uniform_add_left z fun m =>
    (uniform B).bind fun a => converse chalδ chalη pre (fun i => hilbert (m i)) fun _ => a

omit [CharP B 2] in
/-- Every completed outcome of `real` holds the honest messages for the draws next to it. -/
theorem eq_of_done_mem_support_real {chalδ : Pref → (ι → B) → PMF (Result E (ι → B))}
    {chalη : Pref → (ι → B) → (ι → B) → B → PMF (Result E B)} {Z : ι → B} {pre : Pref}
    {t : Transcript ι B} {pad : (ι → B) × B}
    (h : (.done t, pad) ∈ (real n chalδ chalη Z pre).support) :
    t.values = announce Z pad.1 ∧ t.blinded = respond pad t.delta := by
  rw [real, PMF.mem_support_bind_iff] at h
  obtain ⟨pad', -, h⟩ := h
  rw [PMF.mem_support_map_iff] at h
  obtain ⟨out, hout, h⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  exact eq_of_done_mem_support_interact hout

end Experiments

/-! ## The stage -/

section Stage

/-- The transcript of a completed honest run with clear words `Z`, draws `pad`, and the
verifier's answers `delta` and `eta`. -/
def honest [CommRing B] [Fintype ι] (Z : ι → B) (pad : (ι → B) × B) (delta : ι → B) (eta : B) :
    Transcript ι B :=
  ⟨announce Z pad.1, delta, respond pad delta, eta⟩

/-- The public state after the stage. A completed run extends the public state `p` by its
transcript. An abort is public together with `p`. -/
def advance (extend : Pref → Transcript ι B → P') (p : Pref) :
    Result (Abort ι B E) (Transcript ι B) → Result (Pref × Abort ι B E) P'
  | .done t => .done (extend p t)
  | .abort e => .abort (p, e)

/-- The end of a real stage: `advance` on the public side, and the private state updated by
`next` from the old state, the draws and the transcript. -/
def finish (extend : Pref → Transcript ι B → P') (next : σ → (ι → B) × B → Transcript ι B → σ')
    (p : Pref) (s : σ) (x : Result (Abort ι B E) (Transcript ι B) × ((ι → B) × B)) :
    Result (Pref × Abort ι B E) (P' × σ') :=
  match x.1 with
  | .done t => .done (extend p t, next s x.2 t)
  | .abort e => .abort (p, e)

/-- The public part of `finish` is `advance`. -/
theorem map_fst_finish (extend : Pref → Transcript ι B → P')
    (next : σ → (ι → B) × B → Transcript ι B → σ') (p : Pref) (s : σ)
    (x : Result (Abort ι B E) (Transcript ι B) × ((ι → B) × B)) :
    (finish extend next p s x).map Prod.fst = advance extend p x.1 := by
  obtain ⟨out, pad⟩ := x
  cases out <;> rfl

variable [Fintype ι] [Field B] [CharP B 2] [Fintype B] [DecidableEq B] [DecidableEq ι] {n : ℕ}

/-- Trace packing as a real stage. The private state `s` gives the clear words `Z p s`. After a
completed run the private state is `next s pad t`, which may record the seeds and the blind. -/
noncomputable def stage (n : ℕ) (chalδ : Pref → (ι → B) → PMF (Result E (ι → B)))
    (chalη : Pref → (ι → B) → (ι → B) → B → PMF (Result E B))
    (extend : Pref → Transcript ι B → P') (Z : Pref → σ → ι → B)
    (next : σ → (ι → B) × B → Transcript ι B → σ') :
    Stage Pref σ (Pref × Abort ι B E) P' σ' :=
  fun p s => (real n chalδ chalη (Z p s) p).map (finish extend next p s)

/-- The law of the simulated stage: `simLaw` followed by the public step `advance`. -/
noncomputable def simStageLaw (chalδ : Pref → (ι → B) → PMF (Result E (ι → B)))
    (chalη : Pref → (ι → B) → (ι → B) → B → PMF (Result E B))
    (extend : Pref → Transcript ι B → P') : SimLaw Pref (Pref × Abort ι B E) P' :=
  fun p => (simLaw chalδ chalη p).map (advance extend p)

omit [CharP B 2] in
/-- Every completed outcome of the real stage comes from some draws and some answers of the
verifier: the transcript is `honest`, and the two next states are `extend` and `next` of it. -/
theorem exists_of_done_mem_support_stage {chalδ : Pref → (ι → B) → PMF (Result E (ι → B))}
    {chalη : Pref → (ι → B) → (ι → B) → B → PMF (Result E B)}
    {extend : Pref → Transcript ι B → P'} {Z : Pref → σ → ι → B}
    {next : σ → (ι → B) × B → Transcript ι B → σ'} {p : Pref} {s : σ} {p' : P'} {s' : σ'}
    (h : .done (p', s') ∈ (stage n chalδ chalη extend Z next p s).support) :
    ∃ (pad : (ι → B) × B) (delta : ι → B) (eta : B),
      p' = extend p (honest (Z p s) pad delta eta) ∧
        s' = next s pad (honest (Z p s) pad delta eta) := by
  rw [stage, PMF.mem_support_map_iff] at h
  obtain ⟨⟨out, pad⟩, hmem, hfin⟩ := h
  cases out with
  | abort e => simp [finish] at hfin
  | done t =>
    obtain ⟨hvalues, hblinded⟩ := eq_of_done_mem_support_real hmem
    obtain ⟨values, delta, blinded, eta⟩ := t
    obtain rfl : values = announce (Z p s) pad.1 := hvalues
    obtain rfl : blinded = respond pad delta := hblinded
    simp only [finish, Result.done.injEq, Prod.mk.injEq] at hfin
    exact ⟨pad, delta, eta, hfin.1.symm, hfin.2.symm⟩

/-- **Trace packing is a simulated stage.** If the incoming invariant gives every clear word
trace zero (`hZ`), the view of `stage` has the law `simStageLaw`. The outgoing invariant is
arbitrary, provided every honest transcript takes `Inv` to `Inv'` (`hstep`). -/
theorem stage_hvzk (hn : Fintype.card B = 2 ^ n) (chalδ : Pref → (ι → B) → PMF (Result E (ι → B)))
    (chalη : Pref → (ι → B) → (ι → B) → B → PMF (Result E B))
    (extend : Pref → Transcript ι B → P') (Z : Pref → σ → ι → B)
    (next : σ → (ι → B) × B → Transcript ι B → σ') {Inv : Pref → σ → Prop}
    {Inv' : P' → σ' → Prop} (hZ : ∀ p s, Inv p s → ∀ i, tr n (Z p s i) = 0)
    (hstep : ∀ p s, Inv p s → ∀ (pad : (ι → B) × B) (delta : ι → B) (eta : B),
      Inv' (extend p (honest (Z p s) pad delta eta))
        (next s pad (honest (Z p s) pad delta eta))) :
    StageHVZK Inv (stage n chalδ chalη extend Z next) (simStageLaw chalδ chalη extend) Inv' where
  view_eq p s hp := by
    rw [Stage.view, stage, PMF.map_comp, simStageLaw,
      ← trace_view_hvzk_capstone hn chalδ chalη (hZ p s hp) p, realView, PMF.map_comp]
    exact congrArg (fun f => PMF.map f _) (funext fun x => map_fst_finish extend next p s x)
  inv p s hp p' s' hmem := by
    obtain ⟨pad, delta, eta, rfl, rfl⟩ := exists_of_done_mem_support_stage hmem
    exact hstep p s hp pad delta eta

end Stage

/-! ## A verifier with two tapes of coins -/

section PublicCoin

/-- The simulated run after the verifier's first answer `res`, for the uniform word `a` and the
verifier's second tape `b`. -/
def settle (scalar : Pref → (ι → B) → (ι → B) → B → V₂ → Result E B) (pre : Pref)
    (values : ι → B) (a : B) (b : V₂) : Result E (ι → B) → Result (Abort ι B E) (Transcript ι B)
  | .done delta => close values delta a (scalar pre values delta a b)
  | .abort e => .abort (.weights values e)

/-- The simulator of the stage as a function on explicit coins, for a verifier that computes the
batch weights as `weights pre values v₁` and the scalar as `scalar pre values delta a v₂` from
two tapes. The coins are seeds, a word of the field, and the two tapes. The simulator sends the
masks of the seeds and then the word. -/
def simulate [CommRing B] (weights : Pref → (ι → B) → V₁ → Result E (ι → B))
    (scalar : Pref → (ι → B) → (ι → B) → B → V₂ → Result E B) (pre : Pref)
    (coins : ((ι → B) × B) × (V₁ × V₂)) : Result (Abort ι B E) (Transcript ι B) :=
  settle scalar pre (fun i => hilbert (coins.1.1 i)) coins.1.2 coins.2.2
    (weights pre (fun i => hilbert (coins.1.1 i)) coins.2.1)

/-- The first kernel of a verifier that draws a tape with law `v₁` and computes the batch weights
or an abort from it. -/
noncomputable def weightsKernel (v₁ : PMF V₁) (weights : Pref → (ι → B) → V₁ → Result E (ι → B)) :
    Pref → (ι → B) → PMF (Result E (ι → B)) :=
  fun pre values => v₁.map (weights pre values)

/-- The second kernel of a verifier that draws a tape with law `v₂` and computes the scalar or an
abort from it. -/
noncomputable def scalarKernel (v₂ : PMF V₂)
    (scalar : Pref → (ι → B) → (ι → B) → B → V₂ → Result E B) :
    Pref → (ι → B) → (ι → B) → B → PMF (Result E B) :=
  fun pre values delta a => v₂.map (scalar pre values delta a)

/-- The simulated stage on explicit coins: `simulate` followed by the public step `advance`. -/
def simStage [CommRing B] (weights : Pref → (ι → B) → V₁ → Result E (ι → B))
    (scalar : Pref → (ι → B) → (ι → B) → B → V₂ → Result E B)
    (extend : Pref → Transcript ι B → P') :
    SimStage Pref (((ι → B) × B) × (V₁ × V₂)) (Pref × Abort ι B E) P' :=
  fun p coins => advance extend p (simulate weights scalar p coins)

variable [Fintype ι] [Field B] [CharP B 2] [Fintype B] [DecidableEq B] [DecidableEq ι] {n : ℕ}

omit [CharP B 2] [DecidableEq B] in
/-- For a verifier with two tapes, `simLaw` is the law of `simulate` on uniform seeds, a uniform
word and two independent tapes. -/
theorem simLaw_publicCoin (v₁ : PMF V₁) (v₂ : PMF V₂)
    (weights : Pref → (ι → B) → V₁ → Result E (ι → B))
    (scalar : Pref → (ι → B) → (ι → B) → B → V₂ → Result E B) (pre : Pref) :
    simLaw (weightsKernel v₁ weights) (scalarKernel v₂ scalar) pre =
      (prodLaw (uniform ((ι → B) × B)) (prodLaw v₁ v₂)).map (simulate weights scalar pre) := by
  -- After the first answer the second tape decides the rest. On an abort it is not read.
  have hsettle : ∀ (values : ι → B) (a : B) (res : Result E (ι → B)),
      afterWeights (scalarKernel v₂ scalar) pre values (fun _ => a) res =
        v₂.map fun b => settle scalar pre values a b res := by
    intro values a res
    cases res with
    | done delta => exact PMF.map_comp _ _ _
    | abort e => exact (PMF.map_const _ _).symm
  simp only [simLaw, converse, weightsKernel, PMF.bind_map, prodLaw_map, Function.comp_def,
    hsettle]
  rfl

omit [CharP B 2] [DecidableEq B] in
/-- For a verifier with two tapes, `simStageLaw` is the law of the function `simStage`. -/
theorem simStage_law (v₁ : PMF V₁) (v₂ : PMF V₂)
    (weights : Pref → (ι → B) → V₁ → Result E (ι → B))
    (scalar : Pref → (ι → B) → (ι → B) → B → V₂ → Result E B)
    (extend : Pref → Transcript ι B → P') :
    (simStage weights scalar extend).law (prodLaw (uniform ((ι → B) × B)) (prodLaw v₁ v₂)) =
      simStageLaw (weightsKernel v₁ weights) (scalarKernel v₂ scalar) extend := by
  funext p
  rw [simStageLaw, simLaw_publicCoin, PMF.map_comp]
  rfl

end PublicCoin

/-! ## The packed claim

The verifier ends the stage with one target, `packedTarget`. For an honest transcript the target
is a linear form in the clear words, the seeds, the blind and the square of the blind. The squares
of the seeds cancel, because `A ^ 2` contains each of them once more. -/

section Packed

variable [Fintype ι]

/-- The private words that the stage adds to the state: the seeds, the blind, and the square of
the blind. The Rust commits to all of them before the proof starts, the square as a computed
word. -/
structure Pads (ι B : Type*) where
  /-- The seed of each index. -/
  seeds : ι → B
  /-- The blind of the combination. -/
  blind : B
  /-- The last committed word. An honest prover stores the square of the blind here. -/
  blindSq : B

/-- The private words as one tuple: the seeds, then the blind, then its square. This is the
order of the last `|ι| + 2` words of the committed vector. -/
def Pads.words (m : Pads ι B) : ι ⊕ Fin 2 → B :=
  Sum.elim m.seeds ![m.blind, m.blindSq]

/-- The weights of the packed claim on `Pads.words`: `δ i ^ 2 + η * δ i` on seed `i`, then `η`
on the blind and `1` on its square. -/
def padWeights [CommRing B] (t : Transcript ι B) : ι ⊕ Fin 2 → B :=
  Sum.elim (fun i => t.delta i ^ 2 + t.eta * t.delta i) ![t.eta, 1]

/-- The pad part of the packed claim, written out. -/
theorem sum_padWeights_mul_words [CommRing B] (t : Transcript ι B) (m : Pads ι B) :
    ∑ j, padWeights t j * m.words j =
      ∑ i, (t.delta i ^ 2 + t.eta * t.delta i) * m.seeds i + t.eta * m.blind + 1 * m.blindSq := by
  simp [padWeights, Pads.words, Fintype.sum_sum_type, Fin.sum_univ_two, add_assoc]

/-- The verifier's target after the stage, for public offsets `c`:
`∑ δ i ^ 2 * U i + ∑ δ i ^ 2 * c i + A ^ 2 + η * A`. In the Rust `c i` is `rho` times bit `i` of
the incoming target, and the second sum is `rho * batch.at(0, target)`. -/
def packedTarget [CommRing B] (c : ι → B) (t : Transcript ι B) : B :=
  ∑ i, t.delta i ^ 2 * t.values i + ∑ i, t.delta i ^ 2 * c i + t.blinded ^ 2 +
    t.eta * t.blinded

/-- **The packed equation.** For an honest transcript in characteristic two, the target is the
batched clear part plus the pad part. The clear part has `Z i + c i`: in the Rust `Z i` contains
`c i`, and the two copies cancel. -/
theorem packedTarget_honest [CommRing B] [CharP B 2] (c Z : ι → B) (pad : (ι → B) × B)
    (delta : ι → B) (eta : B) :
    packedTarget c (honest Z pad delta eta) =
      ∑ i, delta i ^ 2 * (Z i + c i) +
        (∑ i, (delta i ^ 2 + eta * delta i) * pad.1 i + eta * pad.2 + 1 * pad.2 ^ 2) := by
  -- Squaring the response squares each term, since the characteristic is two.
  have hblinded : (honest Z pad delta eta).blinded ^ 2 =
      pad.2 ^ 2 + ∑ i, (pad.1 i * delta i) ^ 2 := by
    rw [honest, respond, CharTwo.add_sq, CharTwo.sum_sq]
  -- Index by index, the two copies of `δ i ^ 2 * s i ^ 2` cancel.
  have hterm : ∀ i, delta i ^ 2 * (Z i + hilbert (pad.1 i)) + delta i ^ 2 * c i +
      (pad.1 i * delta i) ^ 2 + eta * (pad.1 i * delta i) =
        delta i ^ 2 * (Z i + c i) + (delta i ^ 2 + eta * delta i) * pad.1 i := fun i => by
    simp only [hilbert]
    linear_combination (delta i ^ 2 * pad.1 i ^ 2) * (CharTwo.two_eq_zero (R := B))
  calc packedTarget c (honest Z pad delta eta)
      = ∑ i, (delta i ^ 2 * (Z i + hilbert (pad.1 i)) + delta i ^ 2 * c i +
          (pad.1 i * delta i) ^ 2 + eta * (pad.1 i * delta i)) + eta * pad.2 + pad.2 ^ 2 := by
        rw [packedTarget, hblinded]
        simp only [honest, announce, respond, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
        ring
    _ = ∑ i, (delta i ^ 2 * (Z i + c i) + (delta i ^ 2 + eta * delta i) * pad.1 i) +
          eta * pad.2 + pad.2 ^ 2 := by
        rw [Finset.sum_congr rfl fun i _ => hterm i]
    _ = _ := by
        rw [Finset.sum_add_distrib]
        ring

/-- The outgoing invariant. The public state is the earlier public state with the transcript,
and the private state is the earlier private state with the pads. The first message is the clear
words masked by the seeds, the second message is the blinded combination of the seeds, and the
last pad is the square of the blind. -/
def Opened [CommRing B] (Z : Pref → σ → ι → B) (x : Pref × Transcript ι B) (y : σ × Pads ι B) :
    Prop :=
  x.2.values = announce (Z x.1 y.1) y.2.seeds ∧
    x.2.blinded = respond (y.2.seeds, y.2.blind) x.2.delta ∧ y.2.blindSq = y.2.blind ^ 2

/-- **The packed claim from the outgoing invariant.** The verifier's target is the batched clear
part plus one linear form in the pads, with the weights `padWeights`. -/
theorem Opened.packedTarget_eq [CommRing B] [CharP B 2] {Z : Pref → σ → ι → B}
    {x : Pref × Transcript ι B} {y : σ × Pads ι B} (h : Opened Z x y) (c : ι → B) :
    packedTarget c x.2 =
      ∑ i, x.2.delta i ^ 2 * (Z x.1 y.1 i + c i) + ∑ j, padWeights x.2 j * y.2.words j := by
  obtain ⟨p, t⟩ := x
  obtain ⟨s, m⟩ := y
  obtain ⟨hvalues, hblinded, hsq⟩ := h
  have ht : t = honest (Z p s) (m.seeds, m.blind) t.delta t.eta :=
    Transcript.ext hvalues rfl hblinded rfl
  have h := packedTarget_honest c (Z p s) (m.seeds, m.blind) t.delta t.eta
  rw [← ht] at h
  rw [sum_padWeights_mul_words, hsq]
  exact h

end Packed

/-! ## The packed equation of `reduce`

This section expands the clear words as `trace_packing.rs::reduce` computes them and derives the
weights that the verifier returns. The field is seen through its coordinates: `coord x i` is bit
`i` of the word `x`, as `0` or `1` in the field. No property of `coord` is used, so the section is
a statement about the formulas in the Rust and not about the basis. -/

section Reduce

variable {κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ] [CommRing B]

/-- A binary linear form with coefficients `c`, at the word `x`: the sum of `c i` over the set
bits of `x`. This is `BitLinearMap::at`. -/
def bitLinear (coord : B → ι → B) (c : ι → B) (x : B) : B :=
  ∑ i, coord x i * c i

/-- The tensor slices of the witness words `w` for the word weights `wordWeight`: slice `a` is the
sum of the words whose weight has bit `a` set. This is `tensor_slices`. They stay private. -/
def slices (coord : B → ι → B) (wordWeight w : κ → B) (a : ι) : B :=
  ∑ j, coord (wordWeight j) a * w j

/-- The witness part of clear word `i`, from the slices. The Rust adds `dual k * slice a` to
every position `i` that is a set bit of `basis a * lane k`. -/
def witnessPart (coord : B → ι → B) (basis dual lane slice : ι → B) (i : ι) : B :=
  ∑ a, ∑ k, coord (basis a * lane k) i * (dual k * slice a)

/-- Clear word `i` of the Rust prover, which is its value `i` without the mask of the seed: the
sumcheck-mask term, `rho` on a set bit of the incoming target, and the witness part. -/
def clearWord (coord : B → ι → B) (basis dual lane : ι → B) (rho target maskEval : B)
    (slice : ι → B) (i : ι) : B :=
  dual i * maskEval + rho * coord target i + witnessPart coord basis dual lane slice i

/-- The coefficients `packed_map` of the verifier, for the squared batch weights `gamma`. -/
def packedMap (coord : B → ι → B) (basis dual lane gamma : ι → B) (a : ι) : B :=
  ∑ k, dual k * bitLinear coord gamma (basis a * lane k)

/-- The target that `reduce` returns:
`dot(gamma, values) + rho * batch.at(0, target) + a * a + eta * a`. -/
def reduceTarget (coord : B → ι → B) (rho target : B) (t : Transcript ι B) : B :=
  ∑ i, t.delta i ^ 2 * t.values i + rho * bitLinear coord (fun i => t.delta i ^ 2) target +
    t.blinded * t.blinded + t.eta * t.blinded

/-- The weights that `reduce` returns, in the order of the committed vector: witness words,
sumcheck masks, seeds, the blind and its square. -/
def reduceWeights (coord : B → ι → B) (basis dual lane : ι → B) (wordWeight : κ → B)
    (maskWeight : μ → B) (t : Transcript ι B) : κ ⊕ μ ⊕ ι ⊕ Fin 2 → B :=
  Sum.elim
    (fun j => bitLinear coord (packedMap coord basis dual lane fun i => t.delta i ^ 2)
      (wordWeight j))
    (Sum.elim (fun m => maskWeight m * ∑ i, dual i * t.delta i ^ 2) (padWeights t))

/-- The committed vector that the packed claim is about: witness words, sumcheck masks, then the
pads. -/
def committed (w : κ → B) (mask : μ → B) (m : Pads ι B) : κ ⊕ μ ⊕ ι ⊕ Fin 2 → B :=
  Sum.elim w (Sum.elim mask m.words)

/-- The target of `reduce` is `packedTarget` with the offsets `rho * coord target i`. -/
theorem reduceTarget_eq_packedTarget (coord : B → ι → B) (rho target : B) (t : Transcript ι B) :
    reduceTarget coord rho target t = packedTarget (fun i => rho * coord target i) t := by
  simp only [reduceTarget, packedTarget, bitLinear, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun i _ => (by ring :
    rho * (coord target i * t.delta i ^ 2) = t.delta i ^ 2 * (rho * coord target i))]
  ring

/-- **The witness part becomes a linear form in the witness words.** Batched with weights
`gamma`, the witness parts of the clear words give the weight
`bitLinear (packedMap gamma) (wordWeight j)` on word `j`. The proof only reorders a fourfold
sum. -/
theorem sum_mul_witnessPart (coord : B → ι → B) (basis dual lane gamma : ι → B)
    (wordWeight w : κ → B) :
    ∑ i, gamma i * witnessPart coord basis dual lane (slices coord wordWeight w) i =
      ∑ j, bitLinear coord (packedMap coord basis dual lane gamma) (wordWeight j) * w j := by
  have hcomm : ∀ G : ι → ι → ι → κ → B,
      ∑ i, ∑ a, ∑ k, ∑ j, G i a k j = ∑ j, ∑ a, ∑ k, ∑ i, G i a k j := fun G =>
    calc ∑ i, ∑ a, ∑ k, ∑ j, G i a k j
        = ∑ a, ∑ i, ∑ k, ∑ j, G i a k j := Finset.sum_comm
      _ = ∑ a, ∑ k, ∑ i, ∑ j, G i a k j := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a, ∑ k, ∑ j, ∑ i, G i a k j :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a, ∑ j, ∑ k, ∑ i, G i a k j := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ j, ∑ a, ∑ k, ∑ i, G i a k j := Finset.sum_comm
  simp only [witnessPart, slices, bitLinear, packedMap, Finset.mul_sum, Finset.sum_mul]
  refine (hcomm _).trans ?_
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **The packed claim of `reduce`.** Let the transcript be honest for the clear words that the
Rust prover computes from the witness words `w`, the sumcheck masks `mask` and the incoming
`target`, with seeds, blind and its square in `m`. Then the weights that `reduce` returns, applied
to the committed vector, give the target that `reduce` returns. This is a completeness identity for
the packed reduction, not a zero-knowledge statement. -/
theorem reduce_packed_capstone [CharP B 2] (coord : B → ι → B) (basis dual lane : ι → B)
    (rho target : B) (wordWeight w : κ → B) (maskWeight mask : μ → B) {t : Transcript ι B}
    {m : Pads ι B}
    (hvalues : t.values = announce (clearWord coord basis dual lane rho target
      (∑ k, mask k * maskWeight k) (slices coord wordWeight w)) m.seeds)
    (hblinded : t.blinded = respond (m.seeds, m.blind) t.delta)
    (hsq : m.blindSq = m.blind ^ 2) :
    ∑ j, reduceWeights coord basis dual lane wordWeight maskWeight t j * committed w mask m j =
      reduceTarget coord rho target t := by
  have hopened : Opened (fun (_ : Unit) (_ : Unit) => clearWord coord basis dual lane rho target
      (∑ k, mask k * maskWeight k) (slices coord wordWeight w)) ((), t) ((), m) :=
    ⟨hvalues, hblinded, hsq⟩
  -- The offset `rho * coord target i` occurs in the clear word and in the target, and cancels.
  have hclear : ∀ i, t.delta i ^ 2 * (clearWord coord basis dual lane rho target
      (∑ k, mask k * maskWeight k) (slices coord wordWeight w) i + rho * coord target i) =
        (dual i * t.delta i ^ 2) * (∑ k, mask k * maskWeight k) +
          t.delta i ^ 2 * witnessPart coord basis dual lane (slices coord wordWeight w) i :=
    fun i => by
      simp only [clearWord]
      linear_combination (t.delta i ^ 2 * rho * coord target i) * (CharTwo.two_eq_zero (R := B))
  rw [reduceTarget_eq_packedTarget, hopened.packedTarget_eq,
    Finset.sum_congr rfl fun i _ => hclear i, Finset.sum_add_distrib, sum_mul_witnessPart,
    ← Finset.sum_mul]
  simp only [reduceWeights, committed, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Finset.mul_sum, Finset.sum_mul]
  have hmask : ∀ k, ∑ i, dual i * t.delta i ^ 2 * (mask k * maskWeight k) =
      ∑ i, maskWeight k * (dual i * t.delta i ^ 2) * mask k := fun k =>
    Finset.sum_congr rfl fun i _ => by ring
  rw [Finset.sum_congr rfl fun k _ => hmask k]
  ring

end Reduce

end PQZcash.Hinoki.ZK.Trace
