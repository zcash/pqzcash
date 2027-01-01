module

public import PQZcash.Hinoki.Complete.PallasStage

@[expose] public section

/-!
# How many bytes the honest prover of the masked Pallas reduction writes

The key fixes the length of the proof's Pallas stream (`Key.proofShape?`):
`PallasLayout.proofLength` of the relation's layout, which is 32 bytes for each message, each
operand of a product, and each value of the checks of the products, and 8 bytes for the nonce of
each round of the gate sumcheck and two more. This file counts what the honest prover of the third
stage (`honestPallasReduction`) writes when it accepts, and shows that it is that number
(`length_honestPallasReduction`).

The count of a step is kept with the counters of the exchange that the verifier also keeps (the
messages and the products sent), so that the end of the exchange, which refuses unless every
message and every product has been sent, fixes the total: `PWrites L p dm dp c R` says that the
step, from a state of the layout `L`, accepts with a result that has the property `R`, `dm` more
messages, `dp` more products and `c` more bytes.
-/

namespace PQZcash.Hinoki.Complete
open CompPoly CompPoly.Bytes CompElliptic.Fields.Pasta
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Pallas
open PQZcash.Hinoki.Step (refuse)
local notation "Fp" => PallasBaseField

/-- **A step of the Pallas exchange writes `c` bytes** and sends `dm` messages and `dp` products,
from every state of the layout `L`, when it accepts, with a result that has the property `R`. -/
def PWrites {α : Type} (O : blake3.Tables) (L : PallasLayout) (p : Pallas.Step α)
    (dm dp c : ℕ) (R : α → Prop) : Prop :=
  ∀ e : Exchange, e.layout = L → Ensures O p e fun a e' =>
    R a ∧ e'.layout = L ∧ e'.messages = e.messages + dm ∧ e'.products = e.products + dp
      ∧ e'.bytes.length = e.bytes.length + c

namespace PWrites

variable {α β : Type} {O : blake3.Tables} {L : PallasLayout}

/-- A value that is returned writes nothing. -/
theorem pure {R : α → Prop} (a : α) (h : R a) : PWrites O L (Pure.pure a) 0 0 0 R :=
  fun _ he => Ensures.pure a ⟨h, he, rfl, rfl, rfl⟩

/-- A refusal accepts nothing. -/
theorem refuse {R : α → Prop} (dm dp c : ℕ) : PWrites O L (refuse : Pallas.Step α) dm dp c R :=
  fun _ _ => Ensures.refuse

/-- **Two steps in sequence** add their counts. -/
theorem bind {p : Pallas.Step α} {q : α → Pallas.Step β} {R : β → Prop} {dm dp c dm' dp' c' : ℕ}
    (hp : PWrites O L p dm dp c fun _ => True) (hq : ∀ a, PWrites O L (q a) dm' dp' c' R) :
    PWrites O L (p >>= q) (dm + dm') (dp + dp') (c + c') R := by
  intro e he
  refine Ensures.bind (hp e he) fun a e1 ⟨_, hl1, hm1, hp1, hc1⟩ =>
    (hq a e1 hl1).mono fun b e2 ⟨hR, hl2, hm2, hp2, hc2⟩ => ⟨hR, hl2, ?_, ?_, ?_⟩
  · rw [hm2, hm1, Nat.add_assoc]
  · rw [hp2, hp1, Nat.add_assoc]
  · rw [hc2, hc1, Nat.add_assoc]

/-- Counts that are equal. -/
theorem of_eq {p : Pallas.Step α} {R : α → Prop} {dm dp c dm' dp' c' : ℕ}
    (h : PWrites O L p dm dp c R) (hm : dm = dm') (hp : dp = dp') (hc : c = c') :
    PWrites O L p dm' dp' c' R := by
  subst hm hp hc
  exact h

/-- A weaker property of the result. -/
theorem mono {p : Pallas.Step α} {R R' : α → Prop} {dm dp c : ℕ} (h : PWrites O L p dm dp c R)
    (himp : ∀ a, R a → R' a) : PWrites O L p dm dp c R' :=
  fun e he => (h e he).mono fun a _ ⟨hR, rest⟩ => ⟨himp a hR, rest⟩

/-- A choice between two steps with the same counts. -/
theorem ite {c : Prop} [Decidable c] {p p' : Pallas.Step α} {R : α → Prop} {dm dp n : ℕ}
    (hp : PWrites O L p dm dp n R) (hp' : PWrites O L p' dm dp n R) :
    PWrites O L (if c then p else p') dm dp n R := by
  split
  · exact hp
  · exact hp'

/-- **A loop over a list** adds the counts of its turns, if each turn yields. -/
theorem forIn {γ : Type} (f : γ → β → Pallas.Step (ForInStep β)) (fm fp fc : γ → ℕ)
    (hstep : ∀ x b, PWrites O L (f x b) (fm x) (fp x) (fc x) fun r => ∃ b', r = .yield b')
    (l : List γ) (init : β) :
    PWrites O L (ForIn.forIn l init f) (l.map fm).sum (l.map fp).sum (l.map fc).sum
      fun _ => True := by
  induction l generalizing init with
  | nil => exact pure init trivial
  | cons x l ih =>
    rw [List.forIn_cons]
    intro e he
    refine Ensures.bind (hstep x init e he) fun r e1 ⟨⟨b', hr⟩, hl1, hm1, hp1, hc1⟩ => ?_
    subst hr
    refine (ih b' e1 hl1).mono fun _ e2 ⟨_, hl2, hm2, hp2, hc2⟩ => ⟨trivial, hl2, ?_, ?_, ?_⟩
    · simp only [List.map_cons, List.sum_cons]
      rw [hm2, hm1]
      ring
    · simp only [List.map_cons, List.sum_cons]
      rw [hp2, hp1]
      ring
    · simp only [List.map_cons, List.sum_cons]
      rw [hc2, hc1]
      ring

/-- **A loop over a range of numbers** adds the counts of its turns, if each turn yields. -/
theorem forIn_range (m n : ℕ) (f : ℕ → β → Pallas.Step (ForInStep β)) (fm fp fc : ℕ → ℕ)
    (hstep : ∀ x b, PWrites O L (f x b) (fm x) (fp x) (fc x) fun r => ∃ b', r = .yield b')
    (init : β) :
    PWrites O L (ForIn.forIn [m:n] init f) ((List.range' m (n - m)).map fm).sum
      ((List.range' m (n - m)).map fp).sum ((List.range' m (n - m)).map fc).sum fun _ => True := by
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.add_sub_cancel, Nat.div_one]
  exact forIn f fm fp fc hstep _ init

/-- **A step that reads the state** writes what comes after writes, from each state of the
layout. -/
theorem get_bind {q : Exchange → Pallas.Step α} {R : α → Prop} {dm dp c : ℕ}
    (h : ∀ s : Exchange, s.layout = L → PWrites O L (q s) dm dp c R) :
    PWrites O L (get >>= q) dm dp c R :=
  fun e he => Ensures.get_bind (h e he e he)

/-- A loop whose turns write nothing writes nothing. -/
theorem forIn_zero {γ : Type} (f : γ → β → Pallas.Step (ForInStep β))
    (hstep : ∀ x b, PWrites O L (f x b) 0 0 0 fun r => ∃ b', r = .yield b') (l : List γ)
    (init : β) : PWrites O L (ForIn.forIn l init f) 0 0 0 fun _ => True :=
  (forIn f (fun _ => 0) (fun _ => 0) (fun _ => 0) hstep l init).of_eq (by simp) (by simp)
    (by simp)

end PWrites

/-- The bytes that a product writes: its two operands, and their sacrifice if the products are not
checked in a batch. -/
def mulBytes (L : PallasLayout) : ℕ := 64 + if L.batched then 0 else 64

/-- **Sending a field element writes 32 bytes.** -/
theorem pwrites_read (O : blake3.Tables) (L : PallasLayout) (x : Fp) :
    PWrites O L (honestRead x) 0 0 32 fun _ => True := fun e he =>
  Ensures.of_ok (result_honestRead O x e)
    ⟨trivial, he, rfl, rfl, by simp [Verifier.length_cellBytes]⟩

/-- **Sending a masked message writes 32 bytes.** -/
theorem pwrites_maskAt (O : blake3.Tables) (L : PallasLayout) (x : Fp) (index : ℕ) :
    PWrites O L (honestMaskAt x index) 0 0 32 fun _ => True := fun e he =>
  Ensures.of_ok (result_honestMaskAt O x index e)
    ⟨trivial, he, rfl, rfl, by simp [Verifier.length_cellBytes]⟩

/-- **A message of the gate sumcheck writes 32 bytes** and is one more message. -/
theorem pwrites_message (O : blake3.Tables) (L : PallasLayout) (pads : ℕ → Fp) (value : Fp) :
    PWrites O L (honestMessage pads value) 1 0 32 fun _ => True := by
  intro e he
  by_cases hfull : e.messages = e.layout.messages
  · intro a e' hp
    rw [result_honestMessage_of_eq O pads value e hfull] at hp
    exact absurd hp (by simp)
  · exact Ensures.of_ok (result_honestMessage O pads value e hfull)
      ⟨trivial, he, rfl, rfl, by simp [Verifier.length_cellBytes]⟩

/-- A challenge writes nothing. -/
theorem pwrites_challenge (O : blake3.Tables) (L : PallasLayout) :
    PWrites O L Pallas.challenge 0 0 0 fun _ => True := fun e he =>
  Ensures.of_ok (challenge_complete O e) ⟨trivial, he, rfl, rfl, rfl⟩

/-- **A proof of work writes its nonce of 8 bytes.** -/
theorem pwrites_grind (O : blake3.Tables) (L : PallasLayout) :
    PWrites O L (honestGrind O) 0 0 8 fun _ => True := by
  intro e he
  by_cases hwork : ∃ nonce : List UInt8, nonce.length = 8 ∧ Passes O e.transcript nonce
  · obtain ⟨hlength, -⟩ := Classical.choose_spec hwork
    refine Ensures.of_ok ((result_honestGrind O e hwork).trans (challenge_complete O _))
      ⟨trivial, he, rfl, rfl, ?_⟩
    simp only [List.length_append]
    rw [honestNonce, hlength]
  · intro a e' hp
    rw [result_honestGrind_of_noNonce O e hwork] at hp
    exact absurd hp (by simp)

/-- A form that is added writes nothing. -/
theorem pwrites_constrain (O : blake3.Tables) (L : PallasLayout) (value : Affine) :
    PWrites O L (Pallas.constrain value) 0 0 0 fun _ => True := fun e he =>
  Ensures.of_ok (e' := { e with checks := e.checks.push value })
    (by rw [Pallas.constrain, result_modify]) ⟨trivial, he, rfl, rfl, rfl⟩

/-- **The two operands of a product write 64 bytes.** -/
theorem pwrites_maskedProduct (O : blake3.Tables) (L : PallasLayout) (pads : ℕ → Fp)
    (left right : Affine) (start : ℕ) :
    PWrites O L (honestMaskedProduct pads left right start) 0 0 64 fun _ => True := fun e he =>
  Ensures.of_ok (result_honestMaskedProduct O pads left right start e)
    ⟨trivial, he, rfl, rfl, by simp [Verifier.length_cellBytes]⟩

/-- **A sacrifice writes its two values, 64 bytes.** -/
theorem pwrites_sacrifice (O : blake3.Tables) (L : PallasLayout) (pads : ℕ → Fp) (start : ℕ) :
    PWrites O L (honestSacrifice pads start) 0 0 64 fun _ => True := by
  intro e he
  by_cases hzero : challengeOf ((e.transcript.sample 64).runTables O).1 = 0
  · intro a e' hp
    rw [result_honestSacrifice_of_zero O pads start e hzero] at hp
    exact absurd hp (by simp)
  · exact Ensures.of_ok (result_honestSacrifice O pads start e hzero)
      ⟨trivial, he, rfl, rfl, by simp [Verifier.length_cellBytes]⟩

/-- **A product writes `mulBytes` bytes** and is one more product. -/
theorem pwrites_mul (O : blake3.Tables) (L : PallasLayout) (pads : ℕ → Fp) (left right : Affine) :
    PWrites O L (honestMul pads left right) 0 1 (mulBytes L) fun _ => True := by
  intro e he a e' hp
  unfold honestMul at hp
  rw [Step.result_bind, Step.result_get] at hp
  dsimp only at hp
  by_cases hfull : e.products = e.layout.products
  · simp only [hfull, ↓reduceIte] at hp
    rw [Step.result_bind, Step.result_refuse] at hp
    exact absurd hp (by simp)
  · simp only [hfull, ↓reduceIte] at hp
    rw [Step.result_bind, result_set] at hp
    dsimp only at hp
    rw [Step.result_bind, result_honestMaskedProduct] at hp
    dsimp only at hp
    rw [he] at hp
    cases hb : L.batched
    · simp only [hb, Bool.not_false, ↓reduceIte] at hp
      obtain ⟨u, s, hs, hp⟩ := Step.of_result_bind hp
      rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at hp
      obtain ⟨-, rfl⟩ := hp
      obtain ⟨-, hl, hm, hpr, hc⟩ := pwrites_sacrifice O L pads _ _ rfl u s hs
      refine ⟨trivial, hl, hm, hpr, ?_⟩
      rw [hc]
      simp [mulBytes, hb, Verifier.length_cellBytes]
    · simp only [hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
      rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at hp
      obtain ⟨-, rfl⟩ := hp
      refine ⟨trivial, rfl, rfl, rfl, ?_⟩
      simp [mulBytes, hb, Verifier.length_cellBytes]


/-- A sum of a constant over a range of numbers. -/
theorem sum_range'_const (a n k : ℕ) : ((List.range' a n).map fun _ => k).sum = n * k := by
  simp [List.map_const', List.sum_replicate]


/-- **The gate sumcheck writes its messages, a nonce for each round, and its products**: a
message for each coefficient of each round and for each factor of each group, a product for each
factor of a group but its first, and 8 bytes for the nonce of each round. -/
theorem pwrites_gateRounds (O : blake3.Tables) (L : PallasLayout) (r : Relation) (pads : ℕ → Fp)
    (poly : List Fp → Polynomial Fp) (values : List Fp → List Fp) (claim : Affine) :
    PWrites O L (honestGateRounds O r pads poly values claim)
      (r.gateRounds * r.gateDegree + (r.gateDegrees.map fun d => 1 + (d - 1)).sum)
      (r.gateDegrees.map fun d => d - 1).sum
      (r.gateRounds * (r.gateDegree * 32 + 8)
        + (r.gateDegrees.map fun d => 32 + (d - 1) * (32 + mulBytes L)).sum)
      fun _ => True := by
  unfold honestGateRounds
  dsimp only
  apply PWrites.of_eq
  · apply PWrites.bind
    · apply PWrites.forIn_range 0 r.gateRounds _ (fun _ => r.gateDegree) (fun _ => 0)
        (fun _ => r.gateDegree * 32 + 8)
      intro x b
      apply PWrites.of_eq
      · apply PWrites.bind
        · apply PWrites.forIn_range 0 r.gateDegree _ (fun _ => 1) (fun _ => 0) (fun _ => 32)
          intro k m
          apply PWrites.of_eq
          · apply PWrites.bind (pwrites_message O L pads _)
            intro _
            exact PWrites.pure _ ⟨_, rfl⟩
          all_goals rfl
        · intro masked
          apply PWrites.bind (pwrites_grind O L)
          intro coordinate
          apply PWrites.bind
          · apply PWrites.forIn_zero
            intro _ _
            exact PWrites.pure _ ⟨_, rfl⟩
          · intro _
            exact PWrites.pure _ ⟨_, rfl⟩
      all_goals simp
    · intro b
      apply PWrites.bind
      · apply PWrites.forIn _ (fun d => 1 + (d - 1)) (fun d => d - 1)
          (fun d => 32 + (d - 1) * (32 + mulBytes L))
        intro degree s
        apply PWrites.of_eq
        · apply PWrites.bind (pwrites_message O L pads _)
          intro product
          apply PWrites.bind
          · apply PWrites.forIn_range 1 degree _ (fun _ => 1) (fun _ => 1)
              (fun _ => 32 + mulBytes L)
            intro _ c
            apply PWrites.of_eq
            · apply PWrites.bind (pwrites_message O L pads _)
              intro factor
              apply PWrites.bind (pwrites_mul O L pads _ _)
              intro _
              exact PWrites.pure _ ⟨_, rfl⟩
            all_goals ring
          · intro c
            exact PWrites.pure _ ⟨_, rfl⟩
        all_goals simp
      · intro s
        apply PWrites.bind (pwrites_constrain O L _)
        intro _
        exact PWrites.pure _ trivial
  all_goals simp


/-- **The check of the products in one batch writes two values for each of its rounds**, and the
two operands of the last product and their sacrifice. -/
theorem pwrites_checkBatchedProducts (O : blake3.Tables) (L : PallasLayout) (pads : ℕ → Fp) :
    PWrites O L (honestCheckBatchedProducts pads) 0 0 (arity L.products * 64 + 128)
      fun _ => True := by
  unfold honestCheckBatchedProducts
  apply PWrites.get_bind
  intro s hs
  rw [hs]
  dsimp only
  apply PWrites.of_eq
  · apply PWrites.bind
    · apply PWrites.forIn_range 0 (arity L.products) _ (fun _ => 0) (fun _ => 0) (fun _ => 0)
      intro _ _
      apply PWrites.of_eq
      · apply PWrites.bind (pwrites_challenge O L)
        intro _
        exact PWrites.pure _ ⟨_, rfl⟩
      all_goals rfl
    · intro mix
      apply PWrites.bind
      · apply PWrites.forIn_range 0 (arity L.products) _ (fun _ => 0) (fun _ => 0) (fun _ => 64)
        intro _ _
        apply PWrites.of_eq
        · apply PWrites.bind (pwrites_maskAt O L _ _)
          intro _
          apply PWrites.bind (pwrites_maskAt O L _ _)
          intro _
          apply PWrites.bind (pwrites_challenge O L)
          intro _
          exact PWrites.pure _ ⟨_, rfl⟩
        all_goals rfl
      · intro b
        apply PWrites.bind (pwrites_maskedProduct O L pads _ _ _)
        intro _
        apply PWrites.bind (pwrites_sacrifice O L pads _)
        intro _
        exact pwrites_constrain O L _
  all_goals simp

/-- **The last challenge writes its nonce.** -/
theorem pwrites_batchChecks (O : blake3.Tables) (L : PallasLayout) (value : Affine) (words : ℕ) :
    PWrites O L (honestBatchChecks O value words) 0 0 8 fun _ => True := by
  unfold honestBatchChecks
  apply PWrites.of_eq
  · apply PWrites.bind (pwrites_grind O L)
    intro eta
    apply PWrites.get_bind (dm := 0) (dp := 0) (c := 0)
    intro s _
    split
    · exact PWrites.pure _ trivial
    · exact PWrites.refuse _ _ _
  all_goals rfl

/-- The bytes of the end of the exchange: the check of the products in one batch, if the layout
has one, and the last nonce. -/
def finishBytes (L : PallasLayout) : ℕ :=
  (if L.batched then arity L.products * 64 + 128 else 0) + 8

/-- **The end of the exchange** writes `finishBytes`, and accepts only when every message and
every product has been sent before it. -/
theorem ensures_finish (O : blake3.Tables) (L : PallasLayout) (pads : ℕ → Fp) (value : Affine)
    (e : Exchange) (he : e.layout = L) :
    Ensures O (honestFinish O pads value) e fun _ e' =>
      e.messages = L.messages ∧ e.products = L.products
        ∧ e'.bytes.length = e.bytes.length + finishBytes L := by
  unfold honestFinish
  refine Ensures.get_bind ?_
  dsimp only
  have hrest : PWrites O L
      (if e.layout.batched = true then honestCheckBatchedProducts pads >>= fun _ =>
          honestBatchChecks O value e.layout.words
        else honestBatchChecks O value e.layout.words) 0 0 (finishBytes L) fun _ => True := by
    rw [he, finishBytes]
    split
    · exact (PWrites.bind (pwrites_checkBatchedProducts O L pads) fun _ =>
        pwrites_batchChecks O L value _).of_eq rfl rfl (by simp_all)
    · exact (pwrites_batchChecks O L value _).of_eq rfl rfl (by simp_all)
  split
  · intro a e' hp
    rw [Step.result_bind, Step.result_refuse] at hp
    exact absurd hp (by simp)
  · rename_i hcond
    rw [he] at hcond
    push Not at hcond
    exact (hrest e he).mono fun _ e' ⟨_, _, _, _, hc⟩ => ⟨hcond.1, hcond.2, hc⟩

/-- **The honest masked reduction writes the layout's Pallas stream** from a state of the layout
that has sent nothing, when it accepts: `PallasLayout.proofLength` more bytes. -/
theorem length_honestReduce (O : blake3.Tables) (pads : ℕ → Fp) (r : Relation) (batch : Batch)
    (poly : List Fp → Polynomial Fp) (values : List Fp → List Fp) (linearValue : Fp)
    (e : Exchange) (hlayout : e.layout = r.pallasLayout) (hmessages : e.messages = 0)
    (hproducts : e.products = 0) {a : Claim × Batch} {e' : Exchange}
    (h : (honestReduce O pads r batch poly values linearValue).result O e = .ok (a, e')) :
    e'.bytes.length = e.bytes.length + r.pallasLayout.proofLength := by
  set L := r.pallasLayout with hL
  unfold honestReduce at h
  obtain ⟨linear, e1, h1, h⟩ := Step.of_result_bind h
  obtain ⟨-, hl1, hm1, hp1, hc1⟩ := pwrites_message O L pads linearValue e hlayout _ _ h1
  obtain ⟨pf, e2, h2, h⟩ := Step.of_result_bind h
  obtain ⟨-, hl2, hm2, hp2, hc2⟩ := pwrites_gateRounds O L r pads poly values _ e1 hl1 _ _ h2
  obtain ⟨eta, e3, h3, h⟩ := Step.of_result_bind h
  obtain ⟨-, hl3, hm3, hp3, hc3⟩ := pwrites_grind O L e2 hl2 _ _ h3
  obtain ⟨claim, e4, h4, h⟩ := Step.of_result_bind h
  obtain ⟨hm4, hp4, hc4⟩ := ensures_finish O L pads _ e3 hl3 _ _ h4
  rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  rw [hc4, hc3, hc2, hc1]
  have hM : L.messages = 1 + (r.gateRounds * r.gateDegree
      + (r.gateDegrees.map fun d => 1 + (d - 1)).sum) := by
    rw [← hm4, hm3, hm2, hm1, hmessages]
    ring
  have hP : L.products = (r.gateDegrees.map fun d => d - 1).sum := by
    rw [← hp4, hp3, hp2, hp1, hproducts]
    ring
  have hsum : (r.gateDegrees.map fun d => 32 + (d - 1) * (32 + mulBytes L)).sum
      = 32 * (r.gateDegrees.map fun d => 1 + (d - 1)).sum
        + (32 + mulBytes L - 32) * (r.gateDegrees.map fun d => d - 1).sum := by
    rw [← List.sum_map_mul_left, ← List.sum_map_mul_left, ← List.sum_map_add]
    congr 1
    refine List.map_congr_left fun d _ => ?_
    simp only [Nat.add_sub_cancel_left]
    ring
  have hrounds : L.gateRounds = r.gateRounds := rfl
  rw [hsum, PallasLayout.proofLength, finishBytes, mulBytes, hrounds]
  simp only [Nat.add_sub_cancel_left]
  rw [hM, hP]
  cases L.batched <;> simp <;> ring


/-- **The honest prover of the third stage writes the key's Pallas stream**, when it accepts:
`PallasLayout.proofLength` of the relation's layout, the length that `Key.proofShape?` gives the
Pallas stream. -/
theorem length_honestPallasReduction (O : blake3.Tables) (key : Key)
    (publicInputs : List (List PallasBaseField)) (t t' : Transcript) (slots pads : ℕ → Fp)
    {a : Claim × Batch} {e' : Exchange}
    (h : (honestPallasReduction O key publicInputs t slots pads).result O
      (honestPallasStart key t') = .ok (a, e')) :
    e'.bytes.length = key.relation.pallasLayout.proofLength := by
  have := length_honestReduce O pads key.relation _ _ _ _ (honestPallasStart key t') rfl rfl rfl h
  simpa [honestPallasStart] using this

end PQZcash.Hinoki.Complete
