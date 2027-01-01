module

public import PQZcash.Hinoki.Complete.PallasGate
public import PQZcash.Hinoki.Complete.PallasBatch
public import PQZcash.Hinoki.Soundness.Pallas.Project
public import PQZcash.Hinoki.Soundness.Pallas.Selections
public import PQZcash.Hinoki.Soundness.Pallas.Reduce
public import PQZcash.Hinoki.Soundness.Pallas.Stage
public import PQZcash.Hinoki.Soundness.Join.Bitz

@[expose] public section

/-!
# Completeness of the third stage: the masked Pallas reduction

The third stage of the verifier (`Key.pallasReduction`) batches the equations of the relation,
reads the masked sum of the slots, runs the gate sumcheck on what the batch leaves, projects the
values that the sumcheck ends with onto the slots, and ends its exchange with the check of the
products and a batch of the forms that have to be zero.

The honest prover (`honestPallasReduction`) is a step over the verifier's exchange that writes
where the verifier reads (`Complete/PallasProver.lean`). It sends the masked sum of the slots'
values, follows the gate sumcheck of the gate's tables (`Complete/PallasGate.lean`), and checks
its products (`Complete/PallasBatch.lean`).

## What is proved

* `Outcome.finish` and `Outcome.reduce`: the prover's end of the exchange and its whole
  reduction, with the claim that they leave.
* `Mirror.reduce`: the verifier's reduction follows the prover's.
* `pallasReduction_complete`: **completeness of the third stage**. For a key with the conditions
  that its soundness takes and a committed message whose slots satisfy the equations
  (`Pallas.EquationsHold`) and whose triples are right (`PallasTriples`), the honest prover stops
  where an honest prover can be stopped, or the stage accepts its stream and leaves
  `Bitz.Join.PallasClaim` of the message.

## What is not proved here

That the honest prover is not stopped: that a nonce passes each proof of work for the oracles,
and that no sacrifice challenge is zero. Both are about the oracles, and the theorem names the
state where the prover stopped (`Stuck`). The stages around this one are in the other files of
`Complete/`.
-/

namespace PQZcash.Hinoki.Complete
open CompPoly CompPoly.Bytes CompElliptic.Fields.Pasta
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Pallas
open PQZcash.Hinoki.Step (refuse)
local notation "Fp" => PallasBaseField

/-- **The prover's last challenge** (`batchChecks`): it passes the proof of work and takes the
challenge as the verifier does, and the claim is the batch of the forms. -/
noncomputable def honestBatchChecks (O : blake3.Tables) (value : Affine) (words : ℕ) :
    Pallas.Step Claim :=
  honestGrind O >>= fun eta => get >>= fun last =>
    match (batchFrom value eta eta last.checks.toList).claim? words with
    | some claim => Pure.pure claim
    | none => refuse

/-- **The honest prover's end of the exchange** (`finish`): the check of the products in one
batch, if the layout has one, and the last challenge. -/
noncomputable def honestFinish (O : blake3.Tables) (pads : ℕ → Fp) (value : Affine) :
    Pallas.Step Claim := do
  let e ← get
  if e.messages ≠ e.layout.messages ∨ e.products ≠ e.layout.products then refuse
  if e.layout.batched then honestCheckBatchedProducts pads
  honestBatchChecks O value e.layout.words

/-- The verifier's last challenge follows the prover's. -/
theorem Mirror.batchChecks (O : blake3.Tables) (value : Affine) (words : ℕ) :
    Mirror O (honestBatchChecks O value words) (Pallas.batchChecks value words) := by
  refine Mirror.bind (Mirror.grind O) fun eta => Mirror.get_bind (fun s => ?_) (fun _ _ => rfl)
  rcases hc : (batchFrom value eta eta s.checks.toList).claim? words with _ | c
  · exact Mirror.refuse O _
  · exact Mirror.pure O _

/-- The verifier's end of the exchange follows the prover's. -/
theorem Mirror.finish (O : blake3.Tables) (pads : ℕ → Fp) (value : Affine) :
    Mirror O (honestFinish O pads value) (Pallas.finish value) := by
  unfold honestFinish Pallas.finish
  refine Mirror.get_bind (fun s => ?_) (fun _ _ => rfl)
  dsimp only
  have hrest : Mirror O
      (if s.layout.batched = true then honestCheckBatchedProducts pads >>= fun _ =>
          honestBatchChecks O value s.layout.words
        else honestBatchChecks O value s.layout.words)
      (if s.layout.batched = true then Pallas.checkBatchedProducts >>= fun _ =>
          Pallas.batchChecks value s.layout.words
        else Pallas.batchChecks value s.layout.words) :=
    Mirror.ite (Mirror.bind (Mirror.checkBatchedProducts O pads) fun _ =>
      Mirror.batchChecks O value _) (Mirror.batchChecks O value _)
  exact Mirror.ite (Mirror.bind (Mirror.refuse O _) fun _ => hrest) hrest

/-- The batch of forms names the pads of the forms only. -/
theorem PadsBelow.batchFrom {value : Affine} {n : ℕ} (hvalue : PadsBelow value n)
    {checks : List Affine} (hchecks : ∀ c ∈ checks, PadsBelow c n) (power eta : Fp) :
    PadsBelow (Pallas.batchFrom value power eta checks) n := by
  induction checks generalizing value power with
  | nil => exact hvalue
  | cons c checks ih =>
    exact ih (hvalue.addScaled (hchecks c (List.mem_cons_self ..)) _)
      (fun c' hc' => hchecks c' (List.mem_cons_of_mem _ hc')) _

/-- A form that names the stage's pads only is a claim (`Affine.claim?` does not refuse it). -/
theorem exists_claim?_of_padsBelow {a : Affine} {n : ℕ} (h : PadsBelow a n) :
    ∃ c, a.claim? n = some c := by
  unfold Affine.claim?
  have hall : a.terms.all (·.pad < n) = true := by
    rw [Array.all_eq_true_iff_forall_mem]
    intro term hterm
    exact decide_eq_true (h term (Array.mem_toList_iff.mpr hterm))
  simp only [hall, ↓reduceIte]
  exact ⟨_, rfl⟩

/-- **The prover's last challenge**, with honest forms: it stops where no nonce passes, or the
claim has at the pads the value of the form that it batches the forms into. -/
theorem Outcome.batchChecks (O : blake3.Tables) (pads : ℕ → Fp) (value : Affine)
    (words : ℕ) (s : Exchange) (hwords : s.layout.words = words)
    (hvalue : PadsBelow value words) (hgood : Good pads s) :
    Outcome O (honestBatchChecks O value words) s fun c _ => c.eval pads = value.eval pads := by
  refine Outcome.bind (Outcome.grind O s) fun eta s1 ⟨hl1, _, _, hc1⟩ => ?_
  refine Outcome.get_bind ?_
  have hgood1 : Good pads s1 := hgood.of_eq hc1 hl1
  have hpads : PadsBelow (batchFrom value eta eta s1.checks.toList) words := by
    refine hvalue.batchFrom (fun c hc => ?_) _ _
    rw [← hwords, ← hl1]
    exact (hgood1 c hc).2
  obtain ⟨c, hcl⟩ := exists_claim?_of_padsBelow hpads
  rw [hcl]
  exact Outcome.of_ok (Step.result_pure _ O s1)
    (eval_claim_of_batch hcl fun check hcheck => (hgood1 check hcheck).1)

/-- **The prover's end of the exchange**, with every message and every product sent, honest
forms, and the triples of the batch right if the layout has one: it stops where an honest
prover can be stopped, or the claim has at the pads the value of the form that it ends with. -/
theorem Outcome.finish (O : blake3.Tables) (pads : ℕ → Fp) (value : Affine) (e : Exchange)
    (hmessages : e.messages = e.layout.messages) (hproducts : e.products = e.layout.products)
    (hvalue : PadsBelow value e.layout.words) (hgood : Good pads e)
    (hbatch : e.layout.batched = true →
      (∀ j < e.layout.products, TripleAt pads (e.layout.productStart j))
        ∧ TripleAt pads (batchSacrificeStart e.layout)
        ∧ TripleAt pads (batchSacrificeStart e.layout + 3)) :
    Outcome O (honestFinish O pads value) e fun c _ => c.eval pads = value.eval pads := by
  unfold honestFinish
  refine Outcome.get_bind ?_
  dsimp only
  simp only [hmessages, hproducts, ne_eq, not_true_eq_false, or_self, ↓reduceIte]
  cases hb : e.layout.batched
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact Outcome.batchChecks O pads value _ e rfl hvalue hgood
  · simp only [↓reduceIte]
    obtain ⟨htriples, hlast, hlastS⟩ := hbatch hb
    refine Outcome.bind (Outcome.checkBatchedProducts O pads e hb htriples hlast hlastS hgood)
      fun _ s ⟨hgood', hl, _, _⟩ => ?_
    exact Outcome.batchChecks O pads value _ s (by rw [hl]) hvalue hgood'

/-- An entry of forms that name the stage's pads only, or the form without pads, names the
stage's pads only. -/
theorem padsBelow_getD {factors : Array Affine} {n : ℕ}
    (h : ∀ f ∈ factors.toList, PadsBelow f n) (i : ℕ) :
    PadsBelow (factors[i]?.getD (Affine.public 0)) n := by
  cases hget : factors[i]? with
  | none => exact padsBelow_public _ _
  | some f => exact h f (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hget))

/-- The projection's weighing of values adds forms of the gate sumcheck's end only. -/
theorem padsBelow_weigh (eta : Fp) {factors : Array Affine} {n : ℕ}
    (h : ∀ f ∈ factors.toList, PadsBelow f n) (k : ℕ) :
    ∀ s : WeighState, PadsBelow s.claim n → PadsBelow (weigh eta factors k s).claim n := by
  intro s hs
  unfold weigh
  generalize List.range' 0 k = l
  induction l generalizing s with
  | nil => exact hs
  | cons x l ih =>
    rw [List.foldl_cons]
    exact ih _ (hs.addScaled (padsBelow_getD h _) _)

/-- **The projected claim names the pads of the sent forms and of the masked sum only.** -/
theorem padsBelow_project (r : Relation) (point : List Fp) (eta : Fp) (batch : Batch)
    {factors : Array Affine} {linear : Affine} {n : ℕ}
    (hfactors : ∀ f ∈ factors.toList, PadsBelow f n) (hlinear : PadsBelow linear n) :
    PadsBelow (project r point eta batch factors linear).2 n := by
  rw [project_eq]
  have hgroups : PadsBelow (projectGroups r point eta batch factors linear).claim n := by
    unfold projectGroups
    generalize r.gateGroups = groups
    suffices ∀ (groups : List Relation.GateGroup) (s : GroupsState),
        PadsBelow s.claim n
          → PadsBelow (groups.foldl (addGateGroup r point eta batch factors) s).claim n
      from this groups _ hlinear
    intro groups
    induction groups with
    | nil => intro s hs; exact hs
    | cons group groups ih =>
      intro s hs
      rw [List.foldl_cons]
      exact ih _ (padsBelow_weigh eta hfactors _ _ hs)
  unfold projectSelections
  generalize r.selections.toList = selections
  suffices ∀ (selections : List Relation.Selection) (s : SelectionsState),
      PadsBelow s.claim n
        → PadsBelow (selections.foldl (addSelection point eta factors) s).claim n
    from this selections _ hgroups
  intro selections
  induction selections with
  | nil => intro s hs; exact hs
  | cons selection selections ih =>
    intro s hs
    rw [List.foldl_cons]
    exact ih _ (padsBelow_weigh eta hfactors _ _ hs)

/-- **The honest prover of the masked reduction** (`reduce`): the masked sum of the slots'
values with the batch's weights, the gate sumcheck for the round polynomials `poly` and the
values `values`, the challenge of the projection, and the end of the exchange. -/
noncomputable def honestReduce (O : blake3.Tables) (pads : ℕ → Fp) (r : Relation)
    (batch : Batch) (poly : List Fp → Polynomial Fp) (values : List Fp → List Fp)
    (linearValue : Fp) : Pallas.Step (Claim × Batch) := do
  let linear ← honestMessage pads linearValue
  let initial := (Affine.public (-batch.constant)).addScaled linear (-1)
  let (point, factors) ← honestGateRounds O r pads poly values initial
  let eta ← honestGrind O
  let (batch, claim) := project r point eta batch factors linear
  return (← honestFinish O pads claim, batch)

/-- The verifier's masked reduction follows the prover's. -/
theorem Mirror.reduce (O : blake3.Tables) (pads : ℕ → Fp) (r : Relation) (batch : Batch)
    (poly : List Fp → Polynomial Fp) (values : List Fp → List Fp) (linearValue : Fp) :
    Mirror O (honestReduce O pads r batch poly values linearValue) (Pallas.reduce r batch) := by
  unfold honestReduce Pallas.reduce
  refine Mirror.bind (Mirror.message O pads _) fun linear => ?_
  refine Mirror.bind (Mirror.gateRounds O r pads poly values _) fun b => ?_
  dsimp only
  refine Mirror.bind (Mirror.grind O) fun eta => ?_
  exact Mirror.bind (Mirror.finish O pads _) fun _ => Mirror.pure O _

/-- When every product has a form, each terminal product has a factor. -/
theorem one_le_of_mem_gateDegrees (r : Relation) (hforms : ProductsHaveForms r) :
    ∀ d ∈ r.gateDegrees, 1 ≤ d := by
  intro d hd
  rw [Relation.gateDegrees, List.mem_append] at hd
  rcases hd with h1 | h2
  · obtain ⟨group, hgroup, rfl⟩ := List.mem_map.mp h1
    exact one_le_degree_of_covers (covers_gateGroups r hforms) group hgroup
  · rw [(List.mem_replicate.mp h2).2]
    norm_num

/-- Numbers that are at least 1, each less one, add up to their sum less their count. -/
theorem sum_map_sub_one_add_length : ∀ l : List ℕ, (∀ d ∈ l, 1 ≤ d) →
    (l.map (· - 1)).sum + l.length = l.sum
  | [], _ => rfl
  | d :: l, h => by
    have hd := h d (List.mem_cons_self ..)
    have := sum_map_sub_one_add_length l fun d' hd' => h d' (List.mem_cons_of_mem _ hd')
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- The messages of a relation's layout: the masked sum, the rounds' coefficients, and the
forms' values at the point. -/
theorem messages_pallasLayout (r : Relation) :
    r.pallasLayout.messages = 1 + r.gateDegree * r.gateRounds + r.gateDegrees.sum := by
  rw [sum_gateDegrees]
  simp [Relation.pallasLayout, Relation.gateTerminals]

/-- The products of a relation's layout, when every product has a form: one less than the
factors of each terminal product. -/
theorem products_pallasLayout (r : Relation) (hforms : ProductsHaveForms r) :
    r.pallasLayout.products = (r.gateDegrees.map (· - 1)).sum := by
  have h := sum_map_sub_one_add_length r.gateDegrees (one_le_of_mem_gateDegrees r hforms)
  have hlen : r.gateDegrees.length = r.gateGroups.length + r.selections.size := by
    simp [Relation.gateDegrees]
  have hsum := sum_gateDegrees r
  simp only [Relation.pallasLayout, Relation.terminalProducts, Relation.gateTerminals]
  rw [Array.length_toList] at hsum
  omega

/-- The pads of the messages are among the stage's pads. -/
theorem messages_le_words (l : PallasLayout) : l.messages ≤ l.words := by
  unfold PallasLayout.words
  split <;> omega

/-- The pads of a product's triple, and of its sacrifice when the products are not checked in
a batch, are among the stage's pads. -/
theorem productStart_add_le_words (l : PallasLayout) {j : ℕ} (hj : j < l.products) :
    l.productStart j + (if l.batched then 3 else 6) ≤ l.words := by
  unfold PallasLayout.words PallasLayout.productStart
  cases l.batched <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- The product of a list's entries by index is its product. -/
theorem prod_range_getD (l : List Fp) : ∏ i ∈ Finset.range l.length, l.getD i 0 = l.prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.prod_range_succ', List.prod_cons, mul_comm, ← ih]
    rfl

/-- The groups' products of the values of flattened groups, after a prefix, are the sum of the
groups' products. -/
theorem groupProducts_flatten {α : Type} (f : α → Fp) :
    ∀ (groups : List (List α)) (pre : List Fp),
      groupProducts (fun k => (pre ++ (groups.flatten.map f)).getD k 0) pre.length
          (groups.map List.length)
        = (groups.map fun g => (g.map f).prod).sum
  | [], _ => rfl
  | g :: groups, pre => by
    have ih := groupProducts_flatten f groups (pre ++ g.map f)
    simp only [List.map_cons, List.sum_cons, groupProducts, List.flatten_cons, List.map_append]
    simp only [List.append_assoc, List.length_append, List.length_map] at ih
    rw [ih]
    congr 1
    rw [← prod_range_getD, List.length_map]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simpa using hi)]

/-- **The values of the gate's tables end the gate sumcheck**: their groups' products add up to
the sumcheck's last claim. -/
theorem groupProducts_tableValues (r : Relation) (equations : Array Fp)
    (tables : Relation.Selection → SelectionTables) (slots : ℕ → Fp) {point : List Fp}
    (hpoint : point.length = r.gateRounds) :
    groupProducts (fun k => (tableValues r equations tables slots point).getD k 0) 0
        r.gateDegrees
      = (tablesSumcheck r.gateRounds r.gateDegree (gateTables r equations tables slots)
          (length_le_gateDegree r equations tables slots)).claim point := by
  rw [claim_tablesSumcheck_all _ _ _ _ hpoint, tableValues, ← map_length_gateTables r equations
    tables slots]
  exact groupProducts_flatten (fun table => tableAt point table 0) _ []

/-- The values of sent forms, as `project` reads them, are the values that the forms have. -/
theorem sentValues_eq_tableValues {factors : Array Affine} {pads : ℕ → Fp} {values : List Fp}
    {n : ℕ} (hfactors : factors.toList.map (·.eval pads)
      = (List.range factors.size).map (fun k => values.getD k 0))
    (hsize : factors.size = n) (hlength : values.length = n) :
    sentValues factors pads n = values := by
  refine List.ext_getElem (by simp [sentValues, hlength]) fun i h1 h2 => ?_
  have hi : i < factors.size := by rw [hsize]; simpa [sentValues] using h1
  have hcongr := congrArg (fun l => l[i]?) hfactors
  simp only [List.getElem?_map, Array.getElem?_toList, List.getElem?_range hi,
    Option.map_some] at hcongr
  simp only [sentValues, List.getElem_map, List.getElem_range]
  rw [Array.getElem?_eq_getElem hi] at hcongr ⊢
  simp only [Option.map_some, Option.some.injEq, Option.getD_some] at hcongr ⊢
  rw [hcongr, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

/-- **The triples of the committed message are right** at the pads, for a layout: the triple of
every product, the sacrificed triple of every product if the products are not checked in a
batch, and the last product's triple and its sacrifice if they are. An honest prover puts right
triples in the message. -/
def PallasTriples (layout : PallasLayout) (pads : ℕ → Fp) : Prop :=
  (∀ j < layout.products, TripleAt pads (layout.productStart j))
    ∧ (layout.batched = false → ∀ j < layout.products, TripleAt pads (layout.productStart j + 3))
    ∧ (layout.batched = true → TripleAt pads (batchSacrificeStart layout)
      ∧ TripleAt pads (batchSacrificeStart layout + 3))

/-- **The prover's masked reduction.** From the start of the exchange, for a relation whose
products have forms, values of the slots that are zero past the batch's weights, tables of the
point selections that fit, a gate claim that is the sum of the gate's tables (which the
equations give), and right triples: the prover stops where an honest prover can be stopped, or
the sum of the slots' values with the weights that it leaves is the claim's value at the pads. -/
theorem Outcome.reduce (O : blake3.Tables) (pads : ℕ → Fp) (r : Relation) (batch : Batch)
    (tables : Relation.Selection → SelectionTables) (slots : ℕ → Fp) (e : Exchange)
    (hlayout : e.layout = r.pallasLayout) (hmessages : e.messages = 0) (hproducts : e.products = 0)
    (hchecks : e.checks = #[]) (hforms : ProductsHaveForms r)
    (hslots : ∀ i, batch.words.size ≤ i → slots i = 0)
    (hfit : ∀ selection ∈ r.selections.toList,
      (tables selection).Fit selection batch r.gateRounds slots)
    (hgate : -batch.constant - wordsValue batch.words slots
      = (tablesSumcheck r.gateRounds r.gateDegree (gateTables r batch.equations tables slots)
          (length_le_gateDegree r batch.equations tables slots)).claim [])
    (htriples : PallasTriples r.pallasLayout pads) :
    Outcome O (honestReduce O pads r batch
      (tablesSumcheck r.gateRounds r.gateDegree (gateTables r batch.equations tables slots)
          (length_le_gateDegree r batch.equations tables slots)).poly
      (tableValues r batch.equations tables slots) (wordsValue batch.words slots)) e
      fun ⟨claim, batch'⟩ _ => wordsValue batch'.words slots = claim.eval pads := by
  obtain ⟨htri, hsac, hbat⟩ := htriples
  have hmsgL := messages_pallasLayout r
  have hprodL := products_pallasLayout r hforms
  have hwordsL := messages_le_words r.pallasLayout
  unfold honestReduce
  refine Outcome.bind (Outcome.message O pads _ e (by rw [hmessages, hlayout, hmsgL]; omega))
    fun linear e1 ⟨hlin, hl1, hm1, hp1, hc1⟩ => ?_
  have hlinEval : linear.eval pads = wordsValue batch.words slots := by
    rw [hlin, eval_masked_maskedValue]
  have hlinPads : PadsBelow linear e1.layout.words := by
    rw [hlin, hl1, hlayout, hmessages]
    exact padsBelow_masked _ (by omega)
  have hgood1 : Good pads e1 := by
    intro c hc
    rw [hc1, hchecks] at hc
    simp at hc
  refine Outcome.bind (Outcome.gateRounds O r pads _ (tableValues r batch.equations tables slots)
    ((Affine.public (-batch.constant)).addScaled linear (-1)) e1 rfl
    (isSum_tablesSumcheck _ _ _ _)
    (by rw [Affine.eval_addScaled, Affine.eval_public, hlinEval, ← hgate]; ring)
    ((padsBelow_public _ _).addScaled hlinPads _)
    (fun point hpoint => groupProducts_tableValues r _ tables slots hpoint)
    (one_le_of_mem_gateDegrees r hforms)
    (by rw [hm1, hl1, hlayout, hmessages, hmsgL])
    (by rw [hl1, hlayout]; exact hwordsL)
    (by rw [hp1, hl1, hlayout, hproducts, hprodL, Nat.zero_add])
    (by
      intro j hj
      rw [hl1, hlayout] at hj ⊢
      exact ⟨htri j hj, fun hb => hsac hb j hj⟩)
    (by
      intro j hj
      rw [hl1, hlayout] at hj ⊢
      exact productStart_add_le_words _ hj)
    hgood1) fun b e2 hb => ?_
  obtain ⟨point, factors⟩ := b
  obtain ⟨hpoint, hfac, hsize, hfpads, hgood2, hl2, hm2, hp2⟩ := hb
  refine Outcome.bind (Outcome.grind O e2) fun eta e3 ⟨hl3, hm3, hp3, hc3⟩ => ?_
  have hgood3 : Good pads e3 := hgood2.of_eq hc3 hl3
  have hsent : sentValues factors pads r.gateDegrees.sum
      = tableValues r batch.equations tables slots point :=
    sentValues_eq_tableValues hfac hsize (length_tableValues _ _ _ _ _)
  obtain ⟨-, hclaimEval, hwordsEval⟩ := of_project r point eta batch factors linear tables pads
    hslots hpoint hforms hfit
  dsimp only
  refine Outcome.bind (Outcome.finish O pads _ e3
    (by rw [hm3, hm2, hm1, hl3, hl2, hl1, hlayout, hmessages, hmsgL])
    (by rw [hp3, hp2, hp1, hl3, hl2, hl1, hlayout, hproducts, hprodL, Nat.zero_add])
    (by rw [hl3, hl2]; exact padsBelow_project r point eta batch hfpads hlinPads)
    hgood3
    (by
      intro hb
      rw [hl3, hl2, hl1, hlayout] at hb ⊢
      exact ⟨htri, hbat hb⟩)) fun claim e4 hclaim => ?_
  refine Outcome.of_ok (Step.result_pure _ O e4) ?_
  show wordsValue (project r point eta batch factors linear).1.words slots = claim.eval pads
  rw [hclaim, hclaimEval, hwordsEval, hsent, hlinEval]

/-- An equation past the relation's equations has value zero, when every index names something
that the relation has. -/
theorem equationValue_of_le {r : Relation} (hrange : r.inRange = true)
    (publicInputs : List (List Fp)) (slots : ℕ → Fp) {i : ℕ} (hi : r.equations.size ≤ i) :
    equationValue r publicInputs slots i = 0 := by
  simp only [Relation.inRange, Bool.and_eq_true, Array.all_eq_true_iff_forall_mem,
    decide_eq_true_eq, List.all_eq_true] at hrange
  obtain ⟨⟨⟨⟨-, hproducts⟩, hcells⟩, hbits⟩, hselections⟩ := hrange
  have hnone : r.equations[i]? = none := Array.getElem?_eq_none hi
  have hcells' : r.publicCells.toList.filter (·.equation = i) = [] := by
    rw [List.filter_eq_nil_iff]
    intro cell hcell
    have := ((hcells cell (Array.mem_toList_iff.mp hcell)).1).1
    simp only [decide_eq_true_eq]
    omega
  have hproducts' : r.products.toList.filter (·.equation = i) = [] := by
    rw [List.filter_eq_nil_iff]
    intro product hproduct
    have := (hproducts product (Array.mem_toList_iff.mp hproduct)).1
    simp only [decide_eq_true_eq]
    omega
  have hbits' : r.bitProducts.toList.filter (·.equation = i) = [] := by
    rw [List.filter_eq_nil_iff]
    intro product hproduct
    have := (((hbits product (Array.mem_toList_iff.mp hproduct)).1).1).1
    simp only [decide_eq_true_eq]
    omega
  have hsel : (r.selections.toList.map fun selection => selectionValue selection slots i).sum
      = 0 := by
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨selection, hselection, rfl⟩ := List.mem_map.mp hx
    unfold selectionValue Lookup.added
    refine List.sum_eq_zero fun y hy => ?_
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hy
    have := (hselections selection (Array.mem_toList_iff.mp hselection) row hrow).1
    have h1 : row.equation ≠ i := by omega
    have h2 : row.equation + 1 ≠ i := by omega
    simp [h1, h2]
  rw [equationValue, hnone, hcells', hproducts', hbits', hsel]
  simp

/-- **The masked Pallas reduction accepts what `reduce` accepts** when the stream is used up. -/
theorem pallasReduction_of_reduce {O : blake3.Tables} {key : Key}
    {publicInputs : List (List PallasBaseField)} {proof : Proof} {t : Transcript}
    {claim : Claim} {batch : Batch} {last : Exchange}
    (h : (Pallas.reduce key.relation ((key.relation.batch publicInputs t).runTables O).1).result O
        (startOf key proof ((key.relation.batch publicInputs t).runTables O).2)
      = .ok ((claim, batch), last)) (hlast : last.bytes = []) :
    (key.pallasReduction publicInputs proof t).runTables O
      = .ok { claim := claim, batch := batch, transcript := last.transcript } := by
  unfold Key.pallasReduction
  rw [runTables_bind]
  dsimp only
  rw [runTables_bind]
  have h' : (((Pallas.reduce key.relation ((key.relation.batch publicInputs t).runTables O).1).run
      (startOf key proof ((key.relation.batch publicInputs t).runTables O).2)).run).runTables O
      = .ok ((claim, batch), last) := h
  simp only [startOf] at h'
  rw [h']
  simp [runTables_pure, hlast]

/-- The exchange that the honest prover starts from: the verifier's, with nothing written. -/
def honestPallasStart (key : Key) (t : Transcript) : Exchange where
  transcript := t.absorb "masked Pallas circuit reduction v2".toUTF8.toList
  bytes := []
  layout := key.relation.pallasLayout
  messages := 0
  products := 0
  checks := #[]

/-- **The honest prover of the third stage**, for the values of the slots and the pads of the
committed message: `honestReduce` on the batch of the equations that the transcript gives, with
the gate's tables, and the masked sum of the slots with the batch's weights. -/
noncomputable def honestPallasReduction (O : blake3.Tables) (key : Key)
    (publicInputs : List (List PallasBaseField)) (t : Transcript) (slots pads : ℕ → Fp) :
    Pallas.Step (Claim × Batch) :=
  honestReduce O pads key.relation ((key.relation.batch publicInputs t).runTables O).1
    (tablesSumcheck key.relation.gateRounds key.relation.gateDegree
      (gateTables key.relation ((key.relation.batch publicInputs t).runTables O).1.equations
        (selectionTables ((key.relation.batch publicInputs t).runTables O).1 slots) slots)
      (length_le_gateDegree _ _ _ _)).poly
    (tableValues key.relation ((key.relation.batch publicInputs t).runTables O).1.equations
      (selectionTables ((key.relation.batch publicInputs t).runTables O).1 slots) slots)
    (wordsValue ((key.relation.batch publicInputs t).runTables O).1.words slots)

/-- **Completeness of the third stage.** Take a key whose relation has a form for every
product, its indices in range, and the first equation of each query of a point selection even
(the conditions of `Composition.equationsHold_or_pallasWrong`). Take a committed message whose
slots satisfy the equations of the relation and whose triples are right. Then either the honest
prover stops where an honest prover can be stopped (`Stuck`: no nonce passes a proof of work,
or a sacrifice challenge is zero), or the masked Pallas reduction accepts the stream that it
sent and leaves a claim that holds of the message (`Bitz.Join.PallasClaim`). -/
theorem pallasReduction_complete (O : blake3.Tables) (key : Key)
    (publicInputs : List (List PallasBaseField)) (proof : Proof) (t : Transcript)
    (layout : BitzLayout) (bit : ℕ → Bool)
    (hforms : ProductsHaveForms key.relation) (hrange : key.relation.inRange = true)
    (heven : ∀ selection ∈ key.relation.selections.toList, Lookup.EvenEquations selection)
    (hequations : EquationsHold key.relation publicInputs (Bitz.Join.slotValues key.relation bit))
    (htriples : PallasTriples key.relation.pallasLayout (Bitz.Bridge.pallasPad layout bit)) :
    (∃ (result : Claim × Batch) (e' : Exchange) (output : Output),
      (honestPallasReduction O key publicInputs t (Bitz.Join.slotValues key.relation bit)
          (Bitz.Bridge.pallasPad layout bit)).result O
          (honestPallasStart key ((key.relation.batch publicInputs t).runTables O).2)
        = .ok (result, e')
        ∧ (key.pallasReduction publicInputs { proof with pallas := e'.bytes } t).runTables O
          = .ok output
        ∧ Bitz.Join.PallasClaim key.relation layout output bit)
      ∨ ∃ s, (honestPallasReduction O key publicInputs t (Bitz.Join.slotValues key.relation bit)
          (Bitz.Bridge.pallasPad layout bit)).result O
          (honestPallasStart key ((key.relation.batch publicInputs t).runTables O).2)
        = .error s ∧ Stuck O s := by
  set r := key.relation with hr
  set slots := Bitz.Join.slotValues r bit with hslotsDef
  set pads := Bitz.Bridge.pallasPad layout bit with hpadsDef
  set batch := ((r.batch publicInputs t).runTables O).1 with hbatch
  have hzero : ∀ i, r.slots.size ≤ i → slots i = 0 := fun i hi =>
    Bitz.Join.slotValues_of_le r bit hi
  have hwords := (constant_add_wordsValue_of_batch (O := O) r publicInputs t hzero).1
  have hfit := fit_of_batch (O := O) r publicInputs t slots hrange heven
  have hgate := gate_claim_eq_batch (O := O) r publicInputs t (selectionTables batch slots) hzero
    hforms hfit
  have hall : ∀ i, equationValue r publicInputs slots i = 0 := by
    intro i
    by_cases hi : i < r.equations.size
    · exact hequations i hi
    · exact equationValue_of_le hrange publicInputs slots (by omega)
  simp only [hall, mul_zero, Finset.sum_const_zero] at hgate
  rcases (Outcome.reduce O pads r batch (selectionTables batch slots) slots
      (honestPallasStart key ((r.batch publicInputs t).runTables O).2) rfl rfl rfl rfl hforms
      (by rw [hwords]; exact hzero) hfit (by rw [← hbatch] at hgate; linear_combination -hgate)
      htriples).mirror (Mirror.reduce O pads r batch _ _ _) with
    ⟨⟨claim, batch'⟩, e', sent, hprover, hbytes, hrun, hholds⟩ | hstuck
  · refine .inl ⟨(claim, batch'), e', _, hprover,
      pallasReduction_of_reduce (last := { e' with bytes := [] }) ?_ rfl, hholds⟩
    have hv := hrun []
    rw [List.append_nil] at hv
    simp only [stream_bytes] at hbytes
    simp only [stream_withBytes] at hv
    rw [hbytes]
    exact hv
  · exact .inr hstuck

end PQZcash.Hinoki.Complete
