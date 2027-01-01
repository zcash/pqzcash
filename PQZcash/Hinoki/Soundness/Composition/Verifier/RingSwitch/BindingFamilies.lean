module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.RingSwitch.BindingLeads
public import PQZcash.Hinoki.Soundness.Composition.Verifier.RingSwitch.Tests

@[expose] public section

/-!
# The computed twins of the families through the weights of the bound bits

The families of the scalar of the batch (`betaBlocks`), of a round of the opening's sumcheck
(`roundBlocks`), of the 128 weights of the trace packing (`deltaBlocks`) and of its last scalar
(`etaBlocks`) have leads that run the weights of the bound bits. Their replays are against the
oracles of the history with weights that solve the absorbed target (`bindingLeadReplay`), for the
claim whose target the entries spell (`claimOf`). The data of the leads holds no weights, so the
replay finds the data of exactly the runs that lead to the state, and the twins agree with
`Blocks.accept` with no hypothesis.
-/

namespace PQZcash.Hinoki.Composition.RingSwitchTie

open PQZcash.Fields
open PQZcash.Hinoki.RingSwitch PQZcash.Hinoki.RingSwitch.Join
open PQZcash.Hinoki.RingSwitch.Gates PQZcash.Hinoki.RingSwitch.Packing

/-! ## The target and the claim -/

/-- The constant of the bindings of no weights is zero. -/
theorem boundConstant_empty (c : Circuit) : c.boundConstant #[] = 0 := by
  rw [boundConstant_eq]
  have hsum : ∀ (l : List BoundBit) (k : ℕ),
      sumFrom (fun index bound => (#[] : Array F128).getD index 0 * bound.constant) l k = 0 := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons b l ih => intro k; rw [sumFrom, ih]; simp
  exact hsum _ 0

/-- The target of the binary claim, which the first part of the stage absorbs after the weights
of the bound bits. -/
def binaryTarget (setup : Setup) (c : Circuit) (m : BinaryMessages) (w : Array F128) : F128 :=
  (binaryClaim (· * ·) c setup.masks.gkr.words m
    (c.constant (Scale.of (· * ·) (projectionOf (· * ·) m)) (projectionOf (· * ·) m)) w).target

/-- The target is the part that does not take the weights and the constant of the bindings. -/
theorem binaryTarget_eq (setup : Setup) (c : Circuit) (m : BinaryMessages) (w : Array F128) :
    binaryTarget setup c m w = binaryTarget setup c m #[] + c.boundConstant w := by
  simp only [binaryTarget, binaryClaim, boundConstant_empty, add_zero]

/-- The claim of the BitZ reduction with a target and nothing else: the lead takes only its
target. -/
def claimOf (x : F128) : Bitz.SumClaim := { target := x, terms := #[], maskWeights := #[] }

/-! ## The scalar of the batch -/

/-- The number of entries of the sumcheck over the products of a circuit. -/
abbrev binaryOf (c : Circuit) : ℕ := binaryEntries c.gates c.products

/-- **The lead of the scalar of the batch replays**, through the weights. -/
theorem betaReplay (setup : Setup) (c : Circuit) :
    LeadReplay (betaLead setup c) (bindingLeadEntries c (binaryOf c) 0)
      (bindingLeadConsume c (binaryOf c) (binaryConsume c.gates c.products) Consume.none)
      (betaSpell c)
      (bindingTables c (binaryOf c) 0 (binarySpell c.gates c.products) (binaryTarget setup c))
      (bindingParam c (binaryOf c) 0 claimOf) :=
  bindingLeadReplay (A := Bitz.SumClaim.target) (Z := fun m => Pure.pure m) (fun _ _ _ => rfl)
    (plays_binaryExchange _ _) (spells_binaryExchange _ _) (fun m => Plays.pure m) (fun _ => rfl)
    (binaryTarget_eq setup c) ((spells_betaLead setup c).of_eq rfl)

/-- The replay of the lead of the scalar of the batch: its data at a state, if a run leaves
it. -/
def betaReach? (setup : Setup) (c : Circuit) (s : Transcript) : Option BinaryMessages :=
  plainReach? (betaLead setup c) (bindingLeadEntries c (binaryOf c) 0)
    (bindingLeadConsume c (binaryOf c) (binaryConsume c.gates c.products) Consume.none)
    (betaSpell c)
    (bindingTables c (binaryOf c) 0 (binarySpell c.gates c.products) (binaryTarget setup c))
    (bindingParam c (binaryOf c) 0 claimOf) s

/-- **The replay of the scalar of the batch finds the data of exactly the runs that leave the
state.** -/
theorem betaReach?_iff (setup : Setup) (c : Circuit) (s : Transcript) (d : BinaryMessages) :
    betaReach? setup c s = some d
      ↔ ∃ i : Lead (betaLead setup c), i.exchange.transcript = s ∧ i.data = d :=
  plainReach?_iff (betaReplay setup c) s d

/-- The computed blocks of the scalar of the batch at a state. -/
def betaAcceptOf (setup : Setup) (c : Circuit) (r : Reading) (s : Transcript)
    (block : List F128) : Bool :=
  Blocks.acceptOf (betaReach? setup c) (betaMemTest setup c) r s block

/-- **The computed blocks of the scalar of the batch are `Blocks.accept` of its family.** -/
theorem betaAcceptOf_eq (setup : Setup) (c : Circuit) (r : Reading) (s : Transcript)
    (block : List F128) : betaAcceptOf setup c r s block = (betaBlocks setup c).accept r s block :=
  Blocks.acceptOf_eq_ofPlain _ (betaReach?_iff setup c) _ (betaMemTest_iff setup c) r s block

/-! ## The leads through the first part -/

/-- **A family of leads that does not take its parameter has its replay against `canon`**, for
any parameter, if one of them plays. -/
theorem LeadReplay.ofConst {π δ : Type} {n : ℕ} {consume : Bool → List Transcript.Entry → List UInt8}
    {spell : List Transcript.Entry → δ} {lead : π → Bitz.Step δ} {p₀ : π}
    (hconst : ∀ p, lead p = lead p₀) (hspells : Spells n spell lead)
    (hplays : Plays n consume (lead p₀)) :
    LeadReplay lead n consume spell (fun t => canon t.history) (fun _ => p₀) := by
  have hU := LeadReplay.ofPlays (lead := fun _ : Unit => lead p₀) (fun _ => hspells p₀) hplays
  refine ⟨hspells, fun p O e a last h => ?_, fun _ => rfl, fun O p first e d hctx h rest => ?_⟩
  · rw [hconst] at h
    exact hU.moves () O e a last h
  · rw [hconst] at h
    exact hU.replay O () first e d hctx h rest

/-- The number of entries of a lead through the first part of the stage and then a step of
`nR` entries. -/
def switchEntries (setup : Setup) (nR : ℕ) : ℕ :=
  match setup.circuit with
  | some c => bindingLeadEntries c (binaryOf c) (1 + nR)
  | none => 0 + nR

/-- The bytes that a lead through the first part of the stage reads. -/
def switchConsume (setup : Setup) (cR : Bool → List Transcript.Entry → List UInt8) :
    Bool → List Transcript.Entry → List UInt8 :=
  match setup.circuit with
  | some c => bindingLeadConsume c (binaryOf c) (binaryConsume c.gates c.products)
      (Consume.bind 1 Consume.none cR)
  | none => Consume.bind 0 Consume.none cR

/-- The oracles of the replay of a lead through the first part of the stage: with the solved
weights, for a circuit, and those of the history if there is none. -/
def switchTables (setup : Setup) (nR : ℕ) : Transcript → blake3.Tables :=
  match setup.circuit with
  | some c => bindingTables c (binaryOf c) (1 + nR) (binarySpell c.gates c.products)
      (binaryTarget setup c)
  | none => fun t => canon t.history

/-- The parameter of the replay of a lead through the first part of the stage. -/
def switchParam (setup : Setup) (nR : ℕ) : Transcript → Bitz.SumClaim :=
  match setup.circuit with
  | some c => bindingParam c (binaryOf c) (1 + nR) claimOf
  | none => fun _ => claimOf 0

/-- **A lead through the first part of the stage replays**, if what follows the first part
plays. -/
theorem switchReplay {D : Type} (setup : Setup) {nR : ℕ}
    {cR : Bool → List Transcript.Entry → List UInt8} {spell : List Transcript.Entry → D}
    {next : Option (BinaryMessages × F128) → Bitz.Step D} {lead : Bitz.SumClaim → Bitz.Step D}
    (hlead : ∀ p, lead p = firstLead setup p >>= next) (hnext : ∀ b, Plays nR cR (next b))
    (hspells : Spells (switchEntries setup nR) spell lead) :
    LeadReplay lead (switchEntries setup nR) (switchConsume setup cR) spell
      (switchTables setup nR) (switchParam setup nR) := by
  unfold switchEntries switchConsume switchTables switchParam at *
  cases hc : setup.circuit with
  | none =>
    simp only [hc] at hspells ⊢
    have hlead' : ∀ p, lead p = Pure.pure none >>= next := by
      intro p
      rw [hlead]
      unfold firstLead
      rw [hc]
    exact LeadReplay.ofConst (p₀ := claimOf 0) (fun p => by rw [hlead', hlead'])
      hspells (by rw [hlead']; exact Plays.bind (Plays.pure none) hnext)
  | some c =>
    simp only [hc] at hspells ⊢
    refine bindingLeadReplay (A := Bitz.SumClaim.target)
      (Z := fun m => Bitz.fields 1 >>= fun sampled => next (some (m, sampled.headD 0)))
      (fun p O e => ?_) (plays_binaryExchange _ _) (spells_binaryExchange _ _)
      (fun m => Plays.bind (plays_fields 1) fun _ => hnext _) (fun _ => rfl)
      (binaryTarget_eq setup c) hspells
    rw [hlead]
    unfold firstLead
    simp only [hc]
    rw [result_bind_assoc]
    refine result_bind_congr (fun m O e => ?_) O e
    rw [result_bind_assoc]
    refine result_bind_congr (fun w O e => ?_) O e
    unfold batchExchange
    rw [result_bind_assoc, result_bind_assoc]
    refine result_bind_congr (fun _ O e => ?_) O e
    rw [result_bind_assoc]
    refine result_bind_congr (fun _ O e => ?_) O e
    rw [result_bind_assoc]
    refine result_bind_congr (fun sampled O e => ?_) O e
    rw [result_pure_bind, result_pure_bind]

/-! ## A round of the opening's sumcheck -/

/-- The number of entries after the first part, for a round of the opening's sumcheck. -/
abbrev roundRest (j : ℕ) : ℕ := 4 * j + 2 + 0

/-- The bytes read after the first part, for a round of the opening's sumcheck. -/
def roundRestConsume (j : ℕ) : Bool → List Transcript.Entry → List UInt8 :=
  Consume.bind (4 * j + 2) (roundLeadConsume j) Consume.none

/-- **The lead of a round of the opening's sumcheck replays.** -/
theorem roundReplay (setup : Setup) (j : ℕ) :
    LeadReplay (openingRoundLead setup j) (switchEntries setup (roundRest j))
      (switchConsume setup (roundRestConsume j)) (openingRoundSpell setup j)
      (switchTables setup (roundRest j)) (switchParam setup (roundRest j)) :=
  switchReplay (D := OpeningRoundData) setup (next := fun b => roundLead j >>= fun d =>
      Pure.pure { binary := b, round := d }) (fun _ => rfl)
    (fun _ => Plays.bind (plays_roundLead j) fun _ => Plays.pure _)
    ((spells_openingRoundLead setup j).of_eq (by
      unfold roundEntries firstEntries switchEntries bindingLeadEntries
      cases setup.circuit
      · simp
      · simp [binaryOf]; omega))

/-- The replay of the lead of a round of the opening's sumcheck: its data at a state, if a run
leads there. -/
def roundReach? (setup : Setup) (j : ℕ) (s : Transcript) : Option OpeningRoundData :=
  workReach? 1 (openingRoundLead setup j) (switchEntries setup (roundRest j))
    (switchConsume setup (roundRestConsume j)) (openingRoundSpell setup j)
    (switchTables setup (roundRest j)) (switchParam setup (roundRest j)) s

/-- **The replay of a round of the opening's sumcheck finds the data of exactly the runs that
lead to the state.** -/
theorem roundReach?_iff (setup : Setup) (j : ℕ) (s : Transcript) (d : OpeningRoundData) :
    roundReach? setup j s = some d
      ↔ ∃ i : Reach 1 (openingRoundLead setup j),
        afterWork i.exchange.transcript i.nonce = s ∧ i.data = d :=
  workReach?_iff (roundReplay setup j) s d

/-- The computed blocks of a round of the opening's sumcheck at a state. -/
def roundAcceptOf (setup : Setup) (j : ℕ) (r : Reading) (s : Transcript) (block : List F128) :
    Bool :=
  Blocks.acceptOf (roundReach? setup j) (roundMemTest setup j) r s block

/-- **The computed blocks of a round of the opening's sumcheck are `Blocks.accept` of its
family.** -/
theorem roundAcceptOf_eq (setup : Setup) (j : ℕ) (r : Reading) (s : Transcript)
    (block : List F128) :
    roundAcceptOf setup j r s block = (roundBlocks setup j).accept r s block :=
  Blocks.acceptOf_eq_ofWork _ (roundReach?_iff setup j) _ (roundMemTest_iff setup j) r s block

/-! ## The 128 weights of the trace packing -/

/-- The bytes of `count` values of the trace packing. -/
def traceValuesConsume : ℕ → Bool → List Transcript.Entry → List UInt8
  | 0 => Consume.none
  | count + 1 =>
    Consume.bind 1 fieldConsume (Consume.bind count (traceValuesConsume count) Consume.none)

/-- The values of the trace packing play. -/
theorem plays_traceValues (count : ℕ) :
    Plays count (traceValuesConsume count) (traceValues count) := by
  induction count with
  | zero => exact Plays.pure _
  | succ count ih =>
    exact (Plays.bind plays_field fun value =>
      Plays.or_refuse (traceZero value = true)
        (Plays.bind ih fun _ => Plays.pure _)).of_eq (by omega)

/-- The number of entries after the first part, for the block of 128 weights. -/
abbrev deltaRest (setup : Setup) : ℕ := 4 * setup.grid.logBits + (128 + 0)

/-- The bytes read after the first part, for the block of 128 weights. -/
def deltaRestConsume (setup : Setup) : Bool → List Transcript.Entry → List UInt8 :=
  Consume.bind (4 * setup.grid.logBits) (roundsConsume setup.grid.logBits)
    (Consume.bind 128 (traceValuesConsume 128) Consume.none)

/-- **The lead of the block of 128 weights replays.** -/
theorem deltaReplay (setup : Setup) :
    LeadReplay (deltaLead setup) (switchEntries setup (deltaRest setup))
      (switchConsume setup (deltaRestConsume setup)) (deltaSpell setup)
      (switchTables setup (deltaRest setup)) (switchParam setup (deltaRest setup)) :=
  switchReplay (D := DeltaData) setup (next := fun b =>
      Bitz.rounds setup.grid.logBits >>= fun rounds => traceValues 128 >>= fun values =>
        Pure.pure { binary := b, rounds := rounds, values := values }) (fun _ => rfl)
    (fun _ => Plays.bind (plays_rounds _) fun _ =>
      Plays.bind (plays_traceValues 128) fun _ => Plays.pure _)
    ((spells_deltaLead setup).of_eq (by
      unfold deltaEntries firstEntries switchEntries bindingLeadEntries
      cases setup.circuit
      · simp [deltaRest]
      · simp [binaryOf, deltaRest]; omega))

/-- The replay of the lead of the block of 128 weights: its data at a state, if a run leads
there. -/
def deltaReach? (setup : Setup) (s : Transcript) : Option DeltaData :=
  workReach? 128 (deltaLead setup) (switchEntries setup (deltaRest setup))
    (switchConsume setup (deltaRestConsume setup)) (deltaSpell setup)
    (switchTables setup (deltaRest setup)) (switchParam setup (deltaRest setup)) s

/-- **The replay of the block of 128 weights finds the data of exactly the runs that lead to the
state.** -/
theorem deltaReach?_iff (setup : Setup) (s : Transcript) (d : DeltaData) :
    deltaReach? setup s = some d
      ↔ ∃ i : Reach 128 (deltaLead setup),
        afterWork i.exchange.transcript i.nonce = s ∧ i.data = d :=
  workReach?_iff (deltaReplay setup) s d

/-- The computed blocks of the 128 weights at a state. -/
def deltaAcceptOf (setup : Setup) (r : Reading) (s : Transcript) (block : List F128) : Bool :=
  Blocks.acceptOf (deltaReach? setup) (deltaMemTest setup) r s block

/-- **The computed blocks of the 128 weights are `Blocks.accept` of their family.** -/
theorem deltaAcceptOf_eq (setup : Setup) (r : Reading) (s : Transcript) (block : List F128) :
    deltaAcceptOf setup r s block = (deltaBlocks setup).accept r s block :=
  Blocks.acceptOf_eq_ofWork _ (deltaReach?_iff setup) _ (deltaMemTest_iff setup) r s block

/-! ## The last scalar of the trace packing -/

/-- The number of entries after the first part, for the last scalar. -/
abbrev etaRest (setup : Setup) : ℕ :=
  4 * setup.grid.logBits + (128 + (challengeEntries 128 + (1 + 0)))

/-- The bytes read after the first part, for the last scalar. -/
def etaRestConsume (setup : Setup) : Bool → List Transcript.Entry → List UInt8 :=
  Consume.bind (4 * setup.grid.logBits) (roundsConsume setup.grid.logBits)
    (Consume.bind 128 (traceValuesConsume 128) (Consume.bind (challengeEntries 128)
      (challengeConsume 128) (Consume.bind 1 fieldConsume Consume.none)))

/-- **The lead of the last scalar replays.** -/
theorem etaReplay (setup : Setup) :
    LeadReplay (etaLead setup) (switchEntries setup (etaRest setup))
      (switchConsume setup (etaRestConsume setup)) (etaSpell setup)
      (switchTables setup (etaRest setup)) (switchParam setup (etaRest setup)) :=
  switchReplay (D := EtaData) setup (next := fun b =>
      Bitz.rounds setup.grid.logBits >>= fun rounds =>
        traceValues 128 >>= fun values => Bitz.challenge 128 >>= fun delta =>
          Bitz.field >>= fun blinded =>
            Pure.pure
              { binary := b, rounds := rounds, values := values, delta := delta,
                blinded := blinded })
    (fun _ => rfl)
    (fun _ => Plays.bind (plays_rounds _) fun _ =>
      Plays.bind (plays_traceValues 128) fun _ => Plays.bind (plays_challenge 128) fun _ =>
        Plays.bind plays_field fun _ => Plays.pure _)
    ((spells_etaLead setup).of_eq (by
      unfold etaEntries firstEntries switchEntries bindingLeadEntries
      cases setup.circuit
      · simp [etaRest, challengeEntries]
      · simp [binaryOf, etaRest, challengeEntries]; omega))

/-- The replay of the lead of the last scalar: its data at a state, if a run leads there. -/
def etaReach? (setup : Setup) (s : Transcript) : Option EtaData :=
  workReach? 1 (etaLead setup) (switchEntries setup (etaRest setup))
    (switchConsume setup (etaRestConsume setup)) (etaSpell setup)
    (switchTables setup (etaRest setup)) (switchParam setup (etaRest setup)) s

/-- **The replay of the last scalar finds the data of exactly the runs that lead to the
state.** -/
theorem etaReach?_iff (setup : Setup) (s : Transcript) (d : EtaData) :
    etaReach? setup s = some d
      ↔ ∃ i : Reach 1 (etaLead setup), afterWork i.exchange.transcript i.nonce = s ∧ i.data = d :=
  workReach?_iff (etaReplay setup) s d

/-- The computed blocks of the last scalar at a state. -/
def etaAcceptOf (setup : Setup) (r : Reading) (s : Transcript) (block : List F128) : Bool :=
  Blocks.acceptOf (etaReach? setup) (etaMemTest setup) r s block

/-- **The computed blocks of the last scalar are `Blocks.accept` of their family.** -/
theorem etaAcceptOf_eq (setup : Setup) (r : Reading) (s : Transcript) (block : List F128) :
    etaAcceptOf setup r s block = (etaBlocks setup).accept r s block :=
  Blocks.acceptOf_eq_ofWork _ (etaReach?_iff setup) _ (etaMemTest_iff setup) r s block

end PQZcash.Hinoki.Composition.RingSwitchTie
