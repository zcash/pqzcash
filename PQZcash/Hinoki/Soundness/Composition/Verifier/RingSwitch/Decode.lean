module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.RingSwitch.Fixed

@[expose] public section

/-!
# The data of a lead, read back from the last entries of the state

`Fixed.lean` proves that the entries that a lead of the sixth stage adds to the history spell
what it returns (`Spelled`): there is a function of the entries, the same for every run. That is
an existence. This file writes the functions out, so that they are computed, and proves the same
of them.

* `Spells n spell steps`: every accepted run of a step of the family adds `n` entries, and
  returns `spell` of them. It passes through `>>=` (`Spells.bind`), with the spell
  `Spell.bind n first next`: `first` of the first `n` entries, and `next` of that and the rest.
  A step whose result the entries do not spell, the weights of the bound bits, is skipped
  (`Spells.bind_adds`, with `Spell.skip`).
* `lastEntries n t`: the last `n` entries of the history of `t`. A run that `Spells` leaves a
  transcript whose last `n` entries are those it added (`Spells.decode`).
* `beforeWork s`: the transcript before the nonce of a block behind a proof of work, the
  history without its last entry. `beforeWork (afterWork t nonce) = t`.

For a family behind a proof of work, the data of a `Reach` of the lead whose block is sampled
from a state `s` is the spell of the last entries of `beforeWork s` (`Spells.decode_reach`). For
a plain family, the data of a `Lead` is the spell of the last entries of `s`
(`Spells.decode_lead`).

This file has the steps and the spells of the five families of the binary gates
(`spells_gatesLead`, `spells_productLead`, `spells_tauLead`, `spells_joinLead`,
`spells_fourLead`). `DecodeSwitch.lean` has the others.
-/

namespace PQZcash.Hinoki.Composition.RingSwitchTie

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec
open PQZcash.Fields
open PQZcash.Hinoki.RingSwitch PQZcash.Hinoki.RingSwitch.Join
open PQZcash.Hinoki.Composition.BitzTie (Runs)
open PQZcash.Hinoki.Step (asked)

variable {α β κ π δ : Type}

/-! ## Spells that are computed -/

/-- Read with `first` from the first `n` entries, and then with `next`, from what it read and
the rest of the entries. -/
def Spell.bind (n : ℕ) (first : List Transcript.Entry → α)
    (next : α → List Transcript.Entry → β) : List Transcript.Entry → β :=
  fun entries => next (first (entries.take n)) (entries.drop n)

/-- Read with `next` from the entries after the first `n`. -/
def Spell.skip (n : ℕ) (next : List Transcript.Entry → β) : List Transcript.Entry → β :=
  fun entries => next (entries.drop n)

/-- **The entries spell what the steps of a family return, with this spell**: every accepted
run of a step of the family adds `n` entries, and returns `spell` of them. -/
def Spells (n : ℕ) (spell : List Transcript.Entry → α) (steps : κ → Bitz.Step α) : Prop :=
  ∀ (k : κ) (O : blake3.Tables) (e : Bitz.Exchange) (a : α) (last : Bitz.Exchange),
    (steps k).result O e = .ok (a, last) →
      ∃ entries : List Transcript.Entry,
        entries.length = n ∧ Added e last entries ∧ a = spell entries

/-- A spelled family, with its number of entries written another way. -/
theorem Spells.of_eq {n n' : ℕ} {spell : List Transcript.Entry → α} {steps : κ → Bitz.Step α}
    (hn : n = n') (h : Spells n spell steps) : Spells n' spell steps := hn ▸ h

/-- A step that only returns adds nothing, and returns the same in every run. -/
theorem Spells.pure (a : α) :
    Spells 0 (fun _ => a) fun _ : κ => (Pure.pure a : Bitz.Step α) := by
  intro _ O e b last h
  rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨[], rfl, h.2 ▸ Added.refl e, h.1.symm⟩

/-- **Two spelled families in sequence are spelled**, by the spell that reads the first part of
the entries and then the rest. -/
theorem Spells.bind {n m : ℕ} {first : List Transcript.Entry → α}
    {next : α → List Transcript.Entry → β} {a : κ → Bitz.Step α} {f : κ → α → Bitz.Step β}
    (ha : Spells n first a) (hf : ∀ x, Spells m (next x) fun k => f k x) :
    Spells (n + m) (Spell.bind n first next) fun k => a k >>= f k := by
  intro k O e b last hrun
  obtain ⟨x, mid, hx, hrest⟩ := Step.of_result_bind hrun
  obtain ⟨before, hbefore, hadded, rfl⟩ := ha k O e x mid hx
  obtain ⟨rest, hrestLength, hadded', rfl⟩ := hf _ k O mid b last hrest
  refine ⟨before ++ rest, by rw [List.length_append, hbefore, hrestLength],
    hadded.trans hadded', ?_⟩
  simp only [Spell.bind, List.take_left' hbefore, List.drop_left' hbefore]

/-- **A step whose result is not spelled, and then a spelled family**: the spell skips the
entries of the first step. -/
theorem Spells.bind_adds {n m : ℕ} {next : List Transcript.Entry → β} {a : κ → Bitz.Step α}
    {f : κ → α → Bitz.Step β} (ha : ∀ k, Adds n (a k))
    (hf : Spells m next fun kx : κ × α => f kx.1 kx.2) :
    Spells (n + m) (Spell.skip n next) fun k => a k >>= f k := by
  intro k O e b last hrun
  obtain ⟨x, mid, hx, hrest⟩ := Step.of_result_bind hrun
  obtain ⟨before, hbefore, hadded⟩ := ha k O e x mid hx
  obtain ⟨rest, hrestLength, hadded', rfl⟩ := hf (k, x) O mid b last hrest
  refine ⟨before ++ rest, by rw [List.length_append, hbefore, hrestLength],
    hadded.trans hadded', ?_⟩
  simp only [Spell.skip, List.drop_left' hbefore]

/-- A refusal, or a spelled family: the refusal accepts nothing. -/
theorem Spells.refuse_or {n : ℕ} {spell : List Transcript.Entry → α} {b : κ → Bitz.Step α}
    (c : Prop) [Decidable c] (h : Spells n spell b) :
    Spells n spell fun k => if c then Step.refuse else b k := by
  intro k O e a last hrun
  split at hrun
  · rw [Step.result_refuse] at hrun
    exact absurd hrun (by simp)
  · exact h k O e a last hrun

/-- A spelled family, or a refusal. -/
theorem Spells.or_refuse {n : ℕ} {spell : List Transcript.Entry → α} {b : κ → Bitz.Step α}
    (c : Prop) [Decidable c] (h : Spells n spell b) :
    Spells n spell fun k => if c then b k else Step.refuse := by
  intro k O e a last hrun
  split at hrun
  · exact h k O e a last hrun
  · rw [Step.result_refuse] at hrun
    exact absurd hrun (by simp)

/-! ## Reading back from a state -/

/-- The last `n` entries of the history of a transcript. -/
def lastEntries (n : ℕ) (t : Transcript) : List Transcript.Entry :=
  t.history.drop (t.history.length - n)

/-- The transcript before the nonce of a block behind a proof of work: the history without its
last entry. -/
def beforeWork (s : Transcript) : Transcript := { s with history := s.history.dropLast }

/-- Before the nonce of a block sampled from the transcript after a proof of work is the
transcript before it. -/
theorem beforeWork_afterWork (t : Transcript) (nonce : UInt64) :
    beforeWork (afterWork t nonce) = t := by
  cases t
  simp [beforeWork, afterWork, Transcript.absorb]

/-- **A run of a spelled lead leaves its data in the last entries**: the spell of the last `n`
entries of the transcript that it leaves is what it returned. -/
theorem Spells.decode {n : ℕ} {spell : List Transcript.Entry → δ} {lead : π → Bitz.Step δ}
    (h : Spells n spell lead) {O : blake3.Tables} {p : π} {first e : Bitz.Exchange} {d : δ}
    (hrun : (lead p).result O first = .ok (d, e)) : spell (lastEntries n e.transcript) = d := by
  obtain ⟨entries, hlength, hadded, rfl⟩ := h p O first d e hrun
  rw [lastEntries, hadded.history, List.length_append, hlength, Nat.add_sub_cancel,
    List.drop_left]

/-- **The data of a block behind a proof of work, read from the state**: a reach of a spelled
lead whose block is sampled from the state has the spell of the entries before the nonce. -/
theorem Spells.decode_reach {n count : ℕ} {spell : List Transcript.Entry → δ}
    {lead : π → Bitz.Step δ} (h : Spells n spell lead) (i : Reach count lead) :
    spell (lastEntries n (beforeWork (afterWork i.exchange.transcript i.nonce))) = i.data := by
  rw [beforeWork_afterWork]
  exact h.decode i.reaches

/-- **The data of a plain block, read from the state**: a run of a spelled lead that leaves the
state has the spell of its last entries. -/
theorem Spells.decode_lead {n : ℕ} {spell : List Transcript.Entry → δ}
    {lead : π → Bitz.Step δ} (h : Spells n spell lead) (i : Lead lead) :
    spell (lastEntries n i.exchange.transcript) = i.data :=
  h.decode i.reaches

/-! ## The steps of an exchange -/

/-- The field that the bytes of the first entry give. -/
def fieldSpell (entries : List Transcript.Entry) : F128 :=
  Bitz.fieldOfBytes (entries.headD (.absorbed [])).payload

/-- A field that is read is spelled by the bytes that the transcript absorbed. -/
theorem spells_field : Spells 1 fieldSpell fun _ : κ => Bitz.field := by
  intro _ O e x last h
  obtain ⟨bytes, -, hx, htranscript, -⟩ :=
    BitzTie.of_field (Q := asked Bitz.field O e) ⟨h, fun _ hx => hx⟩
  exact ⟨[.absorbed bytes], rfl, Added.of_transcript htranscript rfl rfl, hx⟩

/-- The fields of the entries after the first, the nonce of a block of challenges. -/
def challengeSpell (entries : List Transcript.Entry) : List F128 :=
  (entries.drop 1).map fun entry => Bitz.fieldOfBytes entry.payload

/-- A block of challenges behind its proof of work is spelled by the bytes of its samples. -/
theorem spells_challenge (count : ℕ) :
    Spells (challengeEntries count) challengeSpell fun _ : κ => Bitz.challenge count := by
  by_cases hcount : count = 0
  · intro _ O e block last h
    have hpure : Bitz.challenge count = (Pure.pure [] : Bitz.Step (List F128)) := by
      rw [Bitz.challenge, ite_eq_left hcount]
    rw [hpure, Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [challengeEntries, ite_eq_left hcount]
    exact ⟨[], rfl, h.2 ▸ Added.refl e, h.1.symm⟩
  · rw [challengeEntries, ite_eq_right hcount]
    intro _ O e block last h
    obtain ⟨nonce, -, hblock, htranscript, -⟩ :=
      BitzTie.of_challenge (Q := asked (Bitz.challenge count) O e) hcount
        ⟨h, fun _ hx => hx⟩
    refine ⟨.absorbed (encodeU64 nonce.toNat)
        :: (BitzTie.sampledBytes O (afterWork e.transcript nonce) count).map .sampled, ?_,
      Added.of_transcript htranscript (BitzTie.context_afterBlock O _ count) ?_, ?_⟩
    · rw [List.length_cons, List.length_map, BitzTie.length_sampledBytes]
    · rw [BitzTie.history_afterBlock]
      simp [afterWork, Transcript.absorb]
    · rw [hblock, BitzTie.blockOf_eq_map]
      simp [Transcript.Entry.payload, challengeSpell]

/-- The challenge of a block of one. -/
def scalarSpell : List Transcript.Entry → F128 :=
  Spell.bind 2 challengeSpell fun block _ => block.headD 0

/-- One challenge behind its proof of work is spelled. -/
theorem spells_scalar : Spells 2 scalarSpell fun _ : κ => Bitz.scalar :=
  (Spells.bind ((spells_challenge 1).of_eq (by decide)) fun _ => Spells.pure _).of_eq rfl

/-- The fields of the entries, samples with no proof of work. -/
def fieldsSpell (entries : List Transcript.Entry) : List F128 :=
  entries.map fun entry => Bitz.fieldOfBytes entry.payload

/-- A block of samples with no proof of work is spelled by the bytes of its samples. -/
theorem spells_fields (count : ℕ) : Spells count fieldsSpell fun _ : κ => Bitz.fields count := by
  intro _ O e block last h
  rw [result_fields, Except.ok.injEq, Prod.mk.injEq] at h
  refine ⟨(BitzTie.sampledBytes O e.transcript count).map .sampled, ?_,
    Added.of_transcript (t := afterBlock O e.transcript count) (by rw [← h.2])
      (BitzTie.context_afterBlock O _ count) (BitzTie.history_afterBlock O _ count), ?_⟩
  · rw [List.length_map, BitzTie.length_sampledBytes]
  · rw [← h.1, BitzTie.blockOf_eq_map]
    simp [Transcript.Entry.payload, fieldsSpell]

/-- An absorbed message adds one entry, and returns nothing. -/
theorem spells_absorb (message : κ → List UInt8) :
    Spells 1 (fun _ => ()) fun k => RingSwitch.absorb (message k) :=
  (spelled_absorb message).elim fun _ h k O e u last hrun => by
    obtain ⟨entries, hlength, hadded, -⟩ := h k O e u last hrun
    exact ⟨entries, hlength, hadded, rfl⟩

/-- A round: its endpoint, its high coefficient and its challenge. -/
def roundSpell : List Transcript.Entry → Bitz.Round :=
  Spell.bind 1 fieldSpell fun endpoint => Spell.bind 1 fieldSpell fun high =>
    Spell.bind 2 scalarSpell fun challenge _ =>
      { endpoint := endpoint, high := high, challenge := challenge }

/-- A round is spelled, with four entries. -/
theorem spells_round : Spells 4 roundSpell fun _ : κ => Bitz.round :=
  Spells.bind spells_field fun _ => Spells.bind spells_field fun _ =>
    Spells.bind spells_scalar fun _ => Spells.pure _

/-- `count` rounds, four entries each. -/
def roundsSpell : ℕ → List Transcript.Entry → List Bitz.Round
  | 0 => fun _ => []
  | count + 1 =>
    Spell.bind 4 roundSpell fun first => Spell.bind (4 * count) (roundsSpell count)
      fun rest _ => first :: rest

/-- Rounds are spelled, with four entries each. -/
theorem spells_rounds (count : ℕ) :
    Spells (4 * count) (roundsSpell count) fun _ : κ => Bitz.rounds count := by
  induction count with
  | zero => exact Spells.pure _
  | succ count ih =>
    exact (Spells.bind spells_round fun _ => Spells.bind ih fun _ => Spells.pure _).of_eq
      (by omega)

/-- A layer: its rounds, the two children, the sacrifice, the two differences and the join. -/
def layerSpell (count : ℕ) : List Transcript.Entry → Bitz.Layer :=
  Spell.bind (4 * count) (roundsSpell count) fun rounds => Spell.bind 1 fieldSpell fun left =>
    Spell.bind 1 fieldSpell fun right => Spell.bind 2 scalarSpell fun tau =>
      Spell.bind 1 fieldSpell fun first => Spell.bind 1 fieldSpell fun second =>
        Spell.bind 2 scalarSpell fun join _ =>
          { rounds := rounds, left := left, right := right, tau := tau, first := first,
            second := second, join := join }

/-- A layer is spelled: its rounds, and eight more entries. -/
theorem spells_layer (count : ℕ) :
    Spells (4 * count + 8) (layerSpell count) fun _ : κ => Bitz.layer count :=
  Spells.bind (spells_rounds count) fun _ => Spells.bind spells_field fun _ =>
    Spells.bind spells_field fun _ => Spells.bind spells_scalar fun tau =>
      Spells.refuse_or (tau = 0)
        (Spells.bind spells_field fun _ => Spells.bind spells_field fun _ =>
          Spells.bind spells_scalar fun _ => Spells.pure _)

/-- The messages of the sumcheck over the products: after the tag, the point, the linear term,
the layer and the block of four. -/
def binarySpell (gates products : ℕ) : List Transcript.Entry → BinaryMessages :=
  Spell.bind 1 (fun _ => ()) fun _ => Spell.bind (challengeEntries (arity gates)) challengeSpell
    fun point => Spell.bind 1 fieldSpell fun linear =>
      Spell.bind (4 * arity products + 8) (layerSpell (arity products)) fun layer =>
        Spell.bind (challengeEntries 4) challengeSpell fun batch _ =>
          { point := point, linear := linear, layer := layer, batch := batch }

/-- The sumcheck over the products is spelled. -/
theorem spells_binaryExchange (gates products : ℕ) :
    Spells (binaryEntries gates products) (binarySpell gates products)
      fun _ : κ => binaryExchange gates products :=
  Spells.bind (spells_absorb _) fun _ => Spells.bind (spells_challenge _) fun _ =>
    Spells.bind spells_field fun _ => Spells.bind (spells_layer _) fun _ =>
      Spells.bind (spells_challenge 4) fun _ => Spells.pure _

/-- What leads to the challenge of round `j`: the rounds before it, and its two masked
fields. -/
def roundLeadSpell : ℕ → List Transcript.Entry → RoundLeadData
  | 0 => Spell.bind 1 fieldSpell fun endpoint => Spell.bind 1 fieldSpell fun high _ =>
    { before := [], endpoint := endpoint, high := high }
  | j + 1 =>
    Spell.bind 4 roundSpell fun first => Spell.bind (4 * j + 2) (roundLeadSpell j)
      fun d _ => { d with before := first :: d.before }

/-- What leads to the challenge of a round is spelled. -/
theorem spells_roundLead (j : ℕ) :
    Spells (4 * j + 2) (roundLeadSpell j) fun _ : κ => roundLead j := by
  induction j with
  | zero =>
    exact (Spells.bind spells_field fun _ => Spells.bind spells_field fun _ =>
      Spells.pure _).of_eq (by decide)
  | succ j ih =>
    exact (Spells.bind spells_round fun _ => Spells.bind ih fun _ => Spells.pure _).of_eq
      (by omega)

/-! ## The families of the binary gates -/

/-- The number of entries of what leads to a round over the products. -/
def productEntries (c : Circuit) (j : ℕ) : ℕ :=
  1 + (challengeEntries (arity c.gates) + (1 + (4 * j + 2 + 0)))

/-- The number of entries of what leads to the sacrifice. -/
def tauEntries (c : Circuit) : ℕ :=
  1 + (challengeEntries (arity c.gates) + (1 + (4 * arity c.products + (1 + (1 + 0)))))

/-- The number of entries of what leads to the join. -/
def joinEntries (c : Circuit) : ℕ := tauEntries c + (2 + (1 + (1 + 0)))

/-- The number of entries of what leads to the block of four. -/
def fourEntries (c : Circuit) : ℕ :=
  1 + (challengeEntries (arity c.gates) + (1 + (4 * arity c.products + 8 + 0)))

/-- What leads to a round over the products: the point, the linear term, and what leads to the
challenge of the round. -/
def productSpell (c : Circuit) (j : ℕ) : List Transcript.Entry → ProductData :=
  Spell.bind 1 (fun _ => ()) fun _ => Spell.bind (challengeEntries (arity c.gates)) challengeSpell
    fun point => Spell.bind 1 fieldSpell fun linear =>
      Spell.bind (4 * j + 2) (roundLeadSpell j)
        fun d _ => { point := point, linear := linear, round := d }

/-- What leads to the sacrifice: the point, the linear term, the rounds and the two children. -/
def tauSpell (c : Circuit) : List Transcript.Entry → ChildrenData :=
  Spell.bind 1 (fun _ => ()) fun _ => Spell.bind (challengeEntries (arity c.gates)) challengeSpell
    fun point => Spell.bind 1 fieldSpell fun linear =>
      Spell.bind (4 * arity c.products) (roundsSpell (arity c.products)) fun rounds =>
        Spell.bind 1 fieldSpell fun left => Spell.bind 1 fieldSpell fun right _ =>
          { point := point, linear := linear, rounds := rounds, left := left, right := right }

/-- What leads to the join: what leads to the sacrifice, read from its entries. -/
def joinSpell (c : Circuit) : List Transcript.Entry → ChildrenData :=
  Spell.bind (tauEntries c) (tauSpell c) fun d => Spell.bind 2 scalarSpell fun _ =>
    Spell.bind 1 fieldSpell fun _ => Spell.bind 1 fieldSpell fun _ _ => d

/-- What leads to the block of four: the point, the linear term and the layer. -/
def fourSpell (c : Circuit) : List Transcript.Entry → FourData :=
  Spell.bind 1 (fun _ => ()) fun _ => Spell.bind (challengeEntries (arity c.gates)) challengeSpell
    fun point => Spell.bind 1 fieldSpell fun linear =>
      Spell.bind (4 * arity c.products + 8) (layerSpell (arity c.products))
        fun layer _ => { point := point, linear := linear, layer := layer }

/-- The tag is spelled. -/
theorem spells_gatesLead : Spells 1 (fun _ => ()) gatesLead := spells_absorb _

/-- What leads to a round over the products is spelled by `productSpell`. -/
theorem spells_productLead (c : Circuit) (j : ℕ) :
    Spells (productEntries c j) (productSpell c j) (productLead c j) :=
  Spells.bind (spells_absorb _) fun _ => Spells.bind (spells_challenge _) fun _ =>
    Spells.bind spells_field fun _ => Spells.bind (spells_roundLead j) fun _ =>
      Spells.pure _

/-- What leads to the sacrifice is spelled by `tauSpell`. -/
theorem spells_tauLead (c : Circuit) : Spells (tauEntries c) (tauSpell c) (tauLead c) :=
  Spells.bind (spells_absorb _) fun _ => Spells.bind (spells_challenge _) fun _ =>
    Spells.bind spells_field fun _ => Spells.bind (spells_rounds _) fun _ =>
      Spells.bind spells_field fun _ => Spells.bind spells_field fun _ => Spells.pure _

/-- What leads to the join is spelled by `joinSpell`. -/
theorem spells_joinLead (c : Circuit) : Spells (joinEntries c) (joinSpell c) (joinLead c) :=
  Spells.bind (spells_tauLead c) fun _ => Spells.bind spells_scalar fun _ =>
    Spells.bind spells_field fun _ => Spells.bind spells_field fun _ => Spells.pure _

/-- What leads to the block of four is spelled by `fourSpell`. -/
theorem spells_fourLead (c : Circuit) : Spells (fourEntries c) (fourSpell c) (fourLead c) :=
  Spells.bind (spells_absorb _) fun _ => Spells.bind (spells_challenge _) fun _ =>
    Spells.bind spells_field fun _ => Spells.bind (spells_layer _) fun _ => Spells.pure _

end PQZcash.Hinoki.Composition.RingSwitchTie
