module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.PallasRecorded
public import PQZcash.Hinoki.Soundness.Join.Opening.Queries
public import PQZcash.Hinoki.Soundness.Pallas.Stage

@[expose] public section

/-!
# The third stage's exchange, with its challenges as what it sampled

A class of challenges needs the set of a challenge to be fixed by the state that the challenge
is sampled from. This file proves the gate sumcheck's part with each round as what the
exchange read and sampled.

* `result_forIn_cut` is the tool: what holds before a loop of steps and is kept by each turn
  holds after it, where a turn may use the run of the loop up to it, and that its queries are
  queries of the loop.
* `pallasChallenge_state` and `pallasGrind_state`: the state that a challenge is sampled
  from, without and with a proof of work, the challenge as the element that the answer to the
  sample gives, and the sample's query among the step's.
* `gateMessages`, `gateRound`, `gateRoundsBefore` and `gateProducts` are the parts of
  `Pallas.gateRounds` (`PQZcash/Hinoki/Soundness/Pallas.lean`). `gateRoundPrefix` is the
  exchange of the gate sumcheck before the challenge of a round. The transcript records each
  (`recorded_…`).
* `GateRoundRan` says that the exchange ran a round: the part before its challenge returned
  the claim before the round, the challenges before it and its masked coefficients, and the
  challenge is the one that the state after that part gives.
* `gateRoundsBefore_sound`: the rounds are sound, with the round that went wrong as one that
  the exchange ran.
* `gateRoundSetAt` is the set of a round, for the claim before it, the challenges before it
  and its masked coefficients. It has at most as many elements as the degree
  (`card_gateRoundSetAt_le`).

## What is proved, and what is not

Proved: the gate sumcheck's rounds, with the round's set as a function of what the exchange
read before the round's challenge. Not here: the lemma of `Pallas.reduce` with such a round,
which is in `PallasSacrificed.lean` with the products' own sacrifices.
-/

namespace PQZcash.Hinoki.Composition

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec CompElliptic.Fields.Pasta
open PQZcash.Fields PQZcash.Polynomial
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Step (asked mem_asked_bind_left mem_asked_bind_right)
open Pallas (Exchange Affine)

/-! ## A loop of steps, turn by turn -/

/-- **A loop of steps, with the run up to each turn.** What holds before the loop and is kept
by each turn holds after the loop, when the loop does not refuse and no turn ends it early. A
turn may use that the loop over the elements before it left the state that the turn starts
from, and that the queries of the turn are queries of the loop. -/
theorem result_forIn_cut {σ α β : Type} {O : blake3.Tables} (P : ℕ → β → σ → Prop)
    (f : α → β → Hinoki.Step σ (ForInStep β)) (l : List α) {init : β} {s₀ : σ}
    (hstep : ∀ (k : ℕ) (hk : k < l.length) (b : β) (s : σ) (r : ForInStep β) (s' : σ),
      P k b s → (forIn (l.take k) init f).result O s₀ = .ok (b, s) →
      (f l[k] b).result O s = .ok (r, s') →
      (∀ x ∈ asked (f l[k] b) O s, x ∈ asked (forIn l init f) O s₀) →
        ∃ b', r = .yield b' ∧ P (k + 1) b' s')
    (h0 : P 0 init s₀) {b : β} {last : σ}
    (h : (forIn l init f).result O s₀ = .ok (b, last)) : P l.length b last := by
  suffices hgen : ∀ (rest passed : List α) (b' : β) (s : σ), l = passed ++ rest →
      P passed.length b' s →
      (∀ (rest' : List α) (b'' : β) (last' : σ),
        (forIn rest' b' f).result O s = .ok (b'', last') →
          (forIn (passed ++ rest') init f).result O s₀ = .ok (b'', last')) →
      (∀ (rest' : List α), ∀ x ∈ asked (forIn rest' b' f) O s,
        x ∈ asked (forIn (passed ++ rest') init f) O s₀) →
      (forIn rest b' f).result O s = .ok (b, last) → P l.length b last from
    hgen l [] init s₀ rfl h0 (fun _ _ _ h => h) (fun _ _ h => h) h
  intro rest
  induction rest with
  | nil =>
    intro passed b' s hl hP _ _ h
    rw [List.forIn_nil, Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [hl, List.append_nil, ← h.1, ← h.2]
    exact hP
  | cons a rest ih =>
    intro passed b' s hl hP hcont hasked h
    rw [List.forIn_cons] at h
    obtain ⟨r, s', hf, hrest⟩ := Step.of_result_bind h
    have hk : passed.length < l.length := by
      rw [hl, List.length_append, List.length_cons]
      omega
    have ha : l[passed.length] = a := by simp [hl]
    have htake : l.take passed.length = passed := by rw [hl, List.take_left']; rfl
    obtain ⟨b'', rfl, hP'⟩ := hstep passed.length hk b' s r s' hP
      (by
        rw [htake]
        have hrun := hcont [] b' s (by rw [List.forIn_nil, Step.result_pure])
        rwa [List.append_nil] at hrun)
      (by rw [ha]; exact hf)
      (by
        rw [ha]
        intro x hx
        have hmem := hasked (a :: rest) x (by rw [List.forIn_cons]; exact mem_asked_bind_left hx)
        rwa [← hl] at hmem)
    refine ih (passed ++ [a]) b'' s' (by rw [hl, List.append_assoc]; rfl)
      (by rw [List.length_append]; exact hP') ?_ ?_ hrest
    · intro rest' b3 last' hrun
      rw [List.append_assoc]
      refine hcont (a :: rest') b3 last' ?_
      rw [List.forIn_cons, Step.result_bind, hf]
      exact hrun
    · intro rest' x hx
      rw [List.append_assoc]
      refine hasked (a :: rest') x ?_
      rw [List.forIn_cons]
      exact mem_asked_bind_right hf hx

/-! ## The state of a challenge -/

/-- A step that reads the state asks what the step for that state asks. -/
theorem asked_get_bind {σ α : Type} (k : σ → Hinoki.Step σ α) (O : blake3.Tables) (s : σ) :
    asked (get >>= k) O s = asked (k s) O s := by
  rw [Hinoki.Step.asked_bind, Step.result_get]
  rfl

/-- **The state that a challenge is sampled from, with its query.** A challenge of the
exchange is the element that the answer to the sample at the exchange's transcript gives, the
transcript's history is a start of the history that the challenge leaves, and the sample's
query is the one that the challenge asks. -/
theorem pallasChallenge_state (O : blake3.Tables) {e last : Exchange} {x : Fp}
    (h : Pallas.challenge.result O e = .ok (x, last)) :
    x = pallasOfBlock (O .transcript (e.transcript.sampleQuery 64))
      ∧ e.transcript.history <+: last.transcript.history
      ∧ (⟨.transcript, e.transcript.sampleQuery 64⟩ : blake3.Query)
        ∈ asked Pallas.challenge O e := by
  rw [result_challenge, Except.ok.injEq, Prod.mk.injEq] at h
  refine ⟨h.1.symm, ?_, ?_⟩
  · rw [← h.2]
    exact List.prefix_append _ _
  · change _ ∈ [(⟨.transcript, e.transcript.sampleQuery 64⟩ : blake3.Query)]
    exact List.mem_singleton_self _

/-- The successful work check, all its queries, and the following Pallas sample. -/
theorem pallasGrind_work {O : blake3.Tables} {e last : Exchange} {x : Fp}
    (h : Pallas.grind.result O e = .ok (x, last)) :
    ∃ (nonce : UInt64) (t : Transcript),
      (e.transcript.checkCircuitWork nonce).runTables O = some t
      ∧ (∀ q ∈ (e.transcript.checkCircuitWork nonce).queries O, q ∈ asked Pallas.grind O e)
      ∧ x = pallasOfBlock (O .transcript (t.sampleQuery 64))
      ∧ t.history <+: last.transcript.history
      ∧ (⟨.transcript, t.sampleQuery 64⟩ : blake3.Query) ∈ asked Pallas.grind O e := by
  have liftQueries {α : Type} (comp : Blake3Comp α) :
      asked (liftM comp : Pallas.Step α) O e = comp.queries O := by
    induction comp with
    | pure a => rfl
    | query i input k ih => exact congrArg (List.cons _) (ih (O i input))
  have hasked : ∀ (nonce rest : List UInt8) (transcript : Transcript) (state : Exchange),
      readBytes 8 e.bytes = some (nonce, rest) →
      (liftM (e.transcript.checkCircuitWork (UInt64.ofNat (ofListLE nonce)))
        : Pallas.Step (Option Transcript)).result O e = .ok (some transcript, e) →
      (set { e with bytes := rest, transcript := transcript } : Pallas.Step PUnit).result O e
        = .ok (PUnit.unit, state) →
      ∀ x ∈ asked Pallas.challenge O state, x ∈ asked Pallas.grind O e := by
    intro nonce rest transcript state hread hlift hset x hx
    unfold Pallas.grind
    rw [asked_get_bind]
    simp only [hread]
    exact mem_asked_bind_right hlift (mem_asked_bind_right hset hx)
  unfold Pallas.grind at h
  rw [Step.result_bind, Step.result_get] at h
  dsimp only at h
  split at h
  · rename_i nonce rest hread
    obtain ⟨checked, state, hlift, h⟩ := Step.of_result_bind h
    have hlift' : (Except.ok ((e.transcript.checkCircuitWork
        (UInt64.ofNat (ofListLE nonce))).runTables O, e)
        : Except Exchange (Option Transcript × Exchange)) = .ok (checked, state) := by
      rw [← hlift]
      exact (Pallas.result_lift (O := O) _ e).symm
    rw [Except.ok.injEq, Prod.mk.injEq] at hlift'
    obtain ⟨hchecked, rfl⟩ := hlift'
    cases checked with
    | some transcript =>
      obtain ⟨_, state, hset, hchallenge⟩ := Step.of_result_bind h
      have hset' := hset
      rw [Pallas.result_set, Except.ok.injEq, Prod.mk.injEq] at hset'
      obtain ⟨hx, hgrows, hquery⟩ := pallasChallenge_state O hchallenge
      refine ⟨_, transcript, hchecked, ?_, ?_, ?_, ?_⟩
      · intro q hq
        unfold Pallas.grind
        rw [asked_get_bind]
        simp only [hread]
        apply mem_asked_bind_left
        rwa [liftQueries]
      · rw [hx, ← hset'.2]
      · rw [← hset'.2] at hgrows
        exact hgrows
      · have hmem := hasked nonce rest transcript state hread hlift hset _ hquery
        rw [← hset'.2] at hmem
        exact hmem
    | none =>
      obtain ⟨sampled, state', -, hthrow⟩ := Step.of_result_bind h
      rw [Pallas.result_throw] at hthrow
      exact absurd hthrow (by simp)
  · rw [Step.result_refuse] at h
    exact absurd h (by simp)

/-- **The state that a challenge behind a proof of work is sampled from, with its query.**
There is a state `t`, which is the exchange's transcript with the two entries of the work,
the sampled seed and the nonce, such that the challenge is the element that the answer to the
sample at `t` gives. The history of `t` is a start of the history that the step leaves, and
the sample's query is one of the step's. -/
theorem pallasGrind_state {O : blake3.Tables} {e last : Exchange} {x : Fp}
    (h : Pallas.grind.result O e = .ok (x, last)) :
    ∃ (entries : List Transcript.Entry) (t : Transcript), entries.length = 2
      ∧ t = ⟨e.transcript.context, e.transcript.history ++ entries⟩
      ∧ x = pallasOfBlock (O .transcript (t.sampleQuery 64))
      ∧ t.history <+: last.transcript.history
      ∧ (⟨.transcript, t.sampleQuery 64⟩ : blake3.Query) ∈ asked Pallas.grind O e := by
  obtain ⟨nonce, t, checked, _, hx, hto, asked⟩ := pallasGrind_work h
  obtain ⟨ht, -, -⟩ := Transcript.of_checkCircuitWork checked
  refine ⟨[.sampled ((e.transcript.sample 32).runTables O).1.toList,
    .absorbed (encodeU64 nonce.toNat)], t, rfl, ?_, hx, hto, asked⟩
  rw [ht]
  change (⟨_, _ ++ [_] ++ [_]⟩ : Transcript) = _
  rw [List.append_assoc]
  rfl

/-! ## The parts of the gate sumcheck -/

/-- The exchange of the gate sumcheck before the challenge of round `i`: the rounds before,
and the round's masked coefficients. It returns the claim before the round with the challenges
before it, and the coefficients. -/
def gateRoundPrefix (r : Relation) (claim : Affine) (i : ℕ) :
    Pallas.Step ((Affine × Array Fp) × Array Affine) :=
  gateRoundsBefore r claim i >>= fun state =>
    gateMessages r >>= fun masked => Pure.pure (state, masked)

/-- The masked coefficients of a round are recorded. -/
theorem recorded_gateMessages (r : Relation) : pallasFrame.Recorded (gateMessages r) := by
  unfold gateMessages
  pallas_recorded

/-- A round of the gate sumcheck is recorded. -/
theorem recorded_gateRound (r : Relation) (state : Affine × Array Fp) :
    pallasFrame.Recorded (gateRound r state) := by
  unfold gateRound
  refine (recorded_gateMessages r).bind fun _ => ?_
  pallas_recorded

/-- The first rounds of the gate sumcheck are recorded. -/
theorem recorded_gateRoundsBefore (r : Relation) (claim : Affine) (i : ℕ) :
    pallasFrame.Recorded (gateRoundsBefore r claim i) :=
  Frame.Recorded.forIn _ (fun _ state => recorded_gateRound r state) _

/-- The exchange of the gate sumcheck before the challenge of a round is recorded. -/
theorem recorded_gateRoundPrefix (r : Relation) (claim : Affine) (i : ℕ) :
    pallasFrame.Recorded (gateRoundPrefix r claim i) :=
  (recorded_gateRoundsBefore r claim i).bind fun _ =>
    (recorded_gateMessages r).bind fun _ => Frame.Recorded.pure _

/-- The terminal products of the gate sumcheck are recorded. -/
theorem recorded_gateProducts (r : Relation) (state : Affine × Array Fp) :
    pallasFrame.Recorded (gateProducts r state) := by
  unfold gateProducts Pallas.terminalProducts
  pallas_recorded

/-! ## The rounds, as what the exchange ran -/

section Rounds

variable {O : blake3.Tables} {r : Relation}

/-- **Round `i` of the gate sumcheck, as the exchange ran it** from `e`, for the claim `claim`.
The part of the gate sumcheck before the round's challenge accepted: `state` is the claim
before the round with the challenges before it, and `masked` are the round's coefficients. The
challenge `x` is the one that the state after them gives, behind its proof of work. Its
queries are among `queries`, and the history after it is a start of the history of `last`. -/
def GateRoundRan (r : Relation) (claim : Affine) (O : blake3.Tables) (e last : Exchange)
    (queries : List blake3.Query) (i : ℕ) (state : Affine × Array Fp) (masked : Array Affine)
    (x : Fp) : Prop :=
  ∃ mid after : Exchange,
    (gateRoundPrefix r claim i).result O e = .ok ((state, masked), mid)
      ∧ Pallas.grind.result O mid = .ok (x, after)
      ∧ after.transcript.history <+: last.transcript.history
      ∧ (∀ q ∈ asked Pallas.grind O mid, q ∈ queries)
      ∧ state.2.size = i ∧ masked.size = r.gateDegree

/-- A round that the exchange ran, for a later state and more queries. -/
theorem GateRoundRan.mono {claim : Affine} {e last last' : Exchange}
    {queries queries' : List blake3.Query} {i : ℕ} {state : Affine × Array Fp}
    {masked : Array Affine} {x : Fp}
    (h : GateRoundRan r claim O e last queries i state masked x)
    (hlast : last.transcript.history <+: last'.transcript.history)
    (hqueries : ∀ q ∈ queries, q ∈ queries') :
    GateRoundRan r claim O e last' queries' i state masked x := by
  obtain ⟨mid, after, hran, hgrind, hafter, hasked, hsize, hmasked⟩ := h
  exact ⟨mid, after, hran, hgrind, hafter.trans hlast, fun q hq => hqueries q (hasked q hq),
    hsize, hmasked⟩

/-- **The rounds of the gate sumcheck are sound, with the round that went wrong as what the
exchange ran.** Fix the pads and the honest side of a sumcheck of a sum, with at least `n`
rounds. If the claim after the first `n` rounds of the gate sumcheck has, at the pads, the true
value after their challenges, then *either* the claim that the rounds took has the true value,
*or* for some round: the challenge that the exchange sampled is a point where the polynomial
that the round sent agrees with the honest one without being it. The polynomial is the one of
the claim before the round and of the round's masked coefficients, as the exchange had and read
them. -/
theorem gateRoundsBefore_sound {d : ℕ} (S : Sumcheck Fp d) (hS : S.IsSum) (pads : ℕ → Fp)
    {claim : Affine} {n : ℕ} (hn : n ≤ S.rounds) {e last : Exchange}
    {found : Affine × Array Fp}
    (h : (gateRoundsBefore r claim n).result O e = .ok (found, last))
    (hfound : found.1.eval pads = S.claim found.2.toList) :
    claim.eval pads = S.claim []
      ∨ ∃ i < n, ∃ (state : Affine × Array Fp) (masked : Array Affine) (x : Fp),
        GateRoundRan r claim O e last (asked (gateRoundsBefore r claim n) O e) i state masked x
          ∧ r.gateCoordinate x ∈ agreeSet
            (Pallas.sentPolynomial (state.1.eval pads) (masked.toList.map (·.eval pads)))
            (S.poly state.2.toList) := by
  have hloop := result_forIn_cut (O := O)
    (P := fun k (b : Affine × Array Fp) (s : Exchange) => b.2.size = k
      ∧ (b.1.eval pads = S.claim b.2.toList → claim.eval pads = S.claim []
        ∨ ∃ i < k, ∃ (state : Affine × Array Fp) (masked : Array Affine) (x : Fp),
          GateRoundRan r claim O e s (asked (gateRoundsBefore r claim n) O e) i state masked x
            ∧ r.gateCoordinate x ∈ agreeSet
              (Pallas.sentPolynomial (state.1.eval pads) (masked.toList.map (·.eval pads)))
              (S.poly state.2.toList)))
    (fun _ state => gateRound r state) (List.range' 0 n) ?_ ?_ h
  · rw [List.length_range'] at hloop
    exact hloop.2 hfound
  · intro k hk b s res s' ⟨hsize, hsound⟩ hbefore hturn hasks
    rw [List.length_range'] at hk
    have hbefore' : (gateRoundsBefore r claim k).result O e = .ok (b, s) := by
      rw [List.take_range'_of_length_ge hk.le] at hbefore
      exact hbefore
    obtain ⟨masked, mid, x, hmessages, hgrind, rfl⟩ := of_gateRound hturn
    have hgrows : s.transcript.history <+: s'.transcript.history :=
      ((recorded_gateRound r b).grows O s _ s' hturn).2
    refine ⟨_, rfl, by rw [Array.size_push, hsize], fun hnext => ?_⟩
    dsimp only at hnext
    rw [Pallas.eval_roundClaim, Array.toList_push] at hnext
    have hrs : b.2.toList.length < S.rounds := by
      rw [Array.length_toList, hsize]
      omega
    rcases S.round_of_sum hS hrs (Pallas.sentPolynomial_zero_add_one _ _) hnext with
      hclaim | hmem
    · rcases hsound hclaim with hfirst | ⟨i, hi, state, masked', x', hran, hx'⟩
      · exact .inl hfirst
      · exact .inr ⟨i, by omega, state, masked', x', hran.mono hgrows fun _ hq => hq, hx'⟩
    · refine .inr ⟨k, by omega, b, masked, x, ⟨mid, s', ?_, hgrind, List.prefix_refl _,
        fun q hq => hasks q ?_, hsize, (of_gateMessages hmessages).2⟩, hmem⟩
      · unfold gateRoundPrefix
        rw [Step.result_bind, hbefore']
        dsimp only
        rw [Step.result_bind, hmessages]
        rfl
      · unfold gateRound
        exact mem_asked_bind_right hmessages (mem_asked_bind_left hq)
  · exact ⟨rfl, fun hfirst => .inl hfirst⟩

end Rounds

/-! ## The set of a round -/

open Pallas in
/-- **The set of a round of the gate sumcheck**, for the values of the slots, the pads, the
batch, the claim before the round, the challenges of the rounds before and the round's masked
coefficients: the points where the polynomial that the round sent agrees with the round's
polynomial of the gate's tables without being it. -/
noncomputable def gateRoundSetAt (r : Relation) (batch : Batch)
    (tables : Relation.Selection → SelectionTables) (slots pads : ℕ → Fp) (claim : Affine)
    (earlier : List Fp) (masked : Array Affine) : Finset Fp :=
  agreeSet (sentPolynomial (claim.eval pads) (masked.toList.map (·.eval pads)))
    ((tablesSumcheck r.gateRounds r.gateDegree (gateTables r batch.equations tables slots)
      (length_le_gateDegree r batch.equations tables slots)).poly earlier)

open Pallas in
/-- **A round's set has at most as many elements as the degree of the gate sumcheck**, for a
round of the sumcheck with at most that many masked coefficients. -/
theorem card_gateRoundSetAt_le (r : Relation) (batch : Batch)
    (tables : Relation.Selection → SelectionTables) (slots pads : ℕ → Fp) (claim : Affine)
    {earlier : List Fp} (hearlier : earlier.length < r.gateRounds) {masked : Array Affine}
    (hmasked : masked.size ≤ r.gateDegree) :
    (gateRoundSetAt r batch tables slots pads claim earlier masked).card ≤ r.gateDegree :=
  Sumcheck.card_agreeSet_poly_le _ hearlier
    (natDegree_sentPolynomial_le _ _ (le_trans (by norm_num) (two_le_gateDegree r))
      (by rw [List.length_map, Array.length_toList]; exact hmasked))

end PQZcash.Hinoki.Composition
