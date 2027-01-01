module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.RingSwitch.Plays

@[expose] public section

/-!
# Which states a lead of the sixth stage leads to, decided by a replay

`Blocks.accept` of a family asks whether some run of its lead, against some oracles and from
some exchange, leaves the state (`Reach`, `Lead`). For a lead that plays back from its entries
(`Plays.lean`), that is decided by one run: against the oracles of the state's history
(`canon`), from the exchange rebuilt from the state (`startOf`): the history without the lead's
entries, a stream of the bytes that the lead read and then what follows, and a width of a nonce,
of which both are tried.

* `plainTest`: a run of the lead leaves the state (`plainTest_iff`), for a block with no proof of
  work. `plainReach?` gives the decoded data of the state where the test passes
  (`plainReach?_iff`).
* `workTest`: a run of the lead leaves the transcript before the nonce, and the block behind the
  proof of work runs after it with that nonce (`workTest_iff`), for a block behind a proof of
  work. The stream after the lead holds the nonce, in the width that is tried; the work passes
  against `canon`, which answers it with zeros, if it passed against any oracles.
  `workReach?` gives the decoded data (`workReach?_iff`).

So the replays of the six leads that play, `gatesReach?`, `productReach?`, `tauReach?`,
`joinReach?`, `fourReach?` and `seedLead?`, have the lemmas that `Blocks.acceptOf_eq_ofWork` and
`weightsAcceptOf_eq` take, and the computed twins of the five families and of the weights agree
with `Blocks.accept` and `weightsAccept` with no hypothesis.
-/

namespace PQZcash.Hinoki.Composition.RingSwitchTie

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec
open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.RingSwitch PQZcash.Hinoki.RingSwitch.Join
open PQZcash.Hinoki.RingSwitch.Gates PQZcash.Hinoki.RingSwitch.Packing
open PQZcash.Hinoki.Encoding (bitzNonce)
open PQZcash.Hinoki.Bitz (nonceWidth)

variable {π δ : Type}

/-! ## The exchange that a lead ran from -/

/-- **The exchange that a lead of `n` entries ran from, rebuilt from the transcript `t` that it
left**: the history without the last `n` entries, the bytes that the lead read of them in the
width `compact`, and then `rest`. -/
def startOf (n : ℕ) (consume : Bool → List Transcript.Entry → List UInt8) (compact : Bool)
    (t : Transcript) (rest : List UInt8) : Bitz.Exchange :=
  { transcript := { context := t.context, history := t.history.take (t.history.length - n) }
    bytes := consume compact (lastEntries n t) ++ rest
    compactWork := compact }

/-- Whether the lead, for the parameter `paramOf t`, run against the oracles `tables t` from the
exchange rebuilt from `t`, is accepted and leaves `t`. -/
def leaves (lead : π → Bitz.Step δ) (n : ℕ) (consume : Bool → List Transcript.Entry → List UInt8)
    (tables : Transcript → blake3.Tables) (paramOf : Transcript → π) (compact : Bool)
    (t : Transcript) (rest : List UInt8) : Bool :=
  match (lead (paramOf t)).result (tables t) (startOf n consume compact t rest) with
  | .ok (_, e) => decide (e.transcript = t)
  | .error _ => false

/-- The last entries of a history that ends with them. -/
theorem lastEntries_of_append {t : Transcript} {front entries : List Transcript.Entry}
    (h : t.history = front ++ entries) : lastEntries entries.length t = entries := by
  rw [lastEntries, h, List.length_append, Nat.add_sub_cancel, List.drop_left]

/-- The history before the last entries of a history that ends with them. -/
theorem take_of_append {t : Transcript} {front entries : List Transcript.Entry}
    (h : t.history = front ++ entries) :
    t.history.take (t.history.length - entries.length) = front := by
  rw [h, List.length_append, Nat.add_sub_cancel, List.take_left]

/-- A run that the test accepts. -/
theorem exists_of_leaves {lead : π → Bitz.Step δ} {n : ℕ}
    {consume : Bool → List Transcript.Entry → List UInt8} {tables : Transcript → blake3.Tables}
    {paramOf : Transcript → π} {compact : Bool} {t : Transcript}
    {rest : List UInt8} (h : leaves lead n consume tables paramOf compact t rest = true) :
    ∃ d e, (lead (paramOf t)).result (tables t) (startOf n consume compact t rest) = .ok (d, e)
      ∧ e.transcript = t := by
  unfold leaves at h
  split at h
  · rename_i d e hrun
    exact ⟨d, e, hrun, of_decide_eq_true h⟩
  · cases h

/-- The test accepts a run that leaves `t`. -/
theorem leaves_of_result {lead : π → Bitz.Step δ} {n : ℕ}
    {consume : Bool → List Transcript.Entry → List UInt8} {tables : Transcript → blake3.Tables}
    {paramOf : Transcript → π} {compact : Bool} {t : Transcript}
    {rest : List UInt8} {d : δ} {e : Bitz.Exchange}
    (h : (lead (paramOf t)).result (tables t) (startOf n consume compact t rest) = .ok (d, e))
    (ht : e.transcript = t) : leaves lead n consume tables paramOf compact t rest = true := by
  unfold leaves
  rw [h]
  exact decide_eq_true ht

/-- **A run of a lead that plays is the run from the exchange rebuilt from the transcript that
it left**, against the oracles of that transcript's history, with any rest of the stream. -/
theorem result_startOf {n : ℕ} {consume : Bool → List Transcript.Entry → List UInt8}
    {spell : List Transcript.Entry → δ} {lead : Unit → Bitz.Step δ}
    (hspells : Spells n spell lead) (hplays : Plays n consume (lead ())) {O : blake3.Tables}
    {first e : Bitz.Exchange} {d : δ} (hrun : (lead ()).result O first = .ok (d, e))
    (hctx : OrdinaryContext e.transcript.context) (rest : List UInt8) :
    (lead ()).result (canon e.transcript.history)
        (startOf n consume first.compactWork e.transcript rest)
      = .ok (d, { e with bytes := rest }) := by
  obtain ⟨_, _, hadded₀, _⟩ := hspells () O first d e hrun
  have hctx₀ : OrdinaryContext first.transcript.context := by
    rw [← hadded₀.context]
    exact hctx
  obtain ⟨entries, hlength, hadded, -, -, hreplay⟩ := hplays O first d e hrun
  have hlast := lastEntries_of_append hadded.history
  have htake := take_of_append hadded.history
  rw [hlength] at hlast htake
  have hstart : startOf n consume first.compactWork e.transcript rest
      = { first with bytes := consume first.compactWork entries ++ rest } := by
    unfold startOf
    rw [hlast, htake, hadded.context]
  rw [hstart]
  exact hreplay hctx₀ _ (List.prefix_refl _) _ rfl rest

/-- **What a test needs of a lead.** The entries spell its data; every accepted run adds `n`
entries, keeps the width of a nonce and read `consume` of them off its stream; the oracles
`tables t` answer the transcript as those of `t`'s history; and a run that leaves `t` from an
ordinary context is also, for the parameter `paramOf t`, the run against `tables t` from the
exchange rebuilt from `t` with any rest of the stream, with the same data. -/
structure LeadReplay (lead : π → Bitz.Step δ) (n : ℕ)
    (consume : Bool → List Transcript.Entry → List UInt8) (spell : List Transcript.Entry → δ)
    (tables : Transcript → blake3.Tables) (paramOf : Transcript → π) : Prop where
  /-- The entries spell the data. -/
  spells : Spells n spell lead
  /-- What a run adds and reads. -/
  moves : ∀ (p : π) (O : blake3.Tables) (e : Bitz.Exchange) (a : δ) (last : Bitz.Exchange),
    (lead p).result O e = .ok (a, last) →
      ∃ entries : List Transcript.Entry, entries.length = n ∧ Added e last entries
        ∧ last.compactWork = e.compactWork ∧ e.bytes = consume e.compactWork entries ++ last.bytes
  /-- The oracles answer the transcript as those of the history. -/
  transcript : ∀ t : Transcript, (tables t) .transcript = canon t.history .transcript
  /-- The replay. -/
  replay : ∀ (O : blake3.Tables) (p : π) (first e : Bitz.Exchange) (d : δ),
    OrdinaryContext e.transcript.context → (lead p).result O first = .ok (d, e) →
      ∀ rest : List UInt8, (lead (paramOf e.transcript)).result (tables e.transcript)
        (startOf n consume first.compactWork e.transcript rest) = .ok (d, { e with bytes := rest })

/-- **A lead without a parameter that plays has its replay against `canon`.** -/
theorem LeadReplay.ofPlays {n : ℕ} {consume : Bool → List Transcript.Entry → List UInt8}
    {spell : List Transcript.Entry → δ} {lead : Unit → Bitz.Step δ}
    (hspells : Spells n spell lead) (hplays : Plays n consume (lead ())) :
    LeadReplay lead n consume spell (fun t => canon t.history) (fun _ => ()) where
  spells := hspells
  moves p O e a last h := by
    cases p
    obtain ⟨entries, hlength, hadded, hwidth, hbytes, -⟩ := hplays O e a last h
    exact ⟨entries, hlength, hadded, hwidth, hbytes⟩
  transcript _ := rfl
  replay O p first e d hctx hrun rest := by
    cases p
    exact result_startOf hspells hplays hrun hctx rest

/-- **The run from a rebuilt exchange that leaves `t` leaves the rest of the stream** and the
width of a nonce that was tried. -/
theorem leaves_bytes {n : ℕ} {consume : Bool → List Transcript.Entry → List UInt8}
    {spell : List Transcript.Entry → δ} {lead : π → Bitz.Step δ}
    {tables : Transcript → blake3.Tables} {paramOf : Transcript → π}
    (h : LeadReplay lead n consume spell tables paramOf) {compact : Bool} {t : Transcript}
    {rest : List UInt8} {d : δ} {e : Bitz.Exchange}
    (hrun : (lead (paramOf t)).result (tables t) (startOf n consume compact t rest) = .ok (d, e))
    (ht : e.transcript = t) : e.bytes = rest ∧ e.compactWork = compact := by
  obtain ⟨entries, hlength, hadded, hwidth, hbytes⟩ := h.moves _ _ _ d e hrun
  have hlast : lastEntries n t = entries := by
    rw [← hlength]
    apply lastEntries_of_append
    rw [← ht]
    exact hadded.history
  have hbytes' : consume compact entries ++ rest = consume compact entries ++ e.bytes :=
    calc consume compact entries ++ rest = (startOf n consume compact t rest).bytes := by
          rw [← hlast]; rfl
      _ = consume compact entries ++ e.bytes := hbytes
  exact ⟨(List.append_cancel_left hbytes').symm, hwidth⟩

/-! ## Blocks with no proof of work -/

/-- **Whether a run of the lead leaves the state**, decided by the replay: the state is in the
context of the ring switch, and the lead, replayed from the exchange rebuilt from it in one of
the two widths of a nonce, leaves it. -/
def plainTest (lead : π → Bitz.Step δ) (n : ℕ)
    (consume : Bool → List Transcript.Entry → List UInt8) (tables : Transcript → blake3.Tables)
    (paramOf : Transcript → π) (s : Transcript) : Bool :=
  decide (s.context = .ringSwitch)
    && (leaves lead n consume tables paramOf false s []
      || leaves lead n consume tables paramOf true s [])

section Replay

variable {n : ℕ} {consume : Bool → List Transcript.Entry → List UInt8}
  {spell : List Transcript.Entry → δ} {lead : π → Bitz.Step δ}
  {tables : Transcript → blake3.Tables} {paramOf : Transcript → π}

/-- **The replay decides the runs of a lead that leave a state.** -/
theorem plainTest_iff (h : LeadReplay lead n consume spell tables paramOf) (s : Transcript) :
    plainTest lead n consume tables paramOf s = true
      ↔ ∃ i : Lead lead, i.exchange.transcript = s := by
  unfold plainTest
  rw [Bool.and_eq_true, decide_eq_true_iff, Bool.or_eq_true]
  constructor
  · rintro ⟨hctx, hleaves⟩
    have hone : ∀ compact, leaves lead n consume tables paramOf compact s [] = true →
        ∃ i : Lead lead, i.exchange.transcript = s := by
      intro compact hl
      obtain ⟨d, e, hrun, he⟩ := exists_of_leaves hl
      exact ⟨⟨tables s, paramOf s, _, d, e, hrun, by rw [he]; exact hctx⟩, he⟩
    rcases hleaves with hl | hl
    · exact hone false hl
    · exact hone true hl
  · rintro ⟨⟨O, p, first, d, e, hrun, hstage⟩, rfl⟩
    refine ⟨hstage, ?_⟩
    have hctx : OrdinaryContext e.transcript.context := by rw [hstage]; decide
    have hl := leaves_of_result (h.replay O p first e d hctx hrun []) rfl
    cases hc : first.compactWork
    · rw [hc] at hl; exact Or.inl hl
    · rw [hc] at hl; exact Or.inr hl

end Replay

/-- **The data of the run of a lead that leaves a state**, if there is one: the test, and the
data read from the state's last entries. -/
def plainReach? (lead : π → Bitz.Step δ) (n : ℕ)
    (consume : Bool → List Transcript.Entry → List UInt8) (spell : List Transcript.Entry → δ)
    (tables : Transcript → blake3.Tables) (paramOf : Transcript → π) (s : Transcript) :
    Option δ :=
  if plainTest lead n consume tables paramOf s then some (spell (lastEntries n s)) else none

section Replay

variable {n : ℕ} {consume : Bool → List Transcript.Entry → List UInt8}
  {spell : List Transcript.Entry → δ} {lead : π → Bitz.Step δ}
  {tables : Transcript → blake3.Tables} {paramOf : Transcript → π}

/-- **The replay of a plain block finds the data of exactly the runs that leave the state.** -/
theorem plainReach?_iff (h : LeadReplay lead n consume spell tables paramOf) (s : Transcript)
    (d : δ) :
    plainReach? lead n consume spell tables paramOf s = some d
      ↔ ∃ i : Lead lead, i.exchange.transcript = s ∧ i.data = d := by
  unfold plainReach?
  split
  · rename_i ht
    obtain ⟨i, hi⟩ := (plainTest_iff h s).mp ht
    rw [Option.some.injEq]
    constructor
    · rintro rfl
      refine ⟨i, hi, ?_⟩
      rw [← hi]
      exact (h.spells.decode_lead i).symm
    · rintro ⟨j, hj, rfl⟩
      rw [← hj]
      exact h.spells.decode_lead j
  · rename_i ht
    refine ⟨(fun hnone => by cases hnone), ?_⟩
    rintro ⟨j, hj, -⟩
    exact absurd ((plainTest_iff h s).mpr ⟨j, hj⟩) ht

end Replay

/-! ## Blocks behind a proof of work -/

/-- The nonce that a state behind a proof of work absorbed last. -/
def nonceOf (s : Transcript) : UInt64 :=
  UInt64.ofNat (ofListLE (s.history.getLastD (.absorbed [])).payload)

/-- The nonce of a state after a proof of work is its nonce. -/
theorem nonceOf_afterWork (t : Transcript) (nonce : UInt64) :
    nonceOf (afterWork t nonce) = nonce := by
  have hlt : nonce.toNat < 256 ^ 8 := lt_of_lt_of_eq nonce.toNat_lt (by norm_num)
  simp only [nonceOf, afterWork, Transcript.absorb, List.getLastD_concat,
    Transcript.Entry.payload, encodeU64]
  rw [ofListLE_toListLE_of_lt hlt, UInt64.ofNat_toNat]

/-- The bytes of a nonce on the stream, in a width. -/
def nonceBytes (compact : Bool) (nonce : UInt64) : List UInt8 :=
  toListLE (nonceWidth compact) nonce.toNat

/-- **A block of challenges is its nonce and then its samples.** -/
theorem result_challenge {count : ℕ} (hcount : count ≠ 0) (O : blake3.Tables)
    (e : Bitz.Exchange) :
    (Bitz.challenge count).result O e
      = (bitzNonce (arity (3 * count)) >>= fun _ => Bitz.fields count).result O e := by
  unfold Bitz.challenge bitzNonce
  simp only [hcount, ↓reduceIte]
  rw [Step.result_bind, Step.result_get, Step.result_bind, Step.result_bind, Step.result_get]
  dsimp only
  cases readBytes (if e.compactWork = true then 2 else 8) e.bytes with
  | none => rfl
  | some p =>
    obtain ⟨nonce, rest⟩ := p
    simp only [Step.result_bind, RingSwitch.result_lift]
    cases (e.transcript.checkWork (arity (3 * count))
      (UInt64.ofNat (ofListLE nonce))).runTables O <;> rfl

/-- **What an accepted nonce did**: it read bytes of its width, and the work on their integer
passed and gave the transcript after. -/
theorem of_bitzNonce_work {O : blake3.Tables} {bits : ℕ} {e last : Bitz.Exchange} {u : Unit}
    (h : (bitzNonce bits).result O e = .ok (u, last)) :
    ∃ nonce rest, e.bytes = nonce ++ rest ∧ nonce.length = nonceWidth e.compactWork
      ∧ (e.transcript.checkWork bits (UInt64.ofNat (ofListLE nonce))).runTables O
        = some last.transcript
      ∧ last = { e with bytes := rest, transcript := last.transcript } := by
  unfold bitzNonce at h
  rw [Step.result_bind, Step.result_get] at h
  dsimp only at h
  split at h
  · rename_i nonce rest hread
    obtain ⟨checked, state, hlift, h⟩ := Step.of_result_bind h
    rw [RingSwitch.result_lift, Except.ok.injEq, Prod.mk.injEq] at hlift
    obtain ⟨hchecked, rfl⟩ := hlift
    cases checked with
    | some t =>
      change (set _ : Bitz.Step PUnit).result O e = _ at h
      have hset : (set { e with bytes := rest, transcript := t } : Bitz.Step PUnit).result O e
          = .ok (⟨⟩, { e with bytes := rest, transcript := t }) := rfl
      rw [hset, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      obtain ⟨hbytes, hlength⟩ := eq_append_of_readBytes hread
      exact ⟨nonce, rest, hbytes, hlength, hchecked, rfl⟩
    | none =>
      rw [RingSwitch.result_throw] at h
      exact absurd h (by simp)
  · rw [Step.result_refuse] at h
    exact absurd h (by simp)

/-- **A nonce on the stream whose work passes is accepted.** -/
theorem result_bitzNonce {O : blake3.Tables} {bits : ℕ} {e : Bitz.Exchange}
    {nonce rest : List UInt8} {t' : Transcript} (hbytes : e.bytes = nonce ++ rest)
    (hlength : nonce.length = nonceWidth e.compactWork)
    (hcheck : (e.transcript.checkWork bits (UInt64.ofNat (ofListLE nonce))).runTables O
      = some t') :
    (bitzNonce bits).result O e = .ok ((), { e with bytes := rest, transcript := t' }) := by
  unfold bitzNonce
  rw [Step.result_bind, Step.result_get]
  dsimp only
  have hwidth : (if e.compactWork = true then 2 else 8) = nonceWidth e.compactWork := rfl
  rw [hbytes, hwidth, ← hlength, readBytes_append, Step.result_bind, RingSwitch.result_lift,
    hcheck]
  rfl

/-- Two blocks sampled after proofs of work on one transcript are after the same nonce. -/
theorem nonce_eq_of_afterBlock {O : blake3.Tables} {t : Transcript} {nonce nonce' : UInt64}
    {count : ℕ}
    (h : afterBlock O (afterWork t nonce) count = afterBlock O (afterWork t nonce') count) :
    nonce = nonce' := by
  have hhistory := congrArg Transcript.history h
  rw [BitzTie.history_afterBlock, BitzTie.history_afterBlock] at hhistory
  obtain ⟨hfront, -⟩ := List.append_inj hhistory (by simp [afterWork, Transcript.absorb])
  have hwork : afterWork t nonce = afterWork t nonce' := by
    show { t with history := t.history ++ [Transcript.Entry.absorbed (encodeU64 nonce.toNat)] }
      = { t with history := t.history ++ [Transcript.Entry.absorbed (encodeU64 nonce'.toNat)] }
    have hfront' : t.history ++ [Transcript.Entry.absorbed (encodeU64 nonce.toNat)]
        = t.history ++ [Transcript.Entry.absorbed (encodeU64 nonce'.toNat)] := hfront
    rw [hfront']
  exact (afterWork_inj hwork).2

/-- Whether the lead, replayed in the width `compact` with the nonce on the stream after it,
leaves `t`, and the nonce reads back in that width. -/
def workLeaves (lead : π → Bitz.Step δ) (n : ℕ)
    (consume : Bool → List Transcript.Entry → List UInt8) (tables : Transcript → blake3.Tables)
    (paramOf : Transcript → π) (compact : Bool) (t : Transcript) (nonce : UInt64) : Bool :=
  decide (UInt64.ofNat (ofListLE (nonceBytes compact nonce)) = nonce)
    && leaves lead n consume tables paramOf compact t (nonceBytes compact nonce)

/-- **Whether a run of the lead, and a block of `count` challenges behind a proof of work after
it, lead to the state**, decided by the replay: the state is a transcript after a proof of work,
in the context of the ring switch; the work passes against the oracles of its history; and the
lead, replayed in one of the two widths with the nonce on the stream after it, leaves the
transcript before the nonce. -/
def workTest (count : ℕ) (lead : π → Bitz.Step δ) (n : ℕ)
    (consume : Bool → List Transcript.Entry → List UInt8) (tables : Transcript → blake3.Tables)
    (paramOf : Transcript → π) (s : Transcript) : Bool :=
  decide (count ≠ 0) && decide (s = afterWork (beforeWork s) (nonceOf s))
    && decide ((beforeWork s).context = .ringSwitch)
    && (((beforeWork s).checkWork (arity (3 * count)) (nonceOf s)).runTables
      (canon (beforeWork s).history)).isSome
    && (workLeaves lead n consume tables paramOf false (beforeWork s) (nonceOf s)
      || workLeaves lead n consume tables paramOf true (beforeWork s) (nonceOf s))

/-- **The data of the run that leads to a state behind a proof of work**, if there is one: the
test, and the data read from the entries before the nonce. -/
def workReach? (count : ℕ) (lead : π → Bitz.Step δ) (n : ℕ)
    (consume : Bool → List Transcript.Entry → List UInt8) (spell : List Transcript.Entry → δ)
    (tables : Transcript → blake3.Tables) (paramOf : Transcript → π) (s : Transcript) :
    Option δ :=
  if workTest count lead n consume tables paramOf s then
    some (spell (lastEntries n (beforeWork s)))
  else none

section Replay

variable {count n : ℕ} {consume : Bool → List Transcript.Entry → List UInt8}
  {spell : List Transcript.Entry → δ} {lead : π → Bitz.Step δ}
  {tables : Transcript → blake3.Tables} {paramOf : Transcript → π}

/-- **The replay decides the runs that lead to a state behind a proof of work.** -/
theorem workTest_iff (h : LeadReplay lead n consume spell tables paramOf) (s : Transcript) :
    workTest count lead n consume tables paramOf s = true
      ↔ ∃ i : Reach count lead, afterWork i.exchange.transcript i.nonce = s := by
  unfold workTest
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Option.isSome_iff_exists]
  constructor
  · rintro ⟨⟨⟨⟨hcount, hs⟩, hctx⟩, t', hcheck⟩, hleaves⟩
    have hcheck' : ((beforeWork s).checkWork (arity (3 * count)) (nonceOf s)).runTables
        (tables (beforeWork s)) = some t' := by
      rw [runTables_checkWork_congr (h.transcript _)]
      exact hcheck
    have hone : ∀ compact,
        workLeaves lead n consume tables paramOf compact (beforeWork s) (nonceOf s) = true →
          ∃ i : Reach count lead, afterWork i.exchange.transcript i.nonce = s := by
      intro compact hl
      rw [workLeaves, Bool.and_eq_true, decide_eq_true_eq] at hl
      obtain ⟨hread, hl⟩ := hl
      obtain ⟨d, e, hrun, he⟩ := exists_of_leaves hl
      obtain ⟨hbytes, hwidth⟩ := leaves_bytes h hrun he
      have hnonce : (bitzNonce (arity (3 * count))).result (tables (beforeWork s)) e
          = .ok ((), { e with bytes := [], transcript := t' }) := by
        refine result_bitzNonce (nonce := nonceBytes compact (nonceOf s))
          (by rw [hbytes, List.append_nil]) (by rw [hwidth, nonceBytes, length_toListLE]) ?_
        rw [he, hread]
        exact hcheck'
      have ht' : t' = afterWork (beforeWork s) (nonceOf s) := (Transcript.of_checkWork hcheck).1
      have hchallenge := result_challenge hcount (tables (beforeWork s)) e
      rw [Step.result_bind, hnonce] at hchallenge
      dsimp only at hchallenge
      rw [result_fields] at hchallenge
      refine ⟨⟨tables (beforeWork s), paramOf (beforeWork s), _, d, e, hrun, nonceOf s, _, _,
        hchallenge, ?_, by rw [he]; exact hctx⟩, ?_⟩
      · show afterBlock _ t' count
          = afterBlock _ (afterWork e.transcript (nonceOf s)) count
        rw [ht', he]
      · show afterWork e.transcript (nonceOf s) = s
        rw [he]
        exact hs.symm
    rcases hleaves with hl | hl
    · exact hone false hl
    · exact hone true hl
  · rintro ⟨⟨O, p, first, d, e, hrun, nonce, block, last, hsampled, hleft, hstage⟩, rfl⟩
    have hcount : count ≠ 0 := by
      rintro rfl
      rw [Bitz.challenge, ite_eq_left rfl, Step.result_pure, Except.ok.injEq,
        Prod.mk.injEq] at hsampled
      obtain ⟨-, rfl⟩ := hsampled
      have hlength := congrArg (fun t : Transcript => t.history.length) hleft
      simp [afterBlock, afterWork, Transcript.absorb] at hlength
    rw [result_challenge hcount] at hsampled
    obtain ⟨u, mid, hn, hf⟩ := Step.of_result_bind hsampled
    obtain ⟨x, rest, hbytes, hlength, hcheck, hmid⟩ := of_bitzNonce_work hn
    rw [result_fields, Except.ok.injEq, Prod.mk.injEq] at hf
    have hmidt : mid.transcript = afterWork e.transcript (UInt64.ofNat (ofListLE x)) :=
      (Transcript.of_checkWork hcheck).1
    have hnonce : nonce = UInt64.ofNat (ofListLE x) := by
      apply nonce_eq_of_afterBlock (O := O) (t := e.transcript) (count := count)
      rw [← hleft, ← hf.2, ← hmidt]
    have hctx : OrdinaryContext e.transcript.context := by rw [hstage]; decide
    obtain ⟨_, -, -, hwidth, -⟩ := h.moves p O first d e hrun
    have hle : x.length ≤ 8 := by
      rw [hlength, nonceWidth]
      split <;> norm_num
    have hlt : ofListLE x < 2 ^ 64 :=
      (ofListLE_lt x).trans_le ((Nat.pow_le_pow_right (by norm_num) hle).trans_eq (by norm_num))
    have hx : nonceBytes e.compactWork nonce = x := by
      rw [nonceBytes, hnonce, UInt64.toNat_ofNat_of_lt' hlt, ← hlength, toListLE_ofListLE]
    rw [beforeWork_afterWork, nonceOf_afterWork]
    refine ⟨⟨⟨⟨hcount, rfl⟩, hstage⟩, _, runTables_checkWork_canon (hnonce ▸ hcheck) _⟩, ?_⟩
    have hleaves :
        workLeaves lead n consume tables paramOf e.compactWork e.transcript nonce = true := by
      rw [workLeaves, Bool.and_eq_true, decide_eq_true_eq, hx]
      refine ⟨hnonce.symm, ?_⟩
      have hr := h.replay O p first e d hctx hrun x
      rw [← hwidth] at hr
      exact leaves_of_result hr rfl
    cases hc : e.compactWork
    · rw [hc] at hleaves; exact Or.inl hleaves
    · rw [hc] at hleaves; exact Or.inr hleaves

/-- **The replay of a block behind a proof of work finds the data of exactly the runs that lead
to the state.** -/
theorem workReach?_iff (h : LeadReplay lead n consume spell tables paramOf) (s : Transcript)
    (d : δ) :
    workReach? count lead n consume spell tables paramOf s = some d
      ↔ ∃ i : Reach count lead, afterWork i.exchange.transcript i.nonce = s ∧ i.data = d := by
  unfold workReach?
  split
  · rename_i ht
    obtain ⟨i, hi⟩ := (workTest_iff h s).mp ht
    rw [Option.some.injEq]
    constructor
    · rintro rfl
      refine ⟨i, hi, ?_⟩
      rw [← hi]
      exact (h.spells.decode_reach i).symm
    · rintro ⟨j, hj, rfl⟩
      rw [← hj]
      exact h.spells.decode_reach j
  · rename_i ht
    refine ⟨(fun hnone => by cases hnone), ?_⟩
    rintro ⟨j, hj, -⟩
    exact absurd ((workTest_iff h s).mpr ⟨j, hj⟩) ht

end Replay

end PQZcash.Hinoki.Composition.RingSwitchTie
