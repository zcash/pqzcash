module

public import PQZcash.Hinoki.Soundness.Composition.Positions
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.Level
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.Ties

@[expose] public section

/-!
# The class and the tie of the positions of a level's queries

The opening's step says that the positions of a level's queries are all in their set
(`Untied`), a set of positions of the analysis (`Beep.Sets.positions`). The verifier
samples the positions behind a proof of work, one after another, until enough are distinct.
This file gives that way of going wrong its class in the composition, with the round's term,
and its tie.

## The class

* `positionsSet read tier log d` is the set of positions of a level, for a reading of the
  log and what a state of the opening's transcript fixes. It has `Tier.agreement` positions at
  most (`card_positionsSet_le`), by `Beep.Join.setsOf_bounded`.
* `queriesWay read tier parse attempts` is the class: the test of the positions
  (`positionsTest`) behind the proof of work of the queries passes, for the set of the state
  that the positions are sampled from. Its term is `roundTerm p (.queries tier)`, the term of
  the round in `Counts.opening`, with the work of the queries.
* `queriesWay_le` bounds its chance by the number of queries times that term, for a work of 64
  bits at most and a number of positions that divides `2 ^ 128`.

## The tie

* `positionsTest_of_positions`: an accepted run of the verifier's sampling (`Beep.positions`)
  is the test. The test says what it is asked of the positions that the run found, and asks
  queries that the run asked.
* `positioned_of_queries`: an accepted run of a level's queries (`Beep.queries`) asked for the
  digest of the transcript and for the work, which passed, and then ran the test from the
  transcript after the nonce (`Positioned`). The rows that it opened are at the positions
  that it found.
* `queried_of_ran`: in an accepted exchange, each level's queries ran so from the level's
  station, and every position that was found is the position of an opened row.
* `queries_bad`: **the tie**. If the positions of the opened rows of a level are in the set,
  at the log before each query that touches the opening's transcript and holds the root of the
  second level, the log of the run is bad in the class, *or* a work in it was asked before its
  digest came out, *or* two digests in it agree in their first 32 bytes.

## What is proved, and what is not

Proved: the bound, for every computation with a budget, and the tie, for every accepted
exchange from the opening's header and every reading of the log. The tie takes `Reads` for the
round and `SecondRootAt`, as `tied_bad` does, and that the set at the log before a touching
query is the set of the opening's step.
`PQZcash/Hinoki/Soundness/Composition/Verifier/Opening/Untied.lean` proves these for the game.
-/

namespace PQZcash.Hinoki.Composition.Opening

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec PQZcash.Fields BF128Ghash
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open RingSwitch (PackedClaim)
open Beep (Exchange Messages Policy Security Round Tier RoundByRound exchange header positions
  insertPosition openedRows result_refuseFor)
open Beep.Join (setsOf setsOf_bounded)

/-! ## The set and the class -/

/-- **The set of the positions of a level's queries**, for a reading of the log and what a
state fixes: the set of the analysis for the level (`Beep.Join.setsOf`), for the words
and the binding points that the log gives, and for what the exchange read before the
positions. -/
noncomputable def positionsSet {p : Policy} (read : Reading p)
    (tier : Tier) (log : blake3.Log) (d : Fixed) : Finset ℕ :=
  (setsOf (read.first log d.root) d.root d.values d.target d.extended
      (read.points log d.root d.seed)).positions tier
    ⟨d.before, some (read.second log d.before.folded.root)⟩

/-- The set of a level's positions has `Tier.agreement` positions at most. -/
theorem card_positionsSet_le {p : Policy} (hr : Beep.Analysis.Ranges p) (read : Reading p)
    (tier : Tier) (log : blake3.Log) (d : Fixed) :
    (positionsSet read tier log d).card ≤ tier.agreement p :=
  (setsOf_bounded hr _ _ _ _ _ _).2 tier _

open Classical in
/-- **Whether positions are all in the set of the state that they are sampled from**, for the
log before them: the state gives something, and each position is in the level's set for it. -/
noncomputable def queriesAccept {p : Policy} (read : Reading p)
    (tier : Tier) (parse : List Transcript.Entry → Messages) (log : blake3.Log)
    (s : Transcript) (found : List ℕ) : Bool :=
  decide (∃ d, Gives p parse d s ∧ ∀ x ∈ found, x ∈ positionsSet read tier log d)

open Classical in
/-- Positions are accepted exactly if the state gives something for which each is in the
level's set. -/
theorem queriesAccept_iff {p : Policy} (read : Reading p) (tier : Tier)
    (parse : List Transcript.Entry → Messages) (log : blake3.Log) (s : Transcript)
    (found : List ℕ) :
    queriesAccept read tier parse log s found = true
      ↔ ∃ d, Gives p parse d s ∧ ∀ x ∈ found, x ∈ positionsSet read tier log d := by
  unfold queriesAccept
  exact decide_eq_true_iff

/-- **The class of the positions of a level's queries.** The run goes wrong when the work of
the queries passes and the positions that the verifier's sampling finds, within `attempts`
samples, are all in the set of the state that they are sampled from, for the log before the
sampling was touched, and no two digests agree in their first 32 bytes. Its term is the
round's. -/
def queriesWay {p : Policy} (read : Reading p)
    (tier : Tier) (parse : List Transcript.Entry → Messages) (attempts : ℕ) : Way :=
  ⟨(Way.ofWorkPositions (queriesAccept read tier parse) p.queryWork (tier.positions p)
    (tier.queries p) attempts (tier.agreement p)).Bad, roundTerm p (.queries tier)⟩

/-- **The chance of the class of the positions of a level's queries.** For a work of 64 bits
at most and a number of positions that divides `2 ^ 128`, a computation with `q i` queries to
each oracle `i` goes wrong in the class with probability at most the number of its queries
times the round's term. -/
theorem queriesWay_le {α : Type} {p : Policy} (hr : Beep.Analysis.Ranges p) (read : Reading p)
    (tier : Tier) (parse : List Transcript.Entry → Messages) (attempts : ℕ)
    (hbits : p.queryWork ≤ 64) (hdvd : tier.positions p ∣ 2 ^ 128) {G : Blake3Comp α}
    {q : Blake3Oracle → ℕ} (hq : G.QueryBound q) :
    (G.runRandom []).toOuterMeasure {y | (queriesWay read tier parse attempts).Bad y.2}
      ≤ bound ((∑ i, q i : ℕ) * (queriesWay read tier parse attempts).term.error) :=
  Way.ofWorkPositions_le (accept := queriesAccept read tier parse) (attempts := attempts)
    hbits hdvd (fun before s => by
      by_cases hgives : ∃ d, Gives p parse d s
      · obtain ⟨d, hd⟩ := hgives
        refine ⟨positionsSet read tier before d, card_positionsSet_le hr read tier before d,
          fun found hfound x hx => ?_⟩
        obtain ⟨d', hd', hmem⟩ := (queriesAccept_iff read tier parse before s found).mp hfound
        rw [← hd'.eq hd]
        exact hmem x hx
      · refine ⟨∅, Nat.zero_le _, fun found hfound => absurd ?_ hgives⟩
        obtain ⟨d, hd, -⟩ := (queriesAccept_iff read tier parse before s found).mp hfound
        exact ⟨d, hd⟩) hq

/-! ## The verifier's sampling is the test -/

/-- With too few positions found, the verifier's sampling asks for one more sample, and then
what the sampling asks from the state after it. -/
theorem asked_positions_succ {modulus count : ℕ} {found : List ℕ}
    (h : ¬count ≤ found.length) (attempts : ℕ) (O : blake3.Tables) (s : Exchange) :
    Hinoki.Step.asked (positions modulus count found (attempts + 1)) O s
      = ⟨.transcript, s.transcript.sampleQuery 16⟩
        :: Hinoki.Step.asked (positions modulus count
          (insertPosition (ofListLE ((s.transcript.sample 16).runTables O).1.toList % modulus)
            found) attempts) O
          { s with transcript := ((s.transcript.sample 16).runTables O).2 } := by
  rw [positions]
  simp only [h, ↓reduceIte]
  rfl

/-- **An accepted run of the verifier's sampling is the test of the positions.** From the
state of the run, the test says what `accept` says of the positions that the run found, and
its queries are queries of the run. -/
theorem positionsTest_of_positions {O : blake3.Tables} (accept : List ℕ → Bool)
    {modulus count attempts : ℕ} {found out : List ℕ} {e last : Exchange}
    (h : (positions modulus count found attempts).result O e = .ok (out, last)) :
    (positionsTest accept modulus count attempts found e.transcript).runTables O = accept out
      ∧ ∀ x ∈ (positionsTest accept modulus count attempts found e.transcript).queries O,
        x ∈ Hinoki.Step.asked (positions modulus count found attempts) O e := by
  -- With enough positions, the run found what it had, and the test asks nothing.
  have hdone : ∀ attempts {found : List ℕ} {e : Exchange}, count ≤ found.length →
      (positions modulus count found attempts).result O e = .ok (out, last) →
      (positionsTest accept modulus count attempts found e.transcript).runTables O = accept out
        ∧ ∀ x ∈ (positionsTest accept modulus count attempts found e.transcript).queries O,
          x ∈ Hinoki.Step.asked (positions modulus count found attempts) O e := by
    intro attempts found e hle h
    rw [positions_of_le hle, Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [positionsTest_of_le hle, ← h.1]
    exact ⟨rfl, fun x hx => by cases hx⟩
  induction attempts generalizing found e with
  | zero =>
    by_cases hle : count ≤ found.length
    · exact hdone 0 hle h
    · exact absurd h (result_positions_zero hle O e out last)
  | succ attempts ih =>
    by_cases hle : count ≤ found.length
    · exact hdone (attempts + 1) hle h
    · rw [result_positions_succ hle] at h
      obtain ⟨hresult, hqueries⟩ := ih h
      rw [positionsTest_succ_of_lt hle, asked_positions_succ hle]
      have hposition : positionOf modulus (O .transcript (e.transcript.sampleQuery 16))
          = ofListLE ((e.transcript.sample 16).runTables O).1.toList % modulus :=
        positionOf_eq modulus _
      refine ⟨?_, fun x hx => ?_⟩
      · change (positionsTest accept modulus count attempts
          (insertPosition (positionOf modulus (O .transcript (e.transcript.sampleQuery 16)))
            found) (afterSample e.transcript (O .transcript (e.transcript.sampleQuery 16)))
          ).runTables O = accept out
        rw [hposition]
        exact hresult
      · change x ∈ (⟨.transcript, e.transcript.sampleQuery 16⟩ : blake3.Query)
          :: (positionsTest accept modulus count attempts
            (insertPosition (positionOf modulus (O .transcript (e.transcript.sampleQuery 16)))
              found) (afterSample e.transcript (O .transcript (e.transcript.sampleQuery 16)))
            ).queries O at hx
        rw [hposition] at hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hqueries x hx)

/-! ## The queries of a level -/

/-- **The positions of a run behind their proof of work**: among the queries `asked` are the
digest of the transcript `t`, the work for `bits` bits and the nonce, which passes, and the
queries of the test of the positions from the transcript after the nonce, and the test says
what it is asked of the positions `found`. -/
structure Positioned (O : blake3.Tables) (asked : List blake3.Query)
    (bits modulus count attempts : ℕ) (t : Transcript) (nonce : UInt64) (found : List ℕ) :
    Prop where
  /-- The digest of the transcript was asked. -/
  digest : (⟨.transcript, t.digestQuery⟩ : blake3.Query) ∈ asked
  /-- The work was asked. -/
  work : (⟨.transcript, Transcript.workQuery (O .transcript t.digestQuery) bits nonce⟩ :
    blake3.Query) ∈ asked
  /-- The work passes. -/
  pass : bits ≤ Transcript.leadingZeros 8
    (O .transcript (Transcript.workQuery (O .transcript t.digestQuery) bits nonce))
  /-- The queries of the test were asked. -/
  queries : ∀ accept, ∀ x ∈ (positionsTest accept modulus count attempts []
    (afterWork t nonce)).queries O, x ∈ asked
  /-- The test says what it is asked of the positions. -/
  result : ∀ accept, (positionsTest accept modulus count attempts []
    (afterWork t nonce)).runTables O = accept found

/-- The positions of a run stay so among more queries. -/
theorem Positioned.mono {O : blake3.Tables} {asked asked' : List blake3.Query}
    {bits modulus count attempts : ℕ} {t : Transcript} {nonce : UInt64} {found : List ℕ}
    (h : Positioned O asked bits modulus count attempts t nonce found)
    (hsub : ∀ x ∈ asked, x ∈ asked') :
    Positioned O asked' bits modulus count attempts t nonce found :=
  ⟨hsub _ h.digest, hsub _ h.work, h.pass, fun accept x hx => hsub x (h.queries accept x hx),
    h.result⟩

/-- Rows that are as many as their positions are at those positions, in order. -/
theorem map_position_openedRows : ∀ (indices : List ℕ) (rows : List (List F128))
    (salts : List Digest), (openedRows indices rows salts).length = indices.length →
    (openedRows indices rows salts).map (·.position) = indices
  | [], _, _, _ => rfl
  | _ :: _, [], _, h => absurd h (by simp [openedRows])
  | _ :: _, _ :: _, [], h => absurd h (by simp [openedRows])
  | index :: indices, row :: rows, salt :: salts, h => by
    have hrest : (openedRows indices rows salts).length = indices.length := by
      simpa [openedRows] using h
    simp only [openedRows, List.map_cons, map_position_openedRows indices rows salts hrest]

/-- **The positions of a level's queries, in an accepted run.** The run asked for the digest of
its transcript and for the work, which passed, and its sampling of the positions is the test
from the transcript after the nonce. It found as many positions as the level has queries, and
the rows that it opened are rows at those positions. -/
theorem positioned_of_queries {O : blake3.Tables} {known : List blake3.Query}
    {attempts queryWork : ℕ} {security : Security} {root : Digest} {point : List F128}
    {claim : F128} {rows : List ℕ → Beep.Step (List (List F128))} {s s' : Exchange}
    {opening : Merkle.Opening}
    (h : Stepped O known (Beep.queries attempts queryWork security root point claim rows) s
      opening s') :
    ∃ nonce found,
      Positioned O known queryWork security.positions security.queries attempts s.transcript
          nonce found
        ∧ found.length = security.queries
        ∧ ∃ opened salts, opening.rows = openedRows found opened salts := by
  rw [queries_eq] at h
  obtain ⟨worked, s₁, hwork, h⟩ := h.bind
  obtain ⟨found, s₂, hpositions, h⟩ := h.bind
  obtain ⟨nonce, hworked, hdigest, hasked, hpass⟩ := walk_work hwork
  have hrows : ∃ opened salts, opening.rows = openedRows found opened salts := by
    have hresult := h.result
    unfold afterPositions at hresult
    obtain ⟨recorded, s₃, -, hresult⟩ := Step.of_result_bind hresult
    obtain ⟨opened, s₄, -, hresult⟩ := Step.of_result_bind hresult
    obtain ⟨siblings, s₅, -, hresult⟩ := Step.of_result_bind hresult
    obtain ⟨salts, s₆, -, hresult⟩ := Step.of_result_bind hresult
    dsimp only at hresult
    obtain ⟨authentic, s₇, -, hresult⟩ := Step.of_result_bind hresult
    obtain ⟨checked, s₈, -, hresult⟩ := Step.of_result_bind hresult
    split at hresult
    · rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at hresult
      exact ⟨opened, salts, by rw [← hresult.1]⟩
    · rw [result_refuseFor] at hresult
      exact absurd hresult (by simp)
  refine ⟨nonce, found, ⟨hdigest, hasked, hpass, fun accept x hx => ?_, fun accept => ?_⟩,
    Beep.of_positions hpositions.result (Nat.zero_le _), hrows⟩
  · rw [← hworked] at hx
    exact hpositions.queries x ((positionsTest_of_positions accept hpositions.result).2 x hx)
  · rw [← hworked]
    exact (positionsTest_of_positions accept hpositions.result).1

/-- **The positions of each level's queries, in an accepted exchange.** The level's station
grew from the start and from the station of the second root. From it the run asked for the
digest and for the work of the queries, which passed, and sampled the positions as the test
does. Every position that it found is the position of a row that the level opened. -/
theorem queried_of_ran {O : blake3.Tables} {known : List blake3.Query} {attempts : ℕ}
    {p : Policy} {claim : PackedClaim} {extended bindingPoints : List F128} {e last : Exchange}
    {m : Messages} {st : Stations}
    (hrun : (exchange (· * ·) attempts p p.firstSecurity p.secondSecurity claim extended
      bindingPoints).result O e = .ok (m, last))
    (hran : Ran O known attempts p p.firstSecurity p.secondSecurity claim bindingPoints e m st)
    (tier : Tier) :
    ∃ s nonce found, Station O p e m st (.queries tier) s ∧ Grown e s ∧ Grown st.rooted s
      ∧ Positioned O known p.queryWork (tier.positions p) (tier.queries p) attempts
        s.transcript nonce found
      ∧ ∀ x ∈ found, ∃ opened ∈ m.rows tier, opened.position = x := by
  obtain ⟨hread, -⟩ := Beep.of_exchange hrun
  obtain ⟨-, -, -, -, -, hclaimed, -, -, hjoined⟩ := hran.grown
  cases tier with
  | first =>
    obtain ⟨nonce, found, hpositioned, hlength, opened, salts, hrows⟩ :=
      positioned_of_queries hran.firstQueries
    refine ⟨st.claimed, nonce, found, rfl, hclaimed,
      (grown_points hran.pin.result).trans (grown_fields hran.pinClaims.result), hpositioned,
      fun x hx => ?_⟩
    have hmap := map_position_openedRows found opened salts (by
      rw [← hrows, hread.first_queries, hlength])
    rw [← hmap, ← hrows] at hx
    exact List.mem_map.mp hx
  | second =>
    obtain ⟨after, hqueries⟩ := hran.secondQueries
    obtain ⟨nonce, found, hpositioned, hlength, opened, salts, hrows⟩ :=
      positioned_of_queries hqueries
    have hfinal : Grown st.joined st.final :=
      (grown_folds hran.secondFolds.result).trans (grown_fields hran.final.result)
    refine ⟨st.final, nonce, found, rfl, hjoined.trans hfinal,
      hran.grown_rooted.2.trans hfinal, hpositioned, fun x hx => ?_⟩
    have hmap := map_position_openedRows found opened salts (by
      rw [← hrows, hread.second_queries, hlength])
    rw [← hmap, ← hrows] at hx
    exact List.mem_map.mp hx

/-! ## The tie -/

/-- **Positions behind a proof of work in their set make the log bad.** Suppose that a run
against the functions `O` asks the queries of a level's positions behind their proof of work,
that the state after the nonce gives `d`, and that the positions are in the level's set for
`d` and the log before each query that touches the sampling. Then the log of the run is bad in
the class of the positions, *or* a work in it was asked before its digest came out, *or* two
digests in it agree in their first 32 bytes. -/
theorem queriesWay_bad {α : Type} {p : Policy} (read : Reading p)
    (tier : Tier) (parse : List Transcript.Entry → Messages) (G : Blake3Comp α)
    (O : blake3.Tables) {attempts : ℕ} {t : Transcript} {nonce : UInt64} (ht : t.Valid)
    (hcontext : t.context ≠ .openingWork) {found : List ℕ}
    (hpositioned : Positioned O (G.queries O) p.queryWork (tier.positions p) (tier.queries p)
      attempts t nonce found)
    {d : Fixed} (hgives : Gives p parse d (afterWork t nonce))
    (hmem : ∀ after e before, G.logFrom O [] = after ++ e :: before →
      TouchesWork p.queryWork attempts before (t, nonce) e.1 →
      ∀ x ∈ found, x ∈ positionsSet read tier before d) :
    (queriesWay read tier parse attempts).Bad (G.logFrom O []) ∨ WorkGuess (G.logFrom O [])
      ∨ (G.logFrom O []).HasProjCollision .transcript Transcript.half := by
  rcases workTestHit_logFrom
      (C := fun before s => positionsTest (queriesAccept read tier parse before s)
        (tier.positions p) (tier.queries p) attempts [] s)
      (bits := p.queryWork) (count := attempts) G O ht hcontext hpositioned.digest
      hpositioned.work hpositioned.pass (fun before x hx => hpositioned.queries _ x hx)
      (fun after e before hlog htouch => (hpositioned.result _).trans
        ((queriesAccept_iff read tier parse _ _ _).mpr
          ⟨d, hgives, hmem after e before hlog htouch⟩)) with hhit | hguess
  · by_cases hcollision : (G.logFrom O []).HasProjCollision .transcript Transcript.half
    · exact Or.inr (Or.inr hcollision)
    · exact Or.inl ⟨hhit, hcollision⟩
  · exact Or.inr (Or.inl hguess)

/-- **The positions of a level's queries in their set make the log bad.** Take an accepted
exchange from the opening's header, with weights for the whole committed message and two
binding points, whose queries are queries of a computation `G`. Suppose that the position of
each row that a level opened is in the level's set, for what the header fixes and what came
before the positions, at the log before each query that touches the opening's transcript and
holds the root of the second level or comes after a query that does. Then the log of `G` is bad
in the class of the level's positions, *or* a work in it was asked before its digest came out,
*or* two digests in it agree in their first 32 bytes. -/
theorem queries_bad {α : Type} {p : Policy} (read : Reading p)
    {parse : Round → List Transcript.Entry → Messages} (tier : Tier)
    (hreads : Reads p (.queries tier) (parse (.queries tier))) {offset : ℕ}
    (hoffset : SecondRootAt p offset) (G : Blake3Comp α) (O : blake3.Tables) {attempts : ℕ}
    {claim : PackedClaim} {extended bindingPoints : List F128} {e last : Exchange}
    {m : Messages}
    (he : e.transcript = (Transcript.new .opening).absorbAll (header p claim extended))
    (hlevels : e.levels = []) (hchecks : e.checks = []) (hreason : e.reason = none)
    (hextended : extended.length = 2 ^ p.packedLog) (hpoints : bindingPoints.length = 2)
    (hrun : (exchange (· * ·) attempts p p.firstSecurity p.secondSecurity claim extended
      bindingPoints).result O e = .ok (m, last))
    (hqueries : ∀ x ∈ Hinoki.Step.asked (exchange (· * ·) attempts p p.firstSecurity
      p.secondSecurity claim extended bindingPoints) O e, x ∈ G.queries O)
    (hset : ∀ after entry before, G.logFrom O [] = after ++ entry :: before →
      Touches p claim extended before entry.1 →
      HoldsSecond offset m.folded.root before entry →
      ∀ opened ∈ m.rows tier, opened.position
        ∈ positionsSet read tier before
          (fixedOf claim extended (m.before (.queries tier)))) :
    (queriesWay read tier (fun history => parse (.queries tier) history.dropLast)
        attempts).Bad (G.logFrom O [])
      ∨ WorkGuess (G.logFrom O [])
      ∨ (G.logFrom O []).HasProjCollision .transcript Transcript.half := by
  obtain ⟨st, hran⟩ := ran_of_exchange (Stepped.of_result hrun)
  obtain ⟨s, nonce, found, hstation, hgrown, hrooted, hpositioned, hfound⟩ :=
    queried_of_ran hrun hran tier
  obtain ⟨hvalid, ⟨trail, hstate⟩, hbefore⟩ :=
    station_of_header hreads he hlevels hchecks hreason hextended hpoints hran hstation hgrown
  have hheader : HasHeader p claim extended s.transcript := by
    rw [hstate]
    exact ⟨rfl, trail, rfl⟩
  have hgives : Gives p (fun history => parse (.queries tier) history.dropLast)
      (fixedOf claim extended (m.before (.queries tier))) (afterWork s.transcript nonce) := by
    refine ⟨hextended, ⟨claim.context, trail ++ [.absorbed (encodeU64 nonce.toNat)], ?_⟩, ?_⟩
    · rw [hstate]
      change (⟨.opening, (_ ++ trail) ++ [_]⟩ : Transcript) = _
      rw [List.append_assoc]
      rfl
    · change m.before (.queries tier) = parse (.queries tier) (s.transcript.history ++ [_]).dropLast
      rw [List.dropLast_concat]
      exact hbefore
  refine queriesWay_bad read tier _ G O hvalid (by rw [hheader.1]; decide)
    (hpositioned.mono hqueries) hgives fun after entry before hlog htouch x hx => ?_
  obtain ⟨opened, hopened, rfl⟩ := hfound x hx
  obtain ⟨more, hmore⟩ := hrooted.history hran.history_rooted
  exact hset after entry before hlog (touches_of_touchesWork hvalid hheader htouch)
    (holdsSecond_of_touchesWork hheader.1 (by rw [hmore]; rfl)
      (hoffset O _ attempts claim extended bindingPoints e m st hpoints hextended he hran)
      htouch) opened hopened

end PQZcash.Hinoki.Composition.Opening
