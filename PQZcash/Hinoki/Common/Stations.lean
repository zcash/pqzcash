module

public import PQZcash.Hinoki.Common.Parser
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.Positions

@[expose] public section

/-!
# Queries made at the S1 opening challenges

Follow the states of an accepted exchange. Each field challenge is
either sampled after work, taken just after the second root, or drawn
from the suffix of the block containing the preceding batch.
-/

namespace PQZcash.Hinoki.Common.History

open CompPoly PQZcash.Fields Beep PQZcash.Hinoki.Composition
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Composition.Opening
  (Stations result_points Grown Stepped grown_work grown_points grown_fields grown_hashes grown_positions
   grown_folds toList_digestOf walk_pieces Worked BehindWork worked_of_stepped worked_of_folds
   index_lt_of_mem_rounds startsBlock_of_hashes sampled_of_stepped Sampled walk_work
   points_of_folds batchBefore Positioned positionsTest_of_positions positioned_of_queries
   map_position_openedRows)
open RingSwitch (PackedClaim)

variable {O : blake3.Tables} {known : List blake3.Query} {p : Schedule}
    {claim : PackedClaim} {extended bindingPoints : List F128}
    {e : Exchange} {m : Messages} {st : Stations}

theorem grown_first {policy : Policy} {sec : Security} {root : Digest} {a b : Exchange}
    {o : Merkle.Opening}
    (h : (Common.firstQueries policy sec root).result O a = .ok (o, b)) : Grown a b := by
  unfold Common.firstQueries at h
  obtain ⟨_, _, h₁, h⟩ := Step.of_result_bind h
  obtain ⟨_, _, h₂, h⟩ := Step.of_result_bind h
  obtain ⟨_, _, h₃, h⟩ := Step.of_result_bind h
  obtain ⟨_, _, h₄, h⟩ := Step.of_result_bind h
  obtain ⟨_, _, hn, h⟩ := Step.of_result_bind h
  obtain ⟨_, _, hok, h⟩ := Step.of_result_bind h
  rw [result_lift, Except.ok.injEq, Prod.mk.injEq] at hn hok
  split at h
  · obtain ⟨_, _, fail, -⟩ := Step.of_result_bind h
    rw [result_refuseFor] at fail
    cases fail
  rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
  rw [← h.2, ← hok.2, ← hn.2]
  exact (grown_work h₁).trans ((grown_positions h₂).trans
    ((grown_fields h₃).trans (grown_hashes h₄)))

/-- **Every station's transcript grew from the start's**, up to the batch between the
levels. -/
theorem Ran.grown (h : Ran O known p claim bindingPoints e m st) :
    Grown e st.worked ∧ Grown e st.batched ∧ Grown e st.folded ∧ Grown e st.rooted
      ∧ Grown e st.pinned ∧ Grown e st.claimed ∧ Grown e st.queried ∧ Grown e st.joining
      ∧ Grown e st.joined := by
  obtain ⟨roots, hroot, -⟩ := h.root
  have h₁ := grown_work h.firstWork.result
  have h₂ := h₁.trans (grown_points h.batch.result)
  have h₃ := h₂.trans (grown_folds h.firstFolds.result)
  have h₄ := h₃.trans (grown_hashes hroot.result)
  have h₅ := h₄.trans (grown_points h.pin.result)
  have h₆ := h₅.trans (grown_fields h.pinClaims.result)
  have h₇ := h₆.trans (grown_first h.firstQueries.result)
  have h₈ := h₇.trans (grown_work h.joinWork.result)
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₈.trans (grown_points h.join.result)⟩

/-- **The root of the second level is the message that the transcript absorbs after the folds
of the first level.** -/
theorem Ran.history_rooted (h : Ran O known p claim bindingPoints e m st) :
    st.rooted.transcript.history
      = st.folded.transcript.history ++ [.absorbed m.folded.root.toList] := by
  obtain ⟨roots, hroot, hm⟩ := h.root
  have hresult := hroot.result
  unfold hashes at hresult
  obtain ⟨read, state, hread, hresult⟩ := Step.of_result_bind hresult
  rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at hresult
  obtain ⟨hstate, hlength, hpieces⟩ := walk_pieces hread
  obtain ⟨piece, rfl⟩ : ∃ piece, read = [piece] := List.length_eq_one_iff.mp hlength
  rw [hm, ← hresult.1, ← hresult.2, hstate]
  change _ ++ [Transcript.Entry.absorbed piece]
    = _ ++ [Transcript.Entry.absorbed (Beep.digestOf piece).toList]
  rw [toList_digestOf (hpieces piece List.mem_cons_self)]

/-- **The stations after the root grew from the station of the root**: the one after the
queries of the first level, and the one after the batch between the levels. -/
theorem Ran.grown_rooted (h : Ran O known p claim bindingPoints e m st) :
    Grown st.rooted st.queried ∧ Grown st.rooted st.joined := by
  have h₅ := grown_points h.pin.result
  have h₆ := h₅.trans (grown_fields h.pinClaims.result)
  have h₇ := h₆.trans (grown_first h.firstQueries.result)
  exact ⟨h₇, (h₇.trans (grown_work h.joinWork.result)).trans (grown_points h.join.result)⟩

/-! ## Locating the queries for each opening challenge -/

/-- **The block of a round behind a proof of work.** Take an accepted exchange with two binding
points, and a round whose block is behind a proof of work, with its challenge. Then the round
has a station whose transcript grew from the start's, and the run asked for the digest of that
transcript and for the work, which passed, and for the queries of the block, which is the
challenge. The station of a round that comes after the root of the second level grew from the
station of that root. -/
theorem worked_of_ran (hpoints : bindingPoints.length = 2)
    (hread : Opened O p claim extended bindingPoints m)
    (hran : Ran O known p claim bindingPoints e m st)
    {round : Round} (hround : round ∈ rounds p.policy) (hwork : BehindWork round)
    {challenge : List F128} (hchallenge : m.challenge round = some challenge) :
    ∃ s nonce, Station O p e m st round s ∧ Grown e s
      ∧ Worked O known (p.work round) (p.coordinates round) s.transcript nonce challenge
      ∧ (round.afterRoot = true → Grown st.rooted s) := by
  obtain ⟨hrootedQueried, hrootedJoined⟩ := hran.grown_rooted
  obtain ⟨hworked, hbatched, hfolded, hrooted, hpinned, hclaimed, hqueried, hjoining, hjoined⟩ :=
    hran.grown
  cases round with
  | binding => exact absurd hwork id
  | pin => exact absurd hwork id
  | queries tier => exact absurd hwork id
  | batch =>
    obtain ⟨nonce, hblock⟩ := worked_of_stepped hran.firstWork hran.batch
    rw [hpoints] at hblock
    obtain rfl := Option.some.inj hchallenge
    exact ⟨e, nonce, rfl, Grown.of_eq rfl, hblock, fun h => absurd h (by decide)⟩
  | join =>
    obtain ⟨nonce, hblock⟩ := worked_of_stepped hran.joinWork hran.join
    obtain rfl := Option.some.inj hchallenge
    rw [hread.shape.pinClaims, hread.shape.pinPoints, hread.first.checked.2.1] at hblock
    exact ⟨st.queried, nonce, rfl, hqueried, hblock, fun _ => hrootedQueried⟩
  | fold tier index part =>
    have hindex := index_lt_of_mem_rounds hround
    cases tier with
    | first =>
      have hlength : index < (foldSamples p.first p.policy.packedLog p.policy.first.lanesLog).length := by
        rw [foldSamples, List.length_map, List.length_range]
        exact hindex
      obtain ⟨s, f, hat, hf, hgrown, ⟨t, nonce, hstation, hgrown', hblock⟩,
        ⟨t', nonce', hstation', hgrown'', hblock'⟩⟩ := worked_of_folds hran.firstFolds hlength
      have hfold : challenge = f.part part := by
        change (m.folded.first)[index]?.map (·.part part) = some challenge at hchallenge
        rw [hf, Option.map_some, Option.some.injEq] at hchallenge
        exact hchallenge.symm
      cases part with
      | points => exact absurd hwork id
      | challenge =>
        rw [hfold]
        exact ⟨t, nonce, ⟨s, hat, hstation⟩, hbatched.trans (hgrown.trans hgrown'), hblock,
          fun h => absurd h (by simp [Round.afterRoot])⟩
      | batch =>
        rw [hfold]
        rw [Beep.Analysis.getD_foldSamples p.first p.policy.packedLog
          (lanesLog := p.policy.first.lanesLog) hindex] at hblock'
        exact ⟨t', nonce', ⟨s, hat, hstation'⟩, hbatched.trans (hgrown.trans hgrown''), hblock',
          fun h => absurd h (by simp [Round.afterRoot])⟩
    | second =>
      have hlength : index
          < (foldSamples p.second p.policy.secondLog p.policy.second.lanesLog).length := by
        rw [foldSamples, List.length_map, List.length_range]
        exact hindex
      obtain ⟨s, f, hat, hf, hgrown, ⟨t, nonce, hstation, hgrown', hblock⟩,
        ⟨t', nonce', hstation', hgrown'', hblock'⟩⟩ := worked_of_folds hran.secondFolds hlength
      have hfold : challenge = f.part part := by
        change (m.folded.second)[index]?.map (·.part part) = some challenge at hchallenge
        rw [hf, Option.map_some, Option.some.injEq] at hchallenge
        exact hchallenge.symm
      cases part with
      | points => exact absurd hwork id
      | challenge =>
        rw [hfold]
        exact ⟨t, nonce, ⟨s, hat, hstation⟩, hjoined.trans (hgrown.trans hgrown'), hblock,
          fun _ => hrootedJoined.trans (hgrown.trans hgrown')⟩
      | batch =>
        rw [hfold]
        rw [Beep.Analysis.getD_foldSamples p.second p.policy.secondLog
          (lanesLog := p.policy.second.lanesLog) hindex] at hblock'
        exact ⟨t', nonce', ⟨s, hat, hstation'⟩, hjoined.trans (hgrown.trans hgrown''), hblock',
          fun _ => hrootedJoined.trans (hgrown.trans hgrown'')⟩

/-- **The block of the points that bind the second level.** They are sampled from the station
after the root of the second level, whose transcript grew from the start's and ends with a
message, and the run asked for the queries of the block. -/
theorem sampled_pin
    (hran : Ran O known p claim bindingPoints e m st) :
    Station O p e m st .pin st.rooted ∧ Grown e st.rooted ∧ StartsBlock st.rooted.transcript
      ∧ Sampled O known (p.coordinates .pin) st.rooted.transcript m.folded.pinPoints := by
  obtain ⟨roots, hroot, -⟩ := hran.root
  exact ⟨rfl, hran.grown.2.2.2.1, startsBlock_of_hashes Nat.one_pos hroot.result,
    sampled_of_stepped hran.pin⟩

theorem tail_of_ran (hpoints : bindingPoints.length = 2)
    (hread : Opened O p claim extended bindingPoints m)
    (hran : Ran O known p claim bindingPoints e m st)
    {tier : Tier} {index : ℕ} (hround : Round.fold tier index .points ∈ rounds p.policy)
    {challenge : List F128}
    (hchallenge : m.challenge (.fold tier index .points) = some challenge) :
    ∃ (t s : Exchange) (nonce : UInt64) (batch : List F128),
      Grown e t ∧ (tier = .second → Grown st.rooted t) ∧ Grown e s
        ∧ Station O p e m st (.fold tier index .points) s
        ∧ Sampled O known (p.coordinates (batchBefore tier index)) (afterWork t.transcript nonce)
          batch
        ∧ s.transcript
          = afterBlock O (afterWork t.transcript nonce) (p.coordinates (batchBefore tier index))
        ∧ Sampled O known (p.coordinates (.fold tier index .points)) s.transcript
          challenge := by
  obtain ⟨hrootedQueried, hrootedJoined⟩ := hran.grown_rooted
  obtain ⟨hworked, hbatched, hfolded, hrooted, hpinned, hclaimed, hqueried, hjoining, hjoined⟩ :=
    hran.grown
  have hindex := index_lt_of_mem_rounds hround
  cases tier with
  | first =>
    have hlength : index < (foldSamples p.first p.policy.packedLog p.policy.first.lanesLog).length := by
      rw [foldSamples, List.length_map, List.length_range]
      exact hindex
    obtain ⟨s, f, hat, hf, hgrown, hsampled, hzero, hsucc⟩ :=
      points_of_folds hran.firstFolds hlength
    have hfold : challenge = f.points := by
      change (m.folded.first)[index]?.map (·.part .points) = some challenge at hchallenge
      rw [hf, Option.map_some, Option.some.injEq] at hchallenge
      exact hchallenge.symm
    subst hfold
    rw [Beep.Analysis.getD_foldSamples p.first p.policy.packedLog
      (lanesLog := p.policy.first.lanesLog) hindex] at hsampled
    cases index with
    | zero =>
      obtain rfl := hzero rfl
      obtain ⟨nonce, hstate, -⟩ := walk_work hran.firstWork
      have hbatch := sampled_of_stepped hran.batch
      have hresult := hran.batch.result
      rw [result_points, Except.ok.injEq, Prod.mk.injEq] at hresult
      rw [hstate, hpoints] at hbatch
      rw [hpoints] at hresult
      exact ⟨e, st.batched, nonce, m.folded.batch, Grown.of_eq rfl,
        fun h => absurd h (by decide), hbatched, ⟨st.batched, hat, rfl⟩, hbatch,
        (congrArg Exchange.transcript hresult.2).symm.trans
          (congrArg (fun u => afterBlock O u 3) hstate), hsampled⟩
    | succ i =>
      obtain ⟨t, nonce, g, hg, hgrown', hbatch, hstate⟩ := hsucc i rfl
      rw [Beep.Analysis.getD_foldSamples p.first p.policy.packedLog
        (lanesLog := p.policy.first.lanesLog) (Nat.lt_of_succ_lt hindex)] at hbatch hstate
      exact ⟨t, s, nonce, g.batch, hbatched.trans hgrown', fun h => absurd h (by decide),
        hbatched.trans hgrown, ⟨s, hat, rfl⟩, hbatch, hstate, hsampled⟩
  | second =>
    have hlength : index
        < (foldSamples p.second p.policy.secondLog p.policy.second.lanesLog).length := by
      rw [foldSamples, List.length_map, List.length_range]
      exact hindex
    obtain ⟨s, f, hat, hf, hgrown, hsampled, hzero, hsucc⟩ :=
      points_of_folds hran.secondFolds hlength
    have hfold : challenge = f.points := by
      change (m.folded.second)[index]?.map (·.part .points) = some challenge at hchallenge
      rw [hf, Option.map_some, Option.some.injEq] at hchallenge
      exact hchallenge.symm
    subst hfold
    rw [Beep.Analysis.getD_foldSamples p.second p.policy.secondLog
      (lanesLog := p.policy.second.lanesLog) hindex] at hsampled
    cases index with
    | zero =>
      obtain rfl := hzero rfl
      obtain ⟨nonce, hstate, -⟩ := walk_work hran.joinWork
      have hbatch := sampled_of_stepped hran.join
      have hresult := hran.join.result
      rw [result_points, Except.ok.injEq, Prod.mk.injEq] at hresult
      rw [hstate, hread.shape.pinClaims, hread.shape.pinPoints, hread.first.checked.2.1] at hbatch
      rw [hread.shape.pinClaims, hread.shape.pinPoints, hread.first.checked.2.1] at hresult
      exact ⟨st.queried, st.joined, nonce, m.folded.join, hqueried, fun _ => hrootedQueried,
        hjoined, ⟨st.joined, hat, rfl⟩, hbatch,
        (congrArg Exchange.transcript hresult.2).symm.trans
          (congrArg (fun u => afterBlock O u (p.coordinates .join)) hstate), hsampled⟩
    | succ i =>
      obtain ⟨t, nonce, g, hg, hgrown', hbatch, hstate⟩ := hsucc i rfl
      rw [Beep.Analysis.getD_foldSamples p.second p.policy.secondLog
        (lanesLog := p.policy.second.lanesLog) (Nat.lt_of_succ_lt hindex)] at hbatch hstate
      exact ⟨t, s, nonce, g.batch, hjoined.trans hgrown',
        fun _ => hrootedJoined.trans hgrown', hjoined.trans hgrown, ⟨s, hat, rfl⟩, hbatch,
        hstate, hsampled⟩

theorem positioned_first {policy : Policy} {sec : Security} {root : Digest}
    {s s' : Exchange} {opening : Merkle.Opening}
    (h : Stepped O known (Common.firstQueries policy sec root) s opening s') :
    ∃ nonce found, Positioned O known policy.queryWork sec.positions sec.queries bounds.samples
      s.transcript nonce found ∧ found.length = sec.queries ∧
        ∃ opened salts, opening.rows = openedRows found opened salts := by
  unfold Common.firstQueries at h
  obtain ⟨_, _, hwork, h⟩ := h.bind
  obtain ⟨found, _, hpositions, h⟩ := h.bind
  obtain ⟨nonce, hworked, hdigest, hasked, hpass⟩ := walk_work hwork
  have hrows : ∃ opened salts, opening.rows = openedRows found opened salts := by
    have step := h.result
    iterate 4 obtain ⟨_, _, _, step⟩ := Step.of_result_bind step
    split at step
    · obtain ⟨_, _, fail, -⟩ := Step.of_result_bind step
      rw [result_refuseFor] at fail
      cases fail
    rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at step
    rw [← step.1]
    exact ⟨_, _, rfl⟩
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
theorem queried_of_ran
    (hf : p.first.positions = (Johnson.firstCode p.policy).positions)
    (hs : p.second.positions = (Johnson.secondCode p.policy).positions)
    (hread : Opened O p claim extended bindingPoints m)
    (hran : Ran O known p claim bindingPoints e m st)
    (tier : Tier) :
    ∃ s nonce found, Station O p e m st (.queries tier) s ∧ Grown e s ∧ Grown st.rooted s
      ∧ Positioned O known p.policy.queryWork (tier.positions p.policy)
        (p.security tier).queries bounds.samples
        s.transcript nonce found
      ∧ ∀ x ∈ found, ∃ opened ∈ m.rows tier, opened.position = x := by
  obtain ⟨-, -, -, -, -, hclaimed, -, -, hjoined⟩ := hran.grown
  cases tier with
  | first =>
    obtain ⟨nonce, found, hpositioned, hlength, opened, salts, hrows⟩ :=
      positioned_first hran.firstQueries
    rw [hf] at hpositioned
    refine ⟨st.claimed, nonce, found, rfl, hclaimed,
      (grown_points hran.pin.result).trans (grown_fields hran.pinClaims.result), hpositioned,
      fun x hx => ?_⟩
    have hmap := map_position_openedRows found opened salts (by
      rw [← hrows, hread.first.checked.2.1, hlength])
    rw [← hmap, ← hrows] at hx
    exact List.mem_map.mp hx
  | second =>
    obtain ⟨after, _, hqueries⟩ := hran.secondQueries
    obtain ⟨nonce, found, hpositioned, hlength, opened, salts, hrows⟩ :=
      positioned_of_queries hqueries
    obtain ⟨_, final, -⟩ := hran.final
    have hfinal : Grown st.joined st.final :=
      (grown_folds hran.secondFolds.result).trans (grown_fields final.result)
    rw [hs] at hpositioned
    refine ⟨st.final, nonce, found, rfl, hjoined.trans hfinal,
      hran.grown_rooted.2.trans hfinal, hpositioned, fun x hx => ?_⟩
    have hmap := map_position_openedRows found opened salts (by
      rw [← hrows, hread.secondCount, hlength])
    rw [← hmap, ← hrows] at hx
    exact List.mem_map.mp hx

end PQZcash.Hinoki.Common.History
