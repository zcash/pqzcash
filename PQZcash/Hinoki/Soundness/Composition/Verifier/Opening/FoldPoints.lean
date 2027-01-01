module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.Ties

@[expose] public section

/-!
# The points of a fold, as the tail of the block of the batch before them

A fold starts by sampling its points. Nothing is absorbed between them and the batch before
them: the first batch for the first fold of the first level, the batch between the levels for
the first fold of the second level, and the batch of the fold before for every other fold. So
the points are the tail of one block, sampled from the state after that batch's proof of work:
the batch, and then the points.

## The class

A block is counted from the state that starts it (`BlockHit`), and the state before the points
does not start one. So the class of the points is a class of the whole block, with no proof of
work: `tailAccept` says of a block whether its tail is in the round's set, for the state after
its head. The state after the head is a function of the head, since 16 bytes spell one field
element and an element has one spelling (`Bitz.fieldBytes_fieldOfBytes`,
`afterBlock_eq_sampledWith`).

Each head has `Round.setSize` tails at most, so a state has `(2 ^ 128) ^ head * Round.setSize`
accepted blocks at most (`ncard_tailAccept_le`), of the `(2 ^ 128) ^ (head + length)` blocks.
That quotient is the round's error, so the class has the round's term, with no work
(`tailWay`, `tailWay_le`).

## What is proved, and what is not

Proved: the bound of the class, for every computation with a budget, and the tie
(`foldPoints_bad`): in an accepted exchange from the opening's header, the points of a fold in
their set, at the log before each query of the block, make the log bad in the class. The
positions of a level's queries are not here.
-/

namespace PQZcash.Hinoki.Composition.Opening

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec PQZcash.Fields BF128Ghash
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open RingSwitch (PackedClaim)
open Beep (Exchange Fold Messages Policy Security Round Tier Part RoundByRound exchange rounds
  header points work fields fold folds foldSamples result_refuseFor)
open Bitz (fieldBytes)
open scoped ENNReal NNRat

/-! ## A block in two parts -/

/-- The transcript after more samples, by the elements that they gave. -/
def sampledWith (u : Transcript) (elements : List F128) : Transcript :=
  ⟨u.context, u.history ++ elements.map fun x => .sampled (fieldBytes x)⟩

/-- **The state after a block is a function of the block.** -/
theorem afterBlock_eq_sampledWith (O : blake3.Tables) : ∀ (count : ℕ) (u : Transcript),
    afterBlock O u count = sampledWith u (blockOf O u count)
  | 0, u => by
    change u = ⟨u.context, u.history ++ []⟩
    rw [List.append_nil]
  | count + 1, u => by
    change afterBlock O ((u.sample 16).runTables O).2 count = _
    rw [afterBlock_eq_sampledWith O count]
    change (⟨u.context, (u.history ++ [.sampled ((u.sample 16).runTables O).1.toList])
        ++ _⟩ : Transcript)
      = ⟨u.context, u.history ++ (.sampled (fieldBytes
          (Bitz.fieldOfBytes ((u.sample 16).runTables O).1.toList)) :: _)⟩
    rw [Bitz.fieldBytes_fieldOfBytes Vector.length_toList, List.append_assoc]
    rfl

/-- A block of `head + count` elements is a block of `head`, and then one of `count` from the
state after it. -/
theorem blockOf_add (O : blake3.Tables) : ∀ (head count : ℕ) (u : Transcript),
    blockOf O u (head + count) = blockOf O u head ++ blockOf O (afterBlock O u head) count
  | 0, count, u => by
    rw [Nat.zero_add]
    rfl
  | head + 1, count, u => by
    rw [Nat.add_right_comm]
    change _ :: blockOf O ((u.sample 16).runTables O).2 (head + count) = _
    rw [blockOf_add O head count]
    rfl

/-- The queries of a block of `head + count` elements are those of a block of `head`, and then
those of one of `count` from the state after it. -/
theorem blockQueries_add (O : blake3.Tables) : ∀ (head count : ℕ) (u : Transcript),
    blockQueries O u (head + count)
      = blockQueries O u head ++ blockQueries O (afterBlock O u head) count
  | 0, count, u => by
    rw [Nat.zero_add]
    rfl
  | head + 1, count, u => by
    rw [Nat.add_right_comm]
    change _ :: blockQueries O ((u.sample 16).runTables O).2 (head + count) = _
    rw [blockQueries_add O head count]
    rfl

/-! ## The class -/

/-- **Whether the tail of a block is in the round's set, for the state after its head.** The
head has `head` elements. -/
noncomputable def tailAccept {p : Policy} (read : Reading p)
    (round : Round) (parse : List Transcript.Entry → Messages) (head : ℕ) (log : blake3.Log)
    (u : Transcript) (block : List F128) : Bool :=
  roundAccept read round parse log (sampledWith u (block.take head)) (block.drop head)

/-- Group a block by its first `head` samples. For each prefix the
transcript determines a set of at most `size` suffixes. -/
theorem ncard_suffix_le (accept : blake3.Log → Transcript → List F128 → Bool)
    (head count size : ℕ) (log : blake3.Log) (u : Transcript)
    (hcard : ∀ t, {q : Fin count → F128 | accept log t (List.ofFn q) = true}.ncard ≤ size) :
    {q : Fin (head + count) → F128 |
      accept log (sampledWith u ((List.ofFn q).take head)) ((List.ofFn q).drop head) = true}.ncard
        ≤ (2 ^ 128) ^ head * size := by
  classical
  rw [ncard_setOf_eq_sum]
  rw [← Fintype.sum_equiv (Fin.appendEquiv head count)
    (fun x : (Fin head → F128) × (Fin count → F128) =>
      if accept log (sampledWith u (List.ofFn x.1)) (List.ofFn x.2)
        = true then 1 else 0) _ fun x => by
      have hlength : (List.ofFn x.1).length = head := List.length_ofFn
      rw [show Fin.appendEquiv head count x = Fin.append x.1 x.2 from rfl,
        List.ofFn_fin_append, List.take_left' hlength, List.drop_left' hlength]]
  rw [Fintype.sum_prod_type]
  calc ∑ a : Fin head → F128, ∑ b : Fin count → F128,
          (if accept log (sampledWith u (List.ofFn a)) (List.ofFn b)
            = true then 1 else 0)
      ≤ ∑ _a : Fin head → F128, size := Finset.sum_le_sum fun a _ => by
        rw [← ncard_setOf_eq_sum]
        exact hcard _
    _ = (2 ^ 128) ^ head * size := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, F128.card,
          smul_eq_mul]

/-- **A state has at most `(2 ^ 128) ^ head * Round.setSize` accepted blocks**: each head has
`Round.setSize` tails at most. -/
theorem ncard_tailAccept_le {p : Policy} (hr : Beep.Analysis.Ranges p) (read : Reading p)
    (round : Round) (parse : List Transcript.Entry → Messages) (head count : ℕ)
    (log : blake3.Log) (u : Transcript) :
    {q : Fin (head + count) → F128 |
        tailAccept read round parse head log u (List.ofFn q) = true}.ncard
      ≤ (2 ^ 128) ^ head * round.setSize p := by
  exact ncard_suffix_le (roundAccept read round parse) head count _ log u
    (ncard_roundAccept_le hr read round parse count log)

/-- **The class of a round whose block is the tail of a block.** The run goes wrong when the
tail of a block of `head + Round.length` elements, from a state that ends with a message, is
in the round's set for the state after the head, for the log before the block was touched. -/
def tailWay {p : Policy} (read : Reading p)
    (round : Round) (parse : List Transcript.Entry → Messages) (head : ℕ) : Way :=
  ⟨BlockHit (tailAccept read round parse head) (head + round.length p), roundTerm p round⟩

/-- **The chance of the class of a tail.** A computation with `q i` queries to each oracle `i`
goes wrong in the class with probability at most the number of its queries times the round's
term. -/
theorem tailWay_le {α : Type} {p : Policy} (hr : Beep.Analysis.Ranges p) (read : Reading p)
    {round : Round} (parse : List Transcript.Entry → Messages) (head : ℕ)
    (hspace : round.space p = (2 ^ 128) ^ round.length p) (hwork : round.work p = 0)
    {G : Blake3Comp α} {q : Blake3Oracle → ℕ} (hq : G.QueryBound q) :
    (G.runRandom []).toOuterMeasure {y | (tailWay read round parse head).Bad y.2}
      ≤ bound ((∑ i, q i : ℕ) * (tailWay read round parse head).term.error) := by
  have hne : ((2 ^ 128 : ℕ) : ℝ≥0∞) ≠ 0 := by norm_num
  have htop : ((2 ^ 128 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hcancel : ((2 ^ 128 : ℕ) : ℝ≥0∞) ^ head * (((2 ^ 128 : ℕ) : ℝ≥0∞)⁻¹) ^ head = 1 := by
    rw [← _root_.mul_pow, ENNReal.mul_inv_cancel hne htop, _root_.one_pow]
  refine (blockHit_prob_le_of_card
    (fun before s => ncard_tailAccept_le hr read round parse head (round.length p) before s)
    hq).trans_eq ?_
  rw [bound_mul, bound_natCast, bound_error _ (by
    change round.space p ≠ 0
    rw [hspace]
    positivity)]
  change _ = _ * ((round.setSize p : ℝ≥0∞) / ((round.space p * 2 ^ round.work p : ℕ) : ℝ≥0∞))
  rw [hspace, hwork, _root_.pow_zero, Nat.mul_one, _root_.div_eq_mul_inv,
    show (((2 ^ 128) ^ round.length p : ℕ) : ℝ≥0∞) = ((2 ^ 128 : ℕ) : ℝ≥0∞) ^ round.length p from
      Nat.cast_pow _ _, ENNReal.inv_pow,
    show (((2 ^ 128) ^ head * round.setSize p : ℕ) : ℝ≥0∞)
      = ((2 ^ 128 : ℕ) : ℝ≥0∞) ^ head * (round.setSize p : ℝ≥0∞) by
      rw [Nat.cast_mul, Nat.cast_pow], _root_.pow_add]
  congr 1
  calc ((2 ^ 128 : ℕ) : ℝ≥0∞) ^ head * (round.setSize p : ℝ≥0∞)
        * ((((2 ^ 128 : ℕ) : ℝ≥0∞)⁻¹) ^ head * (((2 ^ 128 : ℕ) : ℝ≥0∞)⁻¹) ^ round.length p)
      = (((2 ^ 128 : ℕ) : ℝ≥0∞) ^ head * (((2 ^ 128 : ℕ) : ℝ≥0∞)⁻¹) ^ head)
        * ((round.setSize p : ℝ≥0∞) * (((2 ^ 128 : ℕ) : ℝ≥0∞)⁻¹) ^ round.length p) := by ring
    _ = (round.setSize p : ℝ≥0∞) * (((2 ^ 128 : ℕ) : ℝ≥0∞)⁻¹) ^ round.length p := by
        rw [hcancel, _root_.one_mul]

/-! ## The points of a fold, in a run -/

/-- **What a fold samples first and last.** A fold that ran from `s` sampled its points from
`s`. It ended with a proof of work, from a state that grew from `s`, and a batch after it, and
the state that it left is the one after that batch. -/
theorem fold_ends {O : blake3.Tables} {known : List blake3.Query}
    {foldWork batchWork samples : ℕ} {first : Bool} {s s' : Exchange} {f : Fold}
    (h : Stepped O known (fold foldWork batchWork samples first) s f s') :
    Sampled O known samples s.transcript f.points
      ∧ ∃ t nonce, Grown s t
        ∧ Sampled O known (samples + 1) (afterWork t.transcript nonce) f.batch
        ∧ s'.transcript = afterBlock O (afterWork t.transcript nonce) (samples + 1) := by
  unfold fold at h
  obtain ⟨deep, s₁, h₁, h⟩ := h.bind
  obtain ⟨evaluations, s₂, h₂, h⟩ := h.bind
  obtain ⟨polynomial, s₃, h₃, h⟩ := h.bind
  obtain ⟨worked, s₄, h₄, h⟩ := h.bind
  obtain ⟨challenge, s₅, h₅, h⟩ := h.bind
  by_cases hzero : first = true ∧ challenge.headD 0 = 0
  · simp only [hzero, and_self, ↓reduceIte] at h
    exact absurd h.result (by rw [result_refuseFor]; simp)
  · simp only [hzero, ↓reduceIte] at h
    obtain ⟨worked', s₆, h₆, h⟩ := h.bind
    obtain ⟨batch, s₇, h₇, h⟩ := h.bind
    have hresult := h.result
    rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at hresult
    obtain ⟨rfl, rfl⟩ := hresult
    obtain ⟨nonce, hs₆, -⟩ := walk_work h₆
    have hsampled := sampled_of_stepped h₇
    rw [hs₆] at hsampled
    have hs₇ := h₇.result
    rw [result_points, Except.ok.injEq, Prod.mk.injEq] at hs₇
    refine ⟨sampled_of_stepped h₁, s₅, nonce, ?_, hsampled,
      (congrArg Exchange.transcript hs₇.2).symm.trans
        (congrArg (fun u => afterBlock O u (samples + 1)) hs₆)⟩
    exact (grown_points h₁.result).trans ((grown_fields h₂.result).trans
      ((grown_fields h₃.result).trans ((grown_work h₄.result).trans (grown_points h₅.result))))

/-- **The points of a fold of a level.** The folds, run from `e`, come to the fold of each
index at a state that grew from `e`, and that fold sampled its points from it. The state
before the first fold is `e`. The state before another fold is the one after the batch of the
fold before, which was sampled behind a proof of work from a state that grew from `e`. -/
theorem points_of_folds {O : blake3.Tables} {known : List blake3.Query}
    {foldWork batchWork : ℕ} :
    ∀ {samples : List ℕ} {first : Bool} {e last : Exchange} {fs : List Fold},
      Stepped O known (folds foldWork batchWork samples first) e fs last →
      ∀ {index : ℕ}, index < samples.length →
      ∃ s f, FoldsAt O foldWork batchWork samples first e fs index s ∧ fs[index]? = some f
        ∧ Grown e s ∧ Sampled O known (samples.getD index 0) s.transcript f.points
        ∧ (index = 0 → s = e)
        ∧ ∀ i, index = i + 1 → ∃ t nonce g, fs[i]? = some g ∧ Grown e t
          ∧ Sampled O known (samples.getD i 0 + 1) (afterWork t.transcript nonce) g.batch
          ∧ s.transcript = afterBlock O (afterWork t.transcript nonce) (samples.getD i 0 + 1)
  | [], _, _, _, _, _, _, hindex => absurd hindex (Nat.not_lt_zero _)
  | samples :: rest, first, e, last, fs, h, index, hindex => by
    rw [folds] at h
    obtain ⟨head, s₁, hhead, h⟩ := h.bind
    obtain ⟨tail, s₂, htail, h⟩ := h.bind
    have hresult := h.result
    rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at hresult
    obtain ⟨rfl, -⟩ := hresult
    obtain ⟨hpoints, t, nonce, hgrown, hbatch, hstate⟩ := fold_ends hhead
    cases index with
    | zero =>
      exact ⟨e, head, rfl, rfl, Grown.of_eq rfl, hpoints, fun _ => rfl,
        fun i hi => absurd hi (by omega)⟩
    | succ index =>
      obtain ⟨s, f, hat, hf, hgrown', hsampled, hzero, hsucc⟩ :=
        points_of_folds htail (Nat.lt_of_succ_lt_succ hindex)
      refine ⟨s, f, ⟨s₁, hhead.result, hat⟩, hf, (grown_fold hhead.result).trans hgrown',
        hsampled, fun h => absurd h (by omega), fun i hi => ?_⟩
      have hi' : i = index := by omega
      subst hi'
      cases i with
      | zero =>
        obtain rfl := hzero rfl
        exact ⟨t, nonce, head, rfl, hgrown, hbatch, hstate⟩
      | succ j =>
        obtain ⟨t', nonce', g, hg, hgrown'', hbatch', hstate'⟩ := hsucc j rfl
        exact ⟨t', nonce', g, hg, (grown_fold hhead.result).trans hgrown'', hbatch', hstate'⟩

/-- **The batch before the points of a fold**: the first batch, the batch between the levels,
or the batch of the fold before. -/
def batchBefore : Tier → ℕ → Round
  | .first, 0 => .batch
  | .second, 0 => .join
  | tier, index + 1 => .fold tier index .batch

/-- The batch before the points of a fold is behind a proof of work. -/
theorem behindWork_batchBefore (tier : Tier) (index : ℕ) : BehindWork (batchBefore tier index) := by
  cases tier <;> cases index <;> exact trivial

/-- **The block that ends with the points of a fold.** Take an accepted exchange with two
binding points, and the points of a fold that is among the rounds. There is a state `t` before
a proof of work, which grew from the start's, and a batch of as many elements as the batch
before the points has, sampled after the work. The station `s` of the points is the state
after that batch, and the run sampled the points from it. -/
theorem tail_of_ran {O : blake3.Tables} {known : List blake3.Query} {attempts : ℕ}
    {p : Policy} {claim : PackedClaim} {extended bindingPoints : List F128} {e last : Exchange}
    {m : Messages} {st : Stations} (hpoints : bindingPoints.length = 2)
    (hrun : (exchange (· * ·) attempts p p.firstSecurity p.secondSecurity claim extended
      bindingPoints).result O e = .ok (m, last))
    (hran : Ran O known attempts p p.firstSecurity p.secondSecurity claim bindingPoints e m st)
    {tier : Tier} {index : ℕ} (hround : Round.fold tier index .points ∈ rounds p)
    {challenge : List F128}
    (hchallenge : m.challenge (.fold tier index .points) = some challenge) :
    ∃ (t s : Exchange) (nonce : UInt64) (batch : List F128),
      Grown e t ∧ (tier = .second → Grown st.rooted t) ∧ Grown e s
        ∧ Station O p e m st (.fold tier index .points) s
        ∧ Sampled O known ((batchBefore tier index).length p) (afterWork t.transcript nonce)
          batch
        ∧ s.transcript
          = afterBlock O (afterWork t.transcript nonce) ((batchBefore tier index).length p)
        ∧ Sampled O known (Round.length p (.fold tier index .points)) s.transcript
          challenge := by
  obtain ⟨hread, -⟩ := Beep.of_exchange hrun
  obtain ⟨hrootedQueried, hrootedJoined⟩ := hran.grown_rooted
  obtain ⟨hworked, hbatched, hfolded, hrooted, hpinned, hclaimed, hqueried, hjoining, hjoined⟩ :=
    hran.grown
  have hindex := index_lt_of_mem_rounds hround
  cases tier with
  | first =>
    have hlength : index < (foldSamples p.firstSecurity p.packedLog p.first.lanesLog).length := by
      rw [foldSamples, List.length_map, List.length_range]
      exact hindex
    obtain ⟨s, f, hat, hf, hgrown, hsampled, hzero, hsucc⟩ :=
      points_of_folds hran.firstFolds hlength
    have hfold : challenge = f.points := by
      change (m.folded.first)[index]?.map (·.part .points) = some challenge at hchallenge
      rw [hf, Option.map_some, Option.some.injEq] at hchallenge
      exact hchallenge.symm
    subst hfold
    rw [Beep.Analysis.getD_foldSamples p.firstSecurity p.packedLog
      (lanesLog := p.first.lanesLog) hindex] at hsampled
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
      rw [Beep.Analysis.getD_foldSamples p.firstSecurity p.packedLog
        (lanesLog := p.first.lanesLog) (Nat.lt_of_succ_lt hindex)] at hbatch hstate
      exact ⟨t, s, nonce, g.batch, hbatched.trans hgrown', fun h => absurd h (by decide),
        hbatched.trans hgrown, ⟨s, hat, rfl⟩, hbatch, hstate, hsampled⟩
  | second =>
    have hlength : index
        < (foldSamples p.secondSecurity p.secondLog p.second.lanesLog).length := by
      rw [foldSamples, List.length_map, List.length_range]
      exact hindex
    obtain ⟨s, f, hat, hf, hgrown, hsampled, hzero, hsucc⟩ :=
      points_of_folds hran.secondFolds hlength
    have hfold : challenge = f.points := by
      change (m.folded.second)[index]?.map (·.part .points) = some challenge at hchallenge
      rw [hf, Option.map_some, Option.some.injEq] at hchallenge
      exact hchallenge.symm
    subst hfold
    rw [Beep.Analysis.getD_foldSamples p.secondSecurity p.secondLog
      (lanesLog := p.second.lanesLog) hindex] at hsampled
    cases index with
    | zero =>
      obtain rfl := hzero rfl
      obtain ⟨nonce, hstate, -⟩ := walk_work hran.joinWork
      have hbatch := sampled_of_stepped hran.join
      have hresult := hran.join.result
      rw [result_points, Except.ok.injEq, Prod.mk.injEq] at hresult
      have hpin : m.folded.pinClaims.length = Beep.pinSamples p := by
        have hpinned := hran.pin.result
        rw [result_points, Except.ok.injEq, Prod.mk.injEq] at hpinned
        rw [Beep.of_fields hran.pinClaims.result, ← hpinned.1, length_blockOf]
        rfl
      rw [hstate, hpin, hread.first_queries] at hbatch
      rw [hpin, hread.first_queries] at hresult
      exact ⟨st.queried, st.joined, nonce, m.folded.join, hqueried, fun _ => hrootedQueried,
        hjoined, ⟨st.joined, hat, rfl⟩, hbatch,
        (congrArg Exchange.transcript hresult.2).symm.trans
          (congrArg (fun u => afterBlock O u (Round.length p .join)) hstate), hsampled⟩
    | succ i =>
      obtain ⟨t, nonce, g, hg, hgrown', hbatch, hstate⟩ := hsucc i rfl
      rw [Beep.Analysis.getD_foldSamples p.secondSecurity p.secondLog
        (lanesLog := p.second.lanesLog) (Nat.lt_of_succ_lt hindex)] at hbatch hstate
      exact ⟨t, s, nonce, g.batch, hjoined.trans hgrown',
        fun _ => hrootedJoined.trans hgrown', hjoined.trans hgrown, ⟨s, hat, rfl⟩, hbatch,
        hstate, hsampled⟩

/-! ## The class of the points of a fold, and its tie -/

/-- **The class of the points of a fold**: the tails of the blocks that start with as many
elements as the batch before the points has. -/
def pointsWay {p : Policy} (read : Reading p)
    (parse : Round → List Transcript.Entry → Messages) (tier : Tier) (index : ℕ) : Way :=
  tailWay read (.fold tier index .points) (parse (.fold tier index .points))
    ((batchBefore tier index).length p)

/-- **The chance of the class of the points of a fold.** A computation with `q i` queries to
each oracle `i` goes wrong in the class with probability at most the number of its queries
times the round's term, which is the term of the round in `Counts.opening`. -/
theorem pointsWay_le {α : Type} {p : Policy} (hr : Beep.Analysis.Ranges p) (read : Reading p)
    (parse : Round → List Transcript.Entry → Messages) (tier : Tier) (index : ℕ)
    {G : Blake3Comp α} {q : Blake3Oracle → ℕ} (hq : G.QueryBound q) :
    (G.runRandom []).toOuterMeasure {y | (pointsWay read parse tier index).Bad y.2}
      ≤ bound ((∑ i, q i : ℕ) * (roundTerm p (.fold tier index .points)).error) :=
  tailWay_le hr read _ _ rfl rfl hq

/-- **The points of a fold in their set make the log bad.** Take an accepted exchange from the
opening's header, with weights for the whole committed message and two binding points, whose
queries are queries of a computation `G`. Take the points of a fold that is among the rounds,
and suppose that they are in the round's set, for what the header fixes and what came before
them, at the log before each query that touches the opening's transcript and, for a fold of
the second level, holds the root of that level. Then the log of `G` is bad in the class of the
points. -/
theorem foldPoints_bad {α : Type} {p : Policy} (read : Reading p)
    {parse : Round → List Transcript.Entry → Messages} {tier : Tier} {index : ℕ}
    (hreads : Reads p (.fold tier index .points) (parse (.fold tier index .points)))
    {offset : ℕ} (hoffset : SecondRootAt p offset) (G : Blake3Comp α) (O : blake3.Tables)
    {attempts : ℕ} {claim : PackedClaim} {extended bindingPoints : List F128}
    {e last : Exchange} {m : Messages}
    (he : e.transcript = (Transcript.new .opening).absorbAll (header p claim extended))
    (hlevels : e.levels = []) (hchecks : e.checks = []) (hreason : e.reason = none)
    (hextended : extended.length = 2 ^ p.packedLog) (hpoints : bindingPoints.length = 2)
    (hrun : (exchange (· * ·) attempts p p.firstSecurity p.secondSecurity claim extended
      bindingPoints).result O e = .ok (m, last))
    (hqueries : ∀ x ∈ Hinoki.Step.asked (exchange (· * ·) attempts p p.firstSecurity
      p.secondSecurity claim extended bindingPoints) O e, x ∈ G.queries O)
    (hround : Round.fold tier index .points ∈ rounds p) {challenge : List F128}
    (hchallenge : m.challenge (.fold tier index .points) = some challenge)
    (hset : ∀ after entry before, G.logFrom O [] = after ++ entry :: before →
      Touches p claim extended before entry.1 →
      ((Round.fold tier index .points).afterRoot = true →
        HoldsSecond offset m.folded.root before entry) →
      challenge ∈ roundSet read (.fold tier index .points) before
        (fixedOf claim extended (m.before (.fold tier index .points)))) :
    (pointsWay read parse tier index).Bad (G.logFrom O []) := by
  obtain ⟨st, hran⟩ := ran_of_exchange (Stepped.of_result hrun)
  obtain ⟨t, s, nonce, batch, hgrown, hrooted, hgrown', hstation, hbatch, hstate, hsampled⟩ :=
    tail_of_ran hpoints hrun hran hround hchallenge
  -- The state after the proof of work: valid, with the header, and it starts a block.
  have hcontext : t.transcript.context = .opening := by
    rw [hgrown.context, he]
    rfl
  obtain ⟨trail, htrail⟩ := hgrown.history
    (before := (header p claim extended).map Transcript.Entry.absorbed) (trail := []) (by
      rw [he, history_header, List.append_nil])
  rw [List.nil_append] at htrail
  have hvalid := valid_afterWork (hgrown.valid (he ▸ valid_header p claim extended)) nonce
  have hheader : HasHeader p claim extended (afterWork t.transcript nonce) :=
    ⟨hcontext, trail ++ [.absorbed (encodeU64 nonce.toNat)], by
      change t.transcript.history ++ [_] = _
      rw [htrail, List.append_assoc]⟩
  -- The station of the points is the state after the batch, which the batch fixes.
  obtain ⟨-, ⟨trail', hstate'⟩, hbefore⟩ :=
    station_of_header hreads he hlevels hchecks hreason hextended hpoints hran hstation hgrown'
  have hlength : batch.length = (batchBefore tier index).length p := by
    rw [← hbatch.block_eq, length_blockOf]
  have hs : s.transcript = sampledWith (afterWork t.transcript nonce) batch := by
    rw [hstate, afterBlock_eq_sampledWith, hbatch.block_eq]
  have hblock : blockOf O (afterWork t.transcript nonce)
      ((batchBefore tier index).length p + Round.length p (.fold tier index .points))
      = batch ++ challenge := by
    rw [blockOf_add, hbatch.block_eq, ← hstate, hsampled.block_eq]
  change BlockHit (tailAccept read (.fold tier index .points)
    (parse (.fold tier index .points)) ((batchBefore tier index).length p))
    ((batchBefore tier index).length p + Round.length p (.fold tier index .points))
    (G.logFrom O [])
  refine blockHit_logFrom G O hvalid (startsBlock_afterWork _ _)
    (Nat.add_pos_left (length_pos_of_behindWork p (behindWork_batchBefore tier index)) _)
    (fun x hx => ?_) fun after entry before hlog hin => ?_
  · rw [blockQueries_add] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hqueries x (hbatch.queries x hx)
    · rw [← hstate] at hx
      exact hqueries x (hsampled.queries x hx)
  · rw [tailAccept, hblock, List.take_left' hlength, List.drop_left' hlength, ← hs]
    refine (roundAccept_iff _ _ _ _ _ _).mpr ⟨fixedOf claim extended (m.before _),
      ⟨hextended, ⟨claim.context, trail', hstate'⟩, hbefore⟩,
      hset after entry before hlog (touches_of_inBlock hvalid hheader hin before)
        fun hafter => ?_⟩
    cases tier with
    | first => exact absurd hafter (by simp [Round.afterRoot])
    | second =>
      obtain ⟨more, hmore⟩ := (hrooted rfl).history hran.history_rooted
      exact holdsSecond_of_inBlock hheader.1
        (pre := st.folded.transcript.history)
        (post := more ++ [.absorbed (encodeU64 nonce.toNat)]) (by
          change t.transcript.history ++ [_] = _
          rw [hmore]
          simp)
        (hoffset O _ attempts claim extended bindingPoints e m st hpoints hextended he hran)
        before hin

end PQZcash.Hinoki.Composition.Opening
