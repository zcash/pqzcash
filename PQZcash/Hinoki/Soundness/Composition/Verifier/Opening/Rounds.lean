module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.Merkle
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.Walk

@[expose] public section

/-!
# The state that a round's block is sampled from

A round of the opening has a block of field elements. This file follows an accepted run of
`Beep.exchange` to the block of each round, and says from which state of the exchange it is
taken, which queries it asks, and that the block is the round's challenge.

## The stations

`Stations` are the states of the exchange after each of its steps, and `Ran` says that each
step ran from one station to the next, with the part of the messages that it read or sampled as
its result (`ran_of_exchange`). The folds of a level are a list: `FoldsAt` is the state before
the fold of an index, and `FoldStation` the state inside a fold before its challenge or before
its batch.

`Station O p e m st round s` puts these together: `s` is the state of the exchange when it
comes to the round's block, or to the proof of work in front of it. It is defined by the runs
of the steps before, so there is one such state.

## What the block of a round is

* `worked_of_ran`: for a round whose block is behind a proof of work (`BehindWork`: the first
  batch, the challenge and the batch of a fold, the batch between the levels), the run asked
  for the digest of the station's transcript and for the work, which passed, and for the
  queries of the block, and the block is the round's challenge (`Worked`).
* `sampled_pin`: the points that bind the second level are sampled from the station after the
  root of the second level, which ends with that root (`Sampled`).

Each station's transcript is that of the start with more entries (`Grown`), so it is valid and
has the context of the opening.

## The hypothesis that the ties take

`Reads p round parse`: for an exchange that starts from the opening's header, `parse` reads
what the exchange read and sampled before the round from the history of the transcript at the
round's station. It says that the state of the transcript fixes what came before the round, by
a function. The start is fixed, with weights for the whole committed message and nothing
recorded yet, so that two runs which come to one state started from the same transcript: this
is the form that `Composition.Frame.Same.of_prefixes` gives, for steps that are recorded.

## What is proved, and what is not

Proved: the stations, and the blocks of the rounds above, for every accepted run. Not proved
here: `Reads`. It is proved of `parse` for every round in
`PQZcash/Hinoki/Soundness/Composition/Verifier/Opening/Parse.lean`. The points of a fold are
not here: they are sampled right after the batch before them, with no message in between, so
their block does not start at a state that ends with a message.
`PQZcash/Hinoki/Soundness/Composition/Verifier/Opening/FoldPoints.lean` takes them with that
batch. The positions of a level's queries are not here either: they are not a block of a fixed
number of field elements. `Ran` has the run of each level's queries, and
`PQZcash/Hinoki/Soundness/Composition/Verifier/Opening/Positions.lean` follows it to the
positions.
-/

namespace PQZcash.Hinoki.Composition.Opening

open CompPoly PQZcash.Fields BF128Ghash
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open RingSwitch (PackedClaim)
open Beep (Exchange Fold Folded Messages Policy Security Round Tier Part points work fields
  hashes fold folds positions exchange foldSamples foldPoint firstClaim cut rounds
  foldRounds pinSamples result_refuseFor result_lift noRows header finalRows dot)

/-! ## The queries of a level grow the transcript -/

/-- The positions of a level's queries are sampled, which grows the transcript. -/
theorem grown_positions {O : blake3.Tables} {modulus count : ℕ} :
    ∀ {attempts : ℕ} {found out : List ℕ} {s s' : Exchange},
      (positions modulus count found attempts).result O s = .ok (out, s') → Grown s s'
  | 0, found, out, s, s', h => by
    rw [positions] at h
    split at h
    · rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
      exact Grown.of_eq (by rw [h.2])
    · rw [result_refuseFor] at h
      exact absurd h (by simp)
  | attempts + 1, found, out, s, s', h => by
    rw [positions] at h
    split at h
    · rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
      exact Grown.of_eq (by rw [h.2])
    · obtain ⟨current, state, hget, h⟩ := Step.of_result_bind h
      rw [Step.result_get, Except.ok.injEq, Prod.mk.injEq] at hget
      obtain ⟨rfl, rfl⟩ := hget
      obtain ⟨⟨bytes, sampled⟩, state, hsample, h⟩ := Step.of_result_bind h
      rw [result_lift, Except.ok.injEq, Prod.mk.injEq] at hsample
      obtain ⟨hsample, rfl⟩ := hsample
      obtain ⟨rfl, rfl⟩ : bytes = ((s.transcript.sample 16).runTables O).1
          ∧ sampled = ((s.transcript.sample 16).runTables O).2 :=
        ⟨(congrArg Prod.fst hsample).symm, (congrArg Prod.snd hsample).symm⟩
      dsimp only at h
      obtain ⟨done, state, hset, h⟩ := Step.of_result_bind h
      rw [result_set, Except.ok.injEq, Prod.mk.injEq] at hset
      refine Grown.trans ⟨[.sampled ((s.transcript.sample 16).runTables O).1.toList], ?_,
        fun x hx => ?_⟩ (grown_positions h)
      · rw [← hset.2]
        rfl
      · rw [List.mem_singleton.mp hx]
        change ((s.transcript.sample 16).runTables O).1.toList.length < 2 ^ 64
        rw [Vector.length_toList]
        norm_num

/-- The queries of a level grow the transcript, if the reading of their rows does. -/
theorem grown_queries {O : blake3.Tables} {attempts queryWork : ℕ} {security : Security}
    {root : Digest} {point : List F128} {claim : F128}
    {rows : List ℕ → Beep.Step (List (List F128))}
    (hrows : ∀ indices s a s', (rows indices).result O s = .ok (a, s') → Grown s s')
    {s s' : Exchange} {opening : Merkle.Opening}
    (h : (Beep.queries attempts queryWork security root point claim rows).result O s
      = .ok (opening, s')) : Grown s s' := by
  unfold Beep.queries at h
  obtain ⟨worked, s₁, h₁, h⟩ := Step.of_result_bind h
  obtain ⟨indices, s₂, h₂, h⟩ := Step.of_result_bind h
  obtain ⟨recorded, s₃, h₃, h⟩ := Step.of_result_bind h
  obtain ⟨opened, s₄, h₄, h⟩ := Step.of_result_bind h
  obtain ⟨siblings, s₅, h₅, h⟩ := Step.of_result_bind h
  obtain ⟨salts, s₆, h₆, h⟩ := Step.of_result_bind h
  dsimp only at h
  obtain ⟨authentic, s₇, h₇, h⟩ := Step.of_result_bind h
  obtain ⟨checked, s₈, h₈, h⟩ := Step.of_result_bind h
  rw [result_modify, Except.ok.injEq, Prod.mk.injEq] at h₃ h₈
  rw [result_lift, Except.ok.injEq, Prod.mk.injEq] at h₇
  split at h
  · rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    have h₃' : Grown s₂ s₃ := Grown.of_eq (by rw [← h₃.2])
    have h₇' : Grown s₆ s₇ := Grown.of_eq (by rw [h₇.2])
    have h₈' : Grown s₇ s₈ := Grown.of_eq (by rw [← h₈.2])
    rw [← h.2]
    exact (grown_work h₁).trans ((grown_positions h₂).trans (h₃'.trans
      ((hrows _ _ _ _ h₄).trans ((grown_hashes h₅).trans ((grown_hashes h₆).trans
        (h₇'.trans h₈'))))))
  · rw [result_refuseFor] at h
    exact absurd h (by simp)

/-- A block has as many elements as were sampled. -/
theorem length_blockOf (O : blake3.Tables) : ∀ (count : ℕ) (t : Transcript),
    (blockOf O t count).length = count
  | 0, _ => rfl
  | count + 1, _ => congrArg Nat.succ (length_blockOf O count _)

/-! ## The stations of the exchange -/

/-- **The states of the exchange after each of its steps**, up to the final message. -/
structure Stations where
  /-- After the first proof of work. -/
  worked : Exchange
  /-- After the first batch. -/
  batched : Exchange
  /-- After the folds of the first level. -/
  folded : Exchange
  /-- After the root of the second level. -/
  rooted : Exchange
  /-- After the points that bind the second level. -/
  pinned : Exchange
  /-- After the evaluations at those points. -/
  claimed : Exchange
  /-- After the queries of the first level. -/
  queried : Exchange
  /-- After the proof of work of the batch between the levels. -/
  joining : Exchange
  /-- After the batch between the levels. -/
  joined : Exchange
  /-- After the folds of the second level. -/
  refolded : Exchange
  /-- After the final message. -/
  final : Exchange

/-- **The steps of an accepted exchange ran from station to station**, each with the part of
the messages `m` that it read or sampled as its result, and with its queries among `known`. -/
structure Ran (O : blake3.Tables) (known : List blake3.Query) (attempts : ℕ) (p : Policy)
    (first second : Security) (claim : PackedClaim) (bindingPoints : List F128) (e : Exchange)
    (m : Messages) (st : Stations) : Prop where
  /-- The first proof of work. -/
  firstWork : Stepped O known (work first.batchWork) e ⟨⟩ st.worked
  /-- The first batch. -/
  batch : Stepped O known (points (bindingPoints.length + 1)) st.worked m.folded.batch
    st.batched
  /-- The folds of the first level. -/
  firstFolds : Stepped O known (folds first.foldWork first.batchWork
    (foldSamples first p.packedLog p.first.lanesLog) true) st.batched m.folded.first st.folded
  /-- The root of the second level. -/
  root : ∃ roots, Stepped O known (hashes 1) st.folded roots st.rooted
    ∧ m.folded.root = roots.headD (Vector.replicate 32 0)
  /-- The points that bind the second level. -/
  pin : Stepped O known (points (second.bindingSamples p.secondLog)) st.rooted
    m.folded.pinPoints st.pinned
  /-- The evaluations at those points. -/
  pinClaims : Stepped O known (fields m.folded.pinPoints.length) st.pinned m.folded.pinClaims
    st.claimed
  /-- The queries of the first level. -/
  firstQueries : Stepped O known
    (Beep.queries attempts p.queryWork first claim.root (foldPoint m.folded.first)
      (firstClaim (· * ·) claim.target claim.bindingValues m.folded.batch m.folded.first)
      (fun _ => fields (first.queries * 2 ^ p.first.lanesLog) >>= fun values =>
        Pure.pure (cut (2 ^ p.first.lanesLog) first.queries values)))
    st.claimed m.folded.opening st.queried
  /-- The proof of work of the batch between the levels. -/
  joinWork : Stepped O known (work second.batchWork) st.queried ⟨⟩ st.joining
  /-- The batch between the levels. -/
  join : Stepped O known
    (points (1 + m.folded.pinClaims.length + m.folded.opening.rows.length)) st.joining
    m.folded.join st.joined
  /-- The folds of the second level. -/
  secondFolds : Stepped O known (folds second.foldWork second.batchWork
    (foldSamples second p.secondLog p.second.lanesLog) false) st.joined m.folded.second
    st.refolded
  /-- The final message. -/
  final : Stepped O known (fields (2 ^ p.finalLog)) st.refolded m.folded.final st.final
  /-- The queries of the second level, which come last. -/
  secondQueries : ∃ last, Stepped O known
    (Beep.queries attempts p.queryWork second m.folded.root (foldPoint m.folded.second)
      (m.folded.secondClaim (· * ·) claim.target claim.bindingValues)
      (fun indices =>
        finalRows (· * ·) (Bitz.eqTable (· * ·) (foldPoint m.folded.second)).toList
          (indices.map fun position =>
            dot (· * ·) m.folded.final
              ((Beep.NovelBasis.new (· * ·) p.packedLog).weights (· * ·) p.finalLog
                (fieldOfNat position)))))
    st.final m.opening last

/-- **An accepted exchange ran from station to station.** -/
theorem ran_of_exchange {O : blake3.Tables} {known : List blake3.Query} {attempts : ℕ}
    {p : Policy} {first second : Security} {claim : PackedClaim}
    {extended bindingPoints : List F128} {e last : Exchange} {m : Messages}
    (h : Stepped O known (exchange (· * ·) attempts p first second claim extended bindingPoints)
      e m last) :
    ∃ st : Stations, Ran O known attempts p first second claim bindingPoints e m st := by
  unfold exchange at h
  dsimp only at h
  obtain ⟨worked, s₁, h₁, h⟩ := h.bind
  obtain ⟨batch, s₂, h₂, h⟩ := h.bind
  obtain ⟨firstFolds, s₃, h₃, h⟩ := h.bind
  obtain ⟨roots, s₄, h₄, h⟩ := h.bind
  obtain ⟨pinPoints, s₅, h₅, h⟩ := h.bind
  obtain ⟨pinClaims, s₆, h₆, h⟩ := h.bind
  obtain ⟨firstOpening, s₇, h₇, h⟩ := h.bind
  obtain ⟨joined, s₈, h₈, h⟩ := h.bind
  obtain ⟨join, s₉, h₉, h⟩ := h.bind
  obtain ⟨secondFolds, s₁₀, h₁₀, h⟩ := h.bind
  obtain ⟨final, s₁₁, h₁₁, h⟩ := h.bind
  rcases h.of_ite with ⟨-, h⟩ | ⟨-, h⟩
  · exact absurd h.result (by rw [result_refuseFor]; simp)
  · obtain ⟨secondOpening, s₁₂, h₁₂, h⟩ := h.bind
    obtain ⟨current, s₁₃, -, h⟩ := h.bind
    have hresult := h.result
    split at hresult
    · rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at hresult
      obtain ⟨rfl, -⟩ := hresult
      exact ⟨⟨s₁, s₂, s₃, s₄, s₅, s₆, s₇, s₈, s₉, s₁₀, s₁₁⟩,
        { firstWork := h₁, batch := h₂, firstFolds := h₃, root := ⟨roots, h₄, rfl⟩, pin := h₅
          pinClaims := h₆, firstQueries := h₇, joinWork := h₈, join := h₉
          secondFolds := h₁₀, final := h₁₁, secondQueries := ⟨s₁₂, h₁₂⟩ }⟩
    · rw [result_refuseFor] at hresult
      exact absurd hresult (by simp)

/-- **Every station's transcript grew from the start's**, up to the batch between the
levels. -/
theorem Ran.grown {O : blake3.Tables} {known : List blake3.Query} {attempts : ℕ} {p : Policy}
    {first second : Security} {claim : PackedClaim} {bindingPoints : List F128} {e : Exchange}
    {m : Messages} {st : Stations}
    (h : Ran O known attempts p first second claim bindingPoints e m st) :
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
  have h₇ := h₆.trans (grown_queries (fun indices s a s' hrows => by
    obtain ⟨values, state, hvalues, hrows⟩ := Step.of_result_bind hrows
    rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at hrows
    rw [← hrows.2]
    exact grown_fields hvalues) h.firstQueries.result)
  have h₈ := h₇.trans (grown_work h.joinWork.result)
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₈.trans (grown_points h.join.result)⟩

/-- The digest that 32 bytes are has those bytes. -/
theorem toList_digestOf {piece : List UInt8} (h : piece.length = 32) :
    (Beep.digestOf piece).toList = piece := by
  have hlist : (⟨piece.toArray, by simpa using h⟩ : Digest).toList = piece := by simp
  have hroot := digestOf_append (⟨piece.toArray, by simpa using h⟩ : Digest) []
  rw [List.append_nil, hlist] at hroot
  rw [hroot, hlist]

/-- **The root of the second level is the message that the transcript absorbs after the folds
of the first level.** -/
theorem Ran.history_rooted {O : blake3.Tables} {known : List blake3.Query} {attempts : ℕ}
    {p : Policy} {first second : Security} {claim : PackedClaim} {bindingPoints : List F128}
    {e : Exchange} {m : Messages} {st : Stations}
    (h : Ran O known attempts p first second claim bindingPoints e m st) :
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
theorem Ran.grown_rooted {O : blake3.Tables} {known : List blake3.Query} {attempts : ℕ}
    {p : Policy} {first second : Security} {claim : PackedClaim} {bindingPoints : List F128}
    {e : Exchange} {m : Messages} {st : Stations}
    (h : Ran O known attempts p first second claim bindingPoints e m st) :
    Grown st.rooted st.queried ∧ Grown st.rooted st.joined := by
  have h₅ := grown_points h.pin.result
  have h₆ := h₅.trans (grown_fields h.pinClaims.result)
  have h₇ := h₆.trans (grown_queries (fun indices s a s' hrows => by
    obtain ⟨values, state, hvalues, hrows⟩ := Step.of_result_bind hrows
    rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at hrows
    rw [← hrows.2]
    exact grown_fields hvalues) h.firstQueries.result)
  exact ⟨h₇, (h₇.trans (grown_work h.joinWork.result)).trans (grown_points h.join.result)⟩

/-! ## The stations of the folds -/

/-- **The state before a fold**: the folds of a level, run from `e` with the result `fs`, come
to the fold `index` at the state `s`. -/
def FoldsAt (O : blake3.Tables) (foldWork batchWork : ℕ) :
    List ℕ → Bool → Exchange → List Fold → ℕ → Exchange → Prop
  | _ :: _, _, e, _, 0, s => s = e
  | samples :: rest, first, e, f :: fs, index + 1, s =>
    ∃ e', (fold foldWork batchWork samples first).result O e = .ok (f, e')
      ∧ FoldsAt O foldWork batchWork rest false e' fs index s
  | _, _, _, _, _, _ => False

/-- **The state inside a fold before one of its challenges**, in a fold that runs from `s`: `s`
itself for the points, the state after the points, the evaluations and the polynomial for the
challenge, and the state after the proof of work and the challenge for the batch. -/
def FoldStation (O : blake3.Tables) (foldWork samples : ℕ) (s : Exchange) :
    Part → Exchange → Prop
  | .points, t => t = s
  | .challenge, t => ∃ deep s₁ evaluations s₂ polynomial,
    (points samples).result O s = .ok (deep, s₁)
      ∧ (fields (2 * samples)).result O s₁ = .ok (evaluations, s₂)
      ∧ (fields 2).result O s₂ = .ok (polynomial, t)
  | .batch, t => ∃ deep s₁ evaluations s₂ polynomial s₃ worked s₄ challenge,
    (points samples).result O s = .ok (deep, s₁)
      ∧ (fields (2 * samples)).result O s₁ = .ok (evaluations, s₂)
      ∧ (fields 2).result O s₂ = .ok (polynomial, s₃)
      ∧ (work foldWork).result O s₃ = .ok (worked, s₄)
      ∧ (points 1).result O s₄ = .ok (challenge, t)

/-- **The blocks of a fold.** A fold that ran from `s` has a state before its challenge and a
state before its batch. Each grew from `s`, and from each the run asked for the proof of work
and the block: the challenge, of one element, and the batch. -/
theorem worked_of_fold {O : blake3.Tables} {known : List blake3.Query}
    {foldWork batchWork samples : ℕ} {first : Bool} {s s' : Exchange} {f : Fold}
    (h : Stepped O known (fold foldWork batchWork samples first) s f s') :
    (∃ t nonce, FoldStation O foldWork samples s .challenge t ∧ Grown s t
        ∧ Worked O known foldWork 1 t.transcript nonce [f.challenge])
      ∧ ∃ t nonce, FoldStation O foldWork samples s .batch t ∧ Grown s t
        ∧ Worked O known batchWork (samples + 1) t.transcript nonce f.batch := by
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
    obtain ⟨rfl, -⟩ := hresult
    have hgrown₃ : Grown s s₃ :=
      (grown_points h₁.result).trans ((grown_fields h₂.result).trans (grown_fields h₃.result))
    have hgrown₅ : Grown s s₅ :=
      hgrown₃.trans ((grown_work h₄.result).trans (grown_points h₅.result))
    obtain ⟨nonce, hchallenge⟩ := worked_of_stepped h₄ h₅
    obtain ⟨nonce', hbatch⟩ := worked_of_stepped h₆ h₇
    have hone : [challenge.headD 0] = challenge := by
      rw [← hchallenge.block_eq]
      rfl
    refine ⟨⟨s₃, nonce, ⟨deep, s₁, evaluations, s₂, polynomial, h₁.result, h₂.result,
      h₃.result⟩, hgrown₃, ?_⟩, s₅, nonce', ⟨deep, s₁, evaluations, s₂, polynomial, s₃, worked,
      s₄, challenge, h₁.result, h₂.result, h₃.result, h₄.result, h₅.result⟩, hgrown₅, hbatch⟩
    change Worked O known foldWork 1 s₃.transcript nonce [challenge.headD 0]
    rw [hone]
    exact hchallenge

/-- **The blocks of the folds of a level.** The folds, run from `e`, come to the fold of each
index at a state that grew from `e`, and that fold has the two blocks of `worked_of_fold`. -/
theorem worked_of_folds {O : blake3.Tables} {known : List blake3.Query}
    {foldWork batchWork : ℕ} :
    ∀ {samples : List ℕ} {first : Bool} {e last : Exchange} {fs : List Fold},
      Stepped O known (folds foldWork batchWork samples first) e fs last →
      ∀ {index : ℕ}, index < samples.length →
      ∃ s f, FoldsAt O foldWork batchWork samples first e fs index s ∧ fs[index]? = some f
        ∧ Grown e s
        ∧ (∃ t nonce, FoldStation O foldWork (samples.getD index 0) s .challenge t ∧ Grown s t
          ∧ Worked O known foldWork 1 t.transcript nonce [f.challenge])
        ∧ ∃ t nonce, FoldStation O foldWork (samples.getD index 0) s .batch t ∧ Grown s t
          ∧ Worked O known batchWork (samples.getD index 0 + 1) t.transcript nonce f.batch
  | [], _, _, _, _, _, _, hindex => absurd hindex (Nat.not_lt_zero _)
  | samples :: rest, first, e, last, fs, h, index, hindex => by
    rw [folds] at h
    obtain ⟨head, s₁, hhead, h⟩ := h.bind
    obtain ⟨tail, s₂, htail, h⟩ := h.bind
    have hresult := h.result
    rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at hresult
    obtain ⟨rfl, -⟩ := hresult
    cases index with
    | zero =>
      obtain ⟨hchallenge, hbatch⟩ := worked_of_fold hhead
      exact ⟨e, head, rfl, rfl, Grown.of_eq rfl, hchallenge, hbatch⟩
    | succ index =>
      obtain ⟨s, f, hat, hf, hgrown, hblocks⟩ :=
        worked_of_folds htail (Nat.lt_of_succ_lt_succ hindex)
      exact ⟨s, f, ⟨s₁, hhead.result, hat⟩, hf, (grown_fold hhead.result).trans hgrown, hblocks⟩

/-! ## The station of a round -/

/-- **The station of a round**: the state of the exchange, in a run from `e` that read and
sampled `m` and went through the stations `st`, when it comes to the round's block, or to the
proof of work in front of it. The binding points have none: they are sampled before the
exchange. -/
def Station (O : blake3.Tables) (p : Policy) (e : Exchange) (m : Messages) (st : Stations) :
    Round → Exchange → Prop
  | .binding, _ => False
  | .batch, s => s = e
  | .fold .first index part, s => ∃ t,
    FoldsAt O p.firstSecurity.foldWork p.firstSecurity.batchWork
        (foldSamples p.firstSecurity p.packedLog p.first.lanesLog) true st.batched
        m.folded.first index t
      ∧ FoldStation O p.firstSecurity.foldWork
        ((foldSamples p.firstSecurity p.packedLog p.first.lanesLog).getD index 0) t part s
  | .pin, s => s = st.rooted
  | .queries .first, s => s = st.claimed
  | .join, s => s = st.queried
  | .fold .second index part, s => ∃ t,
    FoldsAt O p.secondSecurity.foldWork p.secondSecurity.batchWork
        (foldSamples p.secondSecurity p.secondLog p.second.lanesLog) false st.joined
        m.folded.second index t
      ∧ FoldStation O p.secondSecurity.foldWork
        ((foldSamples p.secondSecurity p.secondLog p.second.lanesLog).getD index 0) t part s
  | .queries .second, s => s = st.final

/-- **`parse` reads what the exchange read before a round.** Take an accepted exchange with two
binding points, from a state whose transcript is the opening's header for a claim, with weights
for the whole committed message, and which has recorded no level, no check and no refusal.
Take the station `s` of the round. Then what the exchange read and sampled before the round is
`parse` of the history of the transcript of `s`. So the state of the transcript at a round
fixes what came before the round. -/
def Reads (p : Policy) (round : Round) (parse : List Transcript.Entry → Messages) : Prop :=
  ∀ (O : blake3.Tables) (known : List blake3.Query) (attempts : ℕ) (claim : PackedClaim)
    (extended bindingPoints : List F128) (e : Exchange) (m : Messages) (st : Stations)
    (s : Exchange),
    bindingPoints.length = 2 → extended.length = 2 ^ p.packedLog →
    e.transcript = (Transcript.new .opening).absorbAll (header p claim extended) →
    e.levels = [] → e.checks = [] → e.reason = none →
    Ran O known attempts p p.firstSecurity p.secondSecurity claim bindingPoints e m st →
    Station O p e m st round s →
    m.before round = parse s.transcript.history

/-! ## The blocks of the rounds -/

/-- **The rounds whose block is behind a proof of work**: the first batch, the challenge and
the batch of a fold, and the batch between the levels. -/
def BehindWork : Round → Prop
  | .batch | .join | .fold _ _ .challenge | .fold _ _ .batch => True
  | _ => False

/-- A fold that is among the rounds of the opening is one of its level's folds. -/
theorem index_lt_of_mem_rounds {p : Policy} {tier : Tier} {index : ℕ} {part : Part}
    (h : Round.fold tier index part ∈ rounds p) : index < tier.folds p := by
  simp only [rounds, foldRounds, List.mem_cons, List.mem_append, List.mem_flatMap,
    List.mem_range, Round.fold.injEq, reduceCtorEq, false_or, or_false, List.not_mem_nil] at h
  rcases h with ⟨i, hi, h⟩ | ⟨i, hi, h⟩ <;>
    rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> exact hi

/-- **The block of a round behind a proof of work.** Take an accepted exchange with two binding
points, and a round whose block is behind a proof of work, with its challenge. Then the round
has a station whose transcript grew from the start's, and the run asked for the digest of that
transcript and for the work, which passed, and for the queries of the block, which is the
challenge. The station of a round that comes after the root of the second level grew from the
station of that root. -/
theorem worked_of_ran {O : blake3.Tables} {known : List blake3.Query} {attempts : ℕ}
    {p : Policy} {claim : PackedClaim} {extended bindingPoints : List F128} {e last : Exchange}
    {m : Messages} {st : Stations} (hpoints : bindingPoints.length = 2)
    (hrun : (exchange (· * ·) attempts p p.firstSecurity p.secondSecurity claim extended
      bindingPoints).result O e = .ok (m, last))
    (hran : Ran O known attempts p p.firstSecurity p.secondSecurity claim bindingPoints e m st)
    {round : Round} (hround : round ∈ rounds p) (hwork : BehindWork round)
    {challenge : List F128} (hchallenge : m.challenge round = some challenge) :
    ∃ s nonce, Station O p e m st round s ∧ Grown e s
      ∧ Worked O known (round.work p) (round.length p) s.transcript nonce challenge
      ∧ (round.afterRoot = true → Grown st.rooted s) := by
  obtain ⟨hread, -⟩ := Beep.of_exchange hrun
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
    have hpin : m.folded.pinClaims.length = pinSamples p := by
      have hresult := hran.pin.result
      rw [result_points, Except.ok.injEq, Prod.mk.injEq] at hresult
      rw [Beep.of_fields hran.pinClaims.result, ← hresult.1, length_blockOf]
      rfl
    rw [hpin, hread.first_queries] at hblock
    exact ⟨st.queried, nonce, rfl, hqueried, hblock, fun _ => hrootedQueried⟩
  | fold tier index part =>
    have hindex := index_lt_of_mem_rounds hround
    cases tier with
    | first =>
      have hlength : index < (foldSamples p.firstSecurity p.packedLog p.first.lanesLog).length := by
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
        rw [Beep.Analysis.getD_foldSamples p.firstSecurity p.packedLog
          (lanesLog := p.first.lanesLog) hindex] at hblock'
        exact ⟨t', nonce', ⟨s, hat, hstation'⟩, hbatched.trans (hgrown.trans hgrown''), hblock',
          fun h => absurd h (by simp [Round.afterRoot])⟩
    | second =>
      have hlength : index
          < (foldSamples p.secondSecurity p.secondLog p.second.lanesLog).length := by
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
        rw [Beep.Analysis.getD_foldSamples p.secondSecurity p.secondLog
          (lanesLog := p.second.lanesLog) hindex] at hblock'
        exact ⟨t', nonce', ⟨s, hat, hstation'⟩, hjoined.trans (hgrown.trans hgrown''), hblock',
          fun _ => hrootedJoined.trans (hgrown.trans hgrown'')⟩

/-- **The block of the points that bind the second level.** They are sampled from the station
after the root of the second level, whose transcript grew from the start's and ends with a
message, and the run asked for the queries of the block. -/
theorem sampled_pin {O : blake3.Tables} {known : List blake3.Query} {attempts : ℕ}
    {p : Policy} {claim : PackedClaim} {bindingPoints : List F128} {e : Exchange}
    {m : Messages} {st : Stations}
    (hran : Ran O known attempts p p.firstSecurity p.secondSecurity claim bindingPoints e m st) :
    Station O p e m st .pin st.rooted ∧ Grown e st.rooted ∧ StartsBlock st.rooted.transcript
      ∧ Sampled O known (Round.length p .pin) st.rooted.transcript m.folded.pinPoints := by
  obtain ⟨roots, hroot, -⟩ := hran.root
  exact ⟨rfl, hran.grown.2.2.2.1, startsBlock_of_hashes Nat.one_pos hroot.result,
    sampled_of_stepped hran.pin⟩

end PQZcash.Hinoki.Composition.Opening
