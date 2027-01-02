module

public import PQZcash.Hinoki.ZK.Retry

@[expose] public section

/-!
# A public-coin game played round by round

The interactive games of `Interactive` and `CompactS` draw every coin of the verifier before the
prover computes a message. A real prover sends message `i` before it sees challenge `i`. This
file states the game in that order and proves that an honest verifier cannot tell the two orders
apart: the round-by-round view has the law of the view of the game with all coins drawn first,
cut at the first public stop.

## The game

* A `Prover Ω C M Z` has private coins `ω : Ω`. `msg ω cs` is its message after the challenges
  `cs`, and `last ω cs` its final response after all challenges. Message `i` reads only the `i`
  challenges before it. This is the only restriction on the prover.
* `Prover.play` is the interleaved run. In each round the public test `halt` reads the
  transcript so far. If it holds, the run stops with that transcript. Otherwise the prover sends
  its message and the verifier draws a uniform challenge. After `n` rounds the prover sends its
  final response. `Prover.interleaved` draws the private coins first.
* `Prover.coinsFirst` draws all `n` challenges at once and computes the complete view
  `Prover.view`.
* `truncate halt` cuts a complete view at the first round before which `halt` holds. It is a
  public function of the view.

## Results

1. `Prover.interleaved_eq_coinsFirst`: the interleaved outcome has the law of
   `truncate halt` of the coins-first view. The challenges that a stopped run did not draw are
   averaged out (`Prover.play_eq_map_replay`).
2. `Prover.interleaved_passed`: if a view that passes the public test `good` belongs to a run
   that did not stop (`hgood`), then what a success-only publication keeps of an interleaved
   attempt (`passed good`) has the law of what it keeps of a coins-first attempt (`pass good`).
3. `Prover.interleaved_forget_eq`, `interleaved_successOnly_hvzk_capstone`: the same in the terms of
   `Retry`. A coins-first statement about what `Retry.forget` keeps gives perfect HVZK of the
   interleaved prover that retries and publishes the first passing attempt.

## What holds for a failed attempt

* Its transcript, stopped or complete, has the same law in both orders (result 1). This is a
  statement about one world. It compares no prover with a simulator.
* The success-only statements read of a failed attempt only that it failed. `classify` takes
  any function `shown` of a failed outcome as its payload, and `Retry.forget` removes it. So no
  hypothesis is made on the messages that a failed attempt has sent, and none on the round at
  which it stopped.
* Nothing more holds in general. `RoundsToy` has a prover whose stopped attempts show the
  witness, and whose passing attempts are simulated exactly.

## What is not covered

* The verifier is honest: every challenge is uniform on `C` and independent of the transcript.
* `halt` reads the public transcript. A stop that reads the private coins or a hidden state is
  not modelled.
* One type `C` for all challenges and one type `M` for all messages. A protocol with challenges
  of several types uses a common block type and public decoding functions inside `msg`.
-/

namespace PQZcash.Hinoki.ZK.Rounds

open PQZcash.Oracle
open scoped ENNReal

variable {Ω C M Z A : Type*}

/-- The honest prover of a public-coin protocol in rounds. `Ω` is its private state: the witness
and its coins. `msg ω cs` is the message that it sends after the challenges `cs`, and
`last ω cs` its final response after all challenges. -/
structure Prover (Ω C M Z : Type*) where
  /-- The message after the challenges `cs`, before the next challenge. -/
  msg : Ω → List C → M
  /-- The final response, after all challenges. -/
  last : Ω → List C → Z

/-- A complete view: each round's message with the challenge that followed it, and the final
response. -/
abbrev View (M C Z : Type*) := List (M × C) × Z

/-- How an attempt ends: `done v` with the complete view, or `abort tr` with the transcript `tr`
of the rounds that ran before a public stop. -/
abbrev Outcome (M C Z : Type*) := Result (List (M × C)) (View M C Z)

namespace Prover

variable (G : Prover Ω C M Z)

/-- The transcript of the rounds that draw the challenges `tail`, after the challenges `pre`. -/
def rounds (ω : Ω) : List C → List C → List (M × C)
  | _, [] => []
  | pre, c :: tail => (G.msg ω pre, c) :: rounds ω (pre ++ [c]) tail

/-- The rounds of two runs of challenges, one after the other. -/
theorem rounds_append (ω : Ω) (pre t₁ t₂ : List C) :
    G.rounds ω pre (t₁ ++ t₂) = G.rounds ω pre t₁ ++ G.rounds ω (pre ++ t₁) t₂ := by
  induction t₁ generalizing pre with
  | nil => simp [rounds]
  | cons c t ih => simp [rounds, ih, List.append_assoc]

/-- One more round adds the next message and its challenge. -/
theorem rounds_snoc (ω : Ω) (cs : List C) (c : C) :
    G.rounds ω [] (cs ++ [c]) = G.rounds ω [] cs ++ [(G.msg ω cs, c)] := by
  rw [rounds_append, List.nil_append]
  rfl

/-- The challenges of a transcript are the challenges that were drawn. -/
theorem map_snd_rounds (ω : Ω) (pre tail : List C) :
    (G.rounds ω pre tail).map Prod.snd = tail := by
  induction tail generalizing pre with
  | nil => rfl
  | cons c t ih => simp [rounds, ih]

/-- A transcript has one entry for each challenge. -/
theorem length_rounds (ω : Ω) (pre tail : List C) : (G.rounds ω pre tail).length = tail.length := by
  rw [← List.length_map (f := Prod.snd), map_snd_rounds]

/-- The first rounds of a transcript are the transcript of the first challenges: a message does
not read a later challenge. -/
theorem take_rounds (ω : Ω) (pre tail : List C) (i : ℕ) :
    (G.rounds ω pre tail).take i = G.rounds ω pre (tail.take i) := by
  induction tail generalizing pre i with
  | nil => simp [rounds]
  | cons c t ih =>
    cases i with
    | zero => simp [rounds]
    | succ i => simp [rounds, ih]

/-- The complete view of the run with the challenges `cs`. -/
def view (ω : Ω) (cs : List C) : View M C Z :=
  (G.rounds ω [] cs, G.last ω cs)

/-- The run on a tape of challenges, from the transcript `tr`. It reads the tape one challenge
at a time and stops before a round when `halt` holds of the transcript so far. The challenges
after a stop are not read. -/
def replay (halt : List (M × C) → Bool) (ω : Ω) : List (M × C) → List C → Outcome M C Z
  | tr, [] => .done (tr, G.last ω (tr.map Prod.snd))
  | tr, c :: tail =>
    if halt tr then .abort tr
    else replay halt ω (tr ++ [(G.msg ω (tr.map Prod.snd), c)]) tail

section Play

variable [Fintype C] [Nonempty C]

/-- The interleaved run of `k` more rounds from the public transcript `tr`, for the private
state `ω`. Before each round the public test `halt` reads the transcript. If it holds, the run
stops and the outcome is that transcript. Otherwise the prover sends its message, computed from
`ω` and the challenges of `tr`, and then the verifier draws a uniform challenge. After the last
round the prover sends its final response. -/
noncomputable def play (halt : List (M × C) → Bool) (ω : Ω) :
    ℕ → List (M × C) → PMF (Outcome M C Z)
  | 0, tr => PMF.pure (.done (tr, G.last ω (tr.map Prod.snd)))
  | k + 1, tr =>
    if halt tr then PMF.pure (.abort tr)
    else (uniform C).bind fun c => play halt ω k (tr ++ [(G.msg ω (tr.map Prod.snd), c)])

/-- The interleaved game with an honest verifier: the private state is drawn from `μ`, and then
`n` rounds are played from the empty transcript. -/
noncomputable def interleaved (halt : List (M × C) → Bool) (n : ℕ) (μ : PMF Ω) :
    PMF (Outcome M C Z) :=
  μ.bind fun ω => G.play halt ω n []

/-- The coins-first game: the private state is drawn from `μ`, all `n` challenges are drawn at
once, and the complete view is computed from both. -/
noncomputable def coinsFirst (n : ℕ) (μ : PMF Ω) : PMF (View M C Z) :=
  μ.bind fun ω => (uniform (Fin n → C)).map fun cs => G.view ω (List.ofFn cs)

/-- The interleaved run is the run on a uniform tape. The interleaved verifier draws a
challenge only when its round is played. Drawing all `k` challenges first and reading them one
at a time gives the same law, because a stopped run does not depend on the challenges that it
did not read. -/
theorem play_eq_map_replay (halt : List (M × C) → Bool) (ω : Ω) :
    ∀ (k : ℕ) (tr : List (M × C)),
      G.play halt ω k tr = (uniform (Fin k → C)).map fun cs => G.replay halt ω tr (List.ofFn cs)
  | 0, tr => by
    have h0 (cs : Fin 0 → C) : List.ofFn cs = [] := List.ofFn_zero
    simp only [play, h0, replay]
    exact (PMF.map_const _ _).symm
  | k + 1, tr => by
    rw [play, uniform_fin_succ, PMF.map_bind]
    by_cases h : halt tr = true
    · simp only [h, ↓reduceIte, PMF.map_comp, Function.comp_def, List.ofFn_cons, replay,
        PMF.bind_const]
      exact (PMF.map_const _ _).symm
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      refine congrArg _ (funext fun c => ?_)
      rw [play_eq_map_replay halt ω k, PMF.map_comp]
      refine congrArg (PMF.map · _) (funext fun cs => ?_)
      simp only [Function.comp_apply, List.ofFn_cons, replay, h, Bool.false_eq_true, ↓reduceIte]

end Play

end Prover

/-! ## Cutting a complete view at a public stop -/

/-- The transcript at the first round of `tail` before which `halt` holds, after the rounds
`pre`. It is `none` if no such round exists. `halt` is not applied to the whole transcript:
after the last round the run is complete. -/
def cut (halt : List (M × C) → Bool) : List (M × C) → List (M × C) → Option (List (M × C))
  | _, [] => none
  | pre, e :: tail => if halt pre then some pre else cut halt (pre ++ [e]) tail

/-- No round is cut exactly when `halt` fails before every round. -/
theorem cut_eq_none_iff {halt : List (M × C) → Bool} {pre tail : List (M × C)} :
    cut halt pre tail = none ↔ ∀ i < tail.length, halt (pre ++ tail.take i) = false := by
  induction tail generalizing pre with
  | nil => simp [cut]
  | cons e tail ih =>
    rw [cut]
    by_cases h : halt pre = true
    · simp only [h, ↓reduceIte, reduceCtorEq, false_iff, not_forall]
      exact ⟨0, by simp, by simp [h]⟩
    · simp only [h, Bool.false_eq_true, ↓reduceIte, ih]
      constructor
      · intro H i hi
        cases i with
        | zero => simpa using h
        | succ i =>
          have := H i (by simpa using hi)
          simpa using this
      · intro H i hi
        have := H (i + 1) (by simpa using hi)
        simpa using this

/-- The outcome of a complete view under the public stop `halt`: the transcript before the first
round at which `halt` holds, or the view itself if there is none. It reads the view only. -/
def truncate (halt : List (M × C) → Bool) (v : View M C Z) : Outcome M C Z :=
  (cut halt [] v.1).elim (.done v) .abort

namespace Prover

variable (G : Prover Ω C M Z)

/-- The run on a tape, from the transcript of the challenges `pre`, is the cut of the complete
view of the whole tape. -/
theorem replay_rounds (halt : List (M × C) → Bool) (ω : Ω) (pre tail : List C) :
    G.replay halt ω (G.rounds ω [] pre) tail =
      (cut halt (G.rounds ω [] pre) (G.rounds ω pre tail)).elim
        (.done (G.view ω (pre ++ tail))) .abort := by
  induction tail generalizing pre with
  | nil => simp [replay, cut, view, rounds, map_snd_rounds]
  | cons c tail ih =>
    rw [replay, rounds, cut, map_snd_rounds, ← rounds_snoc]
    by_cases h : halt (G.rounds ω [] pre) = true
    · simp [h]
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      rw [ih (pre ++ [c]), List.append_assoc, List.singleton_append]

/-- **The run on a tape is the cut of the complete view.** Reading the tape until the first
stop gives `truncate halt` of the view computed from the whole tape. -/
theorem replay_eq_truncate (halt : List (M × C) → Bool) (ω : Ω) (cs : List C) :
    G.replay halt ω [] cs = truncate halt (G.view ω cs) :=
  G.replay_rounds halt ω [] cs

section Law

variable [Fintype C] [Nonempty C]

/-- **The interleaved view has the coins-first law, cut at the stop.** For an honest verifier,
the outcome of the round-by-round game with the public stop `halt` has the law of
`truncate halt` of the view of the game that draws all `n` challenges first. Stepped through in
`play_eq_map_replay` and `replay_eq_truncate`. -/
theorem interleaved_eq_coinsFirst (halt : List (M × C) → Bool) (n : ℕ) (μ : PMF Ω) :
    G.interleaved halt n μ = (G.coinsFirst n μ).map (truncate halt) := by
  rw [interleaved, coinsFirst, PMF.map_bind]
  refine congrArg _ (funext fun ω => ?_)
  rw [play_eq_map_replay, PMF.map_comp]
  exact congrArg (PMF.map · _) (funext fun cs => G.replay_eq_truncate halt ω _)

end Law

end Prover

/-! ## What a success-only publication keeps -/

/-- What is kept of a complete view: the view if it passes the public test `good`, and `none` if
it fails. -/
def pass (good : View M C Z → Bool) (v : View M C Z) : Option (View M C Z) :=
  if good v then some v else none

/-- What is kept of an outcome: the complete view if it passes `good`, and `none` for a failed
view and for a stopped run. -/
def passed (good : View M C Z → Bool) : Outcome M C Z → Option (View M C Z)
  | .done v => pass good v
  | .abort _ => none

/-- If a passing view has no round at which `halt` holds, cutting it changes nothing of what is
kept. A view that fails is not kept in either case. -/
theorem passed_truncate {good : View M C Z → Bool} {halt : List (M × C) → Bool} {v : View M C Z}
    (hv : good v = true → cut halt [] v.1 = none) :
    passed good (truncate halt v) = pass good v := by
  rw [truncate]
  cases h : cut halt [] v.1 with
  | none => rfl
  | some tr =>
    have hg : good v = false := by
      by_contra hg
      rw [Bool.not_eq_false] at hg
      rw [hv hg] at h
      cases h
    simp [passed, pass, hg]

/-- An attempt as an outcome of `Retry`: `done v` for a complete view that passes `good`, and
`abort (shown o)` otherwise. `shown` is what a failed attempt `o` shows. It may be anything: the
transcript of the rounds that ran, or nothing. -/
def classify (good : View M C Z → Bool) (shown : Outcome M C Z → A) (o : Outcome M C Z) :
    Result A (View M C Z) :=
  match passed good o with
  | some v => .done v
  | none => .abort (shown o)

/-- An optional view as an outcome without a payload. -/
def ofOption {V : Type*} : Option V → Result Unit V
  | some v => .done v
  | none => .abort ()

/-- Forgetting the payload of a classified outcome leaves what `passed` keeps. It does not
depend on `shown`. -/
theorem forget_classify (good : View M C Z → Bool) (shown : Outcome M C Z → A)
    (o : Outcome M C Z) : Retry.forget (classify good shown o) = ofOption (passed good o) := by
  rw [classify]
  cases passed good o <;> rfl

/-- Forgetting the payload of a view split by `good` leaves what `pass` keeps. -/
theorem forget_splitBy (good : View M C Z → Bool) (v : View M C Z) :
    Retry.forget (Retry.splitBy (fun v => !good v) v) = ofOption (pass good v) := by
  rw [Retry.splitBy, pass]
  cases good v <;> rfl

namespace Prover

variable (G : Prover Ω C M Z) [Fintype C] [Nonempty C]

/-- **Success only, in both orders.** Let every view that passes `good` belong to a run that did
not stop (`hgood`). Then what is kept of an interleaved attempt has the law of what is kept of a
coins-first attempt. A failed attempt enters both sides only through its probability, whether
it stopped at a round or failed `good` at the end. -/
theorem interleaved_passed (good : View M C Z → Bool) (halt : List (M × C) → Bool)
    (hgood : ∀ ω cs, good (G.view ω cs) = true →
      ∀ i < cs.length, halt (G.rounds ω [] (cs.take i)) = false)
    (n : ℕ) (μ : PMF Ω) :
    (G.interleaved halt n μ).map (passed good) = (G.coinsFirst n μ).map (pass good) := by
  rw [interleaved_eq_coinsFirst, coinsFirst, PMF.map_bind, PMF.map_bind, PMF.map_bind]
  refine congrArg _ (funext fun ω => ?_)
  simp only [PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun cs => passed_truncate fun hg => ?_)
  refine cut_eq_none_iff.mpr fun i hi => ?_
  change i < (G.rounds ω [] (List.ofFn cs)).length at hi
  rw [length_rounds] at hi
  change halt ([] ++ (G.rounds ω [] (List.ofFn cs)).take i) = false
  rw [List.nil_append, take_rounds]
  exact hgood ω _ hg i hi

/-- **The forget form, in both orders.** Under `hgood`, the interleaved attempt classified with any
payload `shown` for a failure, and the coins-first attempt split by `good`, have the same law after
`Retry.forget`. -/
theorem interleaved_forget_eq (good : View M C Z → Bool) (halt : List (M × C) → Bool)
    (hgood : ∀ ω cs, good (G.view ω cs) = true →
      ∀ i < cs.length, halt (G.rounds ω [] (cs.take i)) = false)
    (shown : Outcome M C Z → A) (n : ℕ) (μ : PMF Ω) :
    ((G.interleaved halt n μ).map (classify good shown)).map Retry.forget =
      ((G.coinsFirst n μ).map (Retry.splitBy fun v => !good v)).map Retry.forget := by
  have h := congrArg (PMF.map ofOption) (G.interleaved_passed good halt hgood n μ)
  simp only [PMF.map_comp] at h ⊢
  have e₁ : Retry.forget ∘ classify good shown = ofOption ∘ passed good :=
    funext (forget_classify good shown)
  have e₂ : (Retry.forget ∘ Retry.splitBy fun v => !good v) = ofOption ∘ pass good :=
    funext (forget_splitBy good)
  rw [e₁, e₂]
  exact h

end Prover

/-! ## A coins-first attempt that is laid out in rounds -/

/-- What a success-only publication keeps of one outcome of `Retry`: the completed view. -/
def kept {V : Type*} : Result A V → Option V
  | .done v => some v
  | .abort _ => none

/-- With one attempt, the success-only publication of a run is what is kept of the attempt. -/
theorem law_one_successOnly {V : Type*} (μ : PMF (Result A V)) :
    (Retry.law 1 μ).map Retry.successOnly = μ.map kept := by
  rw [Retry.law_succ, Retry.law_zero, PMF.map_bind]
  simp only [PMF.pure_map]
  rw [← PMF.bind_pure_comp]
  refine congrArg _ (funext fun r => ?_)
  cases r <;> rfl

/-- **Success-only HVZK passes from the coins-first game to the interleaved game.** Let a
simulator agree with the coins-first attempt of a prover in rounds after `Retry.forget`: on the
views that pass `good` and on the probability of failure (`h`). Let a passing view belong to a
run that did not stop (`hgood`). Then the interleaved prover that retries up to `c` times and
publishes the first passing attempt is perfect HVZK, with the retrying simulator. `shown` is
arbitrary: nothing is assumed about what a failed attempt has sent. -/
theorem interleaved_successOnly_hvzk_capstone {X Wt Cn W A' : Type*} [Fintype C] [Nonempty C]
    {Satisfies : X → Wt → Prop} (G : X → Wt → Prover Ω C M Z) (μ : X → Wt → PMF Ω) (n : ℕ)
    (good : X → View M C Z → Bool) (halt : X → List (M × C) → Bool)
    (hgood : ∀ x w ω cs, good x ((G x w).view ω cs) = true →
      ∀ i < cs.length, halt x ((G x w).rounds ω [] (cs.take i)) = false)
    (shown : Outcome M C Z → A) {S : Simulator X Cn W} (split : W → Result A' (View M C Z))
    (h : ∀ x w, Satisfies x w →
      (((G x w).coinsFirst n (μ x w)).map (Retry.splitBy fun v => !good x v)).map Retry.forget =
        ((S.law x).map split).map Retry.forget) (c : ℕ) :
    PerfectHVZK Satisfies
      (fun x w => (Retry.law c (((G x w).interleaved (halt x) n (μ x w)).map
        (classify (good x) shown))).map Retry.successOnly)
      (Retry.simulator S split c Retry.successOnly) := by
  intro x w hw
  change (Retry.law c _).map Retry.successOnly = _
  rw [Retry.simulator_law, Retry.law_successOnly, Retry.law_withCount_forget,
    (G x w).interleaved_forget_eq (good x) (halt x) (hgood x w) shown, h x w hw,
    ← Retry.law_withCount_forget, ← Retry.law_successOnly]

end PQZcash.Hinoki.ZK.Rounds
