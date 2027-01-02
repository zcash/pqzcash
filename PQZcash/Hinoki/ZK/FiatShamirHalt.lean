module

public import PQZcash.Hinoki.ZK.FiatShamirForget

@[expose] public section

/-!
# Fiat–Shamir with retries for a prover that stops in the middle of an attempt

`fiatShamir_halt_forget_error_bound` is zero knowledge of the retry loop when a failed attempt may
stop after any round. Its input is a simulator of the views that pass, and of the probability of
failure. The comparison of the loops is in `FiatShamirForget.lean`. The scope is one statement, one
commitment tree, a classical oracle, no proof of work.

## The model

* `halt ω bs` says that the prover with the state `ω` stops before the round that follows the
  blocks `bs`. `fsRoundsHalt` checks it before every round. A prover that stops returns `none`:
  it opens nothing and publishes nothing. Its leaves, its tree and the transcript inputs of the
  rounds that it ran stay in the cache.
* A prover that ran all `n` rounds applies the public test `good` to its view, as before.
* `hgood` ties the two: a run whose view passes `good` did not stop. So `good` is the test of the
  whole attempt, and `halt` only says how early a failure is found. This is the case of a check
  that is a conjunction of conditions, each known after some round.
* `fsHaltRealGame` is the retry loop of this prover. The simulated game is `fsForgetSimGame`: the
  forgetting simulator leaves nothing for a failed attempt, so it does not need to know where the
  attempt stopped.

## Why the same bound holds

The comparison of `FiatShamirForget.lean` is stated for a failed attempt that programs the first
`s` entries of its tape, for any `s` (`fsStopSim`). A prover that stops is such an attempt, with
`s` a function of the state and of the blocks (`haltLen`, `run_fsHaltHybrid`). Blocks after the
stop are drawn and not used. A stopped attempt leaves fewer entries than a complete one, and
every count of the bound is that of a complete attempt, so no term grows. The hypothesis
`DiscardGuess` is needed for every number of rounds `s`, which `discardGuess_of_root` gives.

The bound does not improve for a prover that stops early. Each term is stated for `n` rounds.

## The proof

`run_programQueries_fsRoundsHalt`: the programmed rounds are a uniform tape of which a prefix is
installed. `run_fsHaltHybrid` shows that a programmed attempt is `fsStopSim` on the view of the
whole tape with the number of rounds that ran. `fsStopSim_fail_le` shows that installing a prefix of
the tape fails no more often than installing all of it, so `fsSim_fail_prob_le` still bounds the
failure (`fsHaltHybrid_retry_fail_prob_le`). `fsHaltRealGame_views_error_bound` gives the loop on
real views, and `fiatShamir_halt_forget_error_bound` replaces what is simulated of them by `sim`.

## What is not covered

* A test `good` that passes a view of a run that stopped. `hgood` excludes it.
* A prover whose decision to stop reads the cache, the root or the salts. `halt` reads the
  state of the prover and the blocks.
* Two commitments in one attempt, proofs of work, and a quantum oracle, as in
  `FiatShamirForget.lean`.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open MeasureTheory
open scoped ENNReal

universe uι ud

/-! ## Rounds with a stop -/

section Rounds

variable {ι : Type uι} {spec : OracleSpec.{uι, ud, 0} ι} {τ : ι}

/-- The number of rounds that run on the tape `tail` after the blocks `bs`, for a prover that
stops before a round when `halt` holds of the blocks so far. -/
def haltLen {B : Type*} (halt : List B → Bool) : List B → List B → ℕ
  | _, [] => 0
  | bs, b :: tail => if halt bs then 0 else haltLen halt (bs ++ [b]) tail + 1

/-- At most all rounds run. -/
theorem haltLen_le {B : Type*} (halt : List B → Bool) (bs tail : List B) :
    haltLen halt bs tail ≤ tail.length := by
  induction tail generalizing bs with
  | nil => exact le_rfl
  | cons b tail ih =>
    rw [haltLen]
    split_ifs
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (ih _)

/-- All rounds run if `halt` holds of no proper prefix of the tape. -/
theorem haltLen_eq_length {B : Type*} (halt : List B → Bool) (bs tail : List B)
    (h : ∀ i < tail.length, halt (bs ++ tail.take i) = false) :
    haltLen halt bs tail = tail.length := by
  induction tail generalizing bs with
  | nil => rfl
  | cons b tail ih =>
    have h0 : halt bs = false := by simpa using h 0 (by simp)
    rw [haltLen, h0]
    simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, Nat.add_right_cancel_iff]
    refine ih _ fun i hi => ?_
    have := h (i + 1) (by simpa using hi)
    simpa using this

/-- The honest challenge derivation with a stop. Before each round the prover checks `halt` on the
blocks so far, and stops if it holds. Returns the blocks of the rounds that ran. -/
def fsRoundsHalt (τ : ι) (next : List (spec.range τ) → spec.domain τ)
    (halt : List (spec.range τ) → Bool) :
    ℕ → List (spec.range τ) → MultiOracleComp spec (List (spec.range τ))
  | 0, bs => .pure bs
  | k + 1, bs =>
    if halt bs then .pure bs
    else .query τ (next bs) fun b => fsRoundsHalt τ next halt k (bs ++ [b])

/-- `k` rounds with a stop ask the transcript oracle at most `k` times and no other oracle. -/
theorem fsRoundsHalt_queryBound [DecidableEq ι] (next : List (spec.range τ) → spec.domain τ)
    (halt : List (spec.range τ) → Bool) (k : ℕ) (bs : List (spec.range τ)) :
    (fsRoundsHalt τ next halt k bs).QueryBound (Function.update (fun _ => 0) τ k) := by
  induction k generalizing bs with
  | zero => exact .pure _ _
  | succ k ih =>
    rw [fsRoundsHalt]
    split_ifs
    · exact .pure _ _
    · have h := QueryBound.query (t := next bs) fun b => ih (bs ++ [b])
      rwa [Function.update_self, Function.update_idem] at h

variable [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)] {α : Type}

/-- Programmed challenges with a stop are a prefix of a tape. Let the rounds draw each block
and program it at its input, in place of asking, and stop when `halt` holds. The run is that of a
challenger who gets `k` blocks as a uniform tape and programs the first `haltLen` of them at the
inputs of the chain. The blocks after the stop are drawn and not used. -/
theorem run_programQueries_fsRoundsHalt (next : List (spec.range τ) → spec.domain τ)
    (halt : List (spec.range τ) → Bool) (k : ℕ) (bs : List (spec.range τ))
    (K : List (spec.range τ) → ProgComp spec α) (L : spec.Log) :
    ((ProgComp.lift (fsRoundsHalt τ next halt k bs)).programQueries (fun j => j = τ) >>= K).run
        L =
      (uniform (Fin k → spec.range τ)).bind fun tail =>
        (ProgComp.programAll
          (tapeEntries τ
            ((chainInputs next bs (List.ofFn tail)).take (haltLen halt bs (List.ofFn tail)))
            ((List.ofFn tail).take (haltLen halt bs (List.ofFn tail))))
          (K (bs ++ (List.ofFn tail).take (haltLen halt bs (List.ofFn tail))))).run L := by
  induction k generalizing bs L with
  | zero =>
    have h0 (tail : Fin 0 → spec.range τ) : List.ofFn tail = [] := List.ofFn_zero
    simp only [h0, haltLen, List.take_nil, chainInputs, tapeEntries, List.zip_nil_left,
      List.map_nil, ProgComp.programAll, List.append_nil, PMF.bind_const]
    rfl
  | succ k ih =>
    by_cases hh : halt bs = true
    · -- The prover stops at once: nothing is programmed.
      have hstep : (ProgComp.lift (fsRoundsHalt τ next halt (k + 1) bs)).programQueries
          (fun j => j = τ) >>= K = K bs := by
        rw [fsRoundsHalt]
        simp only [hh, ↓reduceIte]
        rfl
      have hlen (tail : Fin (k + 1) → spec.range τ) :
          haltLen halt bs (List.ofFn tail) = 0 := by
        rw [List.ofFn_succ, haltLen]
        simp only [hh, ↓reduceIte]
      simp only [hlen, List.take_zero, tapeEntries, List.zip_nil_left, List.map_nil,
        ProgComp.programAll, List.append_nil, PMF.bind_const, hstep]
    · -- The prover runs one round and goes on.
      have hstep : (ProgComp.lift (fsRoundsHalt τ next halt (k + 1) bs)).programQueries
          (fun j => j = τ) >>= K = ProgComp.draw (spec.range τ) fun b =>
            ProgComp.program τ (next bs) b
              ((ProgComp.lift (fsRoundsHalt τ next halt k (bs ++ [b]))).programQueries
                (fun j => j = τ) >>= K) := by
        rw [fsRoundsHalt]
        simp only [hh, Bool.false_eq_true, ↓reduceIte, ProgComp.lift, ProgComp.programQueries]
        rfl
      have hcons (b : spec.range τ) (tail : Fin k → spec.range τ) :
          (ProgComp.programAll
            (tapeEntries τ
              ((chainInputs next bs (List.ofFn (Fin.cons b tail : Fin (k + 1) → _))).take
                (haltLen halt bs (List.ofFn (Fin.cons b tail : Fin (k + 1) → _))))
              ((List.ofFn (Fin.cons b tail : Fin (k + 1) → _)).take
                (haltLen halt bs (List.ofFn (Fin.cons b tail : Fin (k + 1) → _)))))
            (K (bs ++ (List.ofFn (Fin.cons b tail : Fin (k + 1) → _)).take
              (haltLen halt bs (List.ofFn (Fin.cons b tail : Fin (k + 1) → _)))))).run L =
          (ProgComp.program τ (next bs) b (ProgComp.programAll
            (tapeEntries τ
              ((chainInputs next (bs ++ [b]) (List.ofFn tail)).take
                (haltLen halt (bs ++ [b]) (List.ofFn tail)))
              ((List.ofFn tail).take (haltLen halt (bs ++ [b]) (List.ofFn tail))))
            (K (bs ++ [b] ++ (List.ofFn tail).take
              (haltLen halt (bs ++ [b]) (List.ofFn tail)))))).run L := by
        rw [List.ofFn_cons]
        simp only [haltLen, hh, Bool.false_eq_true, ↓reduceIte, chainInputs, List.take_succ_cons,
          List.append_assoc, List.singleton_append]
        rfl
      rw [hstep, ProgComp.run, uniform_fin_succ, PMF.bind_bind]
      refine congrArg _ (funext fun b => ?_)
      rw [PMF.bind_map]
      simp only [Function.comp_def, hcons, ProgComp.run]
      cases List.dlookup (⟨τ, next bs⟩ : spec.Query) L with
      | some r => simp
      | none => exact ih _ _

omit [∀ i, Fintype (spec.range i)] [∀ i, Nonempty (spec.range i)] in
/-- If a prefix of a list of entries cannot be installed, the list cannot. -/
theorem installAll_take_eq_none {entries L : spec.Log} {s : ℕ}
    (h : ProgComp.installAll (entries.take s) L = none) :
    ProgComp.installAll entries L = none := by
  have happ : ∀ (e₁ e₂ L : spec.Log), ProgComp.installAll e₁ L = none →
      ProgComp.installAll (e₁ ++ e₂) L = none := by
    intro e₁ e₂
    induction e₁ with
    | nil => intro L hL; simp [ProgComp.installAll] at hL
    | cons e es ih =>
      intro L hL
      rw [List.cons_append, ProgComp.installAll]
      rw [ProgComp.installAll] at hL
      cases hd : L.dlookup e.1 with
      | some _ => rfl
      | none =>
        rw [hd] at hL
        exact ih _ hL
  rw [← List.take_append_drop s entries]
  exact happ _ _ _ h

omit [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)] in
/-- The entries of a prefix of the tape are a prefix of the entries of the tape. -/
theorem tapeEntries_take (ts : List (spec.domain τ)) (bs : List (spec.range τ)) (s : ℕ) :
    tapeEntries τ (ts.take s) (bs.take s) = (tapeEntries τ ts bs).take s := by
  induction ts generalizing bs s with
  | nil => simp [tapeEntries]
  | cons t ts ih =>
    cases bs with
    | nil => simp [tapeEntries]
    | cons b bs =>
      cases s with
      | zero => simp [tapeEntries]
      | succ s => simpa [tapeEntries] using ih bs s

end Rounds

section Halt

variable {ι : Type uι} {spec : OracleSpec.{uι, ud, 0} ι} {τ ℓ : ι}
  {Salt Row V Tr R Out : Type} {m : ℕ} {F : FSFormat spec τ ℓ Salt Row V Tr R Out m} {Ω : Type}

/-- The honest prover after the leaves are hashed, with a stop. It hashes the tree and derives
challenge blocks until `halt` holds or `n` rounds ran. If it stopped, or if its view fails the
public test `good`, it returns `none`: nothing is opened and nothing is published. -/
def fsChooseHalt (P : FSProver F Ω) (n : ℕ) (good : V → Bool)
    (halt : Ω → List (spec.range τ) → Bool) (ω : Ω) : Choose spec ℓ (Tr × V) m :=
  fun d => F.tree d >>= fun tr =>
    fsRoundsHalt τ (P.next ω (F.root tr)) (halt ω) n [] >>= fun bs =>
      .pure (if bs.length = n then
        (if good (P.view ω bs) then some (F.opened (P.view ω bs), (tr, P.view ω bs)) else none)
        else none)

/-- The prover with a stop asks at most what the prover without one asks. -/
theorem fsChooseHalt_queryBound [DecidableEq ι] (P : FSProver F Ω) (n : ℕ) (good : V → Bool)
    (halt : Ω → List (spec.range τ) → Bool) (ω : Ω) {qT : ι → ℕ}
    (hT : ∀ d, (F.tree d).QueryBound qT) (d : Fin m → spec.range ℓ) :
    (fsChooseHalt P n good halt ω d).QueryBound
      fun j => qT j + (Function.update (fun _ => 0) τ n j + 0) :=
  (hT d).bind fun _ => (fsRoundsHalt_queryBound _ _ n []).bind fun _ => .pure _ fun _ => 0

variable [Fintype Salt] [Nonempty Salt] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)]

/-- One attempt of the prover with a stop, with delayed leaves and programmed challenges. It still
reads the prover's state. -/
def fsHaltHybrid [DecidableEq ι] (P : FSProver F Ω) (n : ℕ) (good : V → Bool)
    (halt : Ω → List (spec.range τ) → Bool) (ω : Ω) :
    ProgComp spec (Option (LeafOut spec ℓ Salt (Tr × V) m)) :=
  (delayedTry F.enc (P.rows ω) (fsChooseHalt P n good halt ω)).programQueries fun j => j = τ

/-- The end of a programmed attempt with a stop, after the rounds gave the blocks `bs`: the end
of an attempt of the simulator if all `n` rounds ran, and `none` if not. -/
def haltTail (P : FSProver F Ω) (n : ℕ) (good : V → Bool) (ω : Ω) (d : Fin m → spec.range ℓ)
    (tr : Tr) (bs : List (spec.range τ)) :
    ProgComp spec (Option (LeafOut spec ℓ Salt (Tr × V) m)) :=
  if bs.length = n then tryTail F good d tr (P.view ω bs) else .pure none

variable [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] {Aux β : Type}

variable (F) in
/-- One attempt of `fsStopSim` on a cache, after its digests `d` and its tree `z`: the attempt of
`fsTrySim` on a view that passes, and the first `s` entries of the tape on a view that fails. -/
noncomputable def stopLaw (good : V → Bool) (s : ℕ) (v : V) (d : Fin m → spec.range ℓ)
    (z : Tr × spec.Log) : PMF (Option (Option (LeafOut spec ℓ Salt (Tr × V) m) × spec.Log)) :=
  if good v then
    (ProgComp.installAll (tapeEntries τ (F.inputs (F.root z.1) v) (F.coins v)) z.2).elim
      (PMF.pure none) fun L₂ => tryOpenLaw F good v d z.1 L₂
  else
    (ProgComp.installAll
      (tapeEntries τ ((F.inputs (F.root z.1) v).take s) ((F.coins v).take s)) z.2).elim
      (PMF.pure none) fun L₂ => PMF.pure (some (none, L₂))

/-- `fsStopSim` on a cache, step by step. -/
theorem run_fsStopSim (good : V → Bool) (s : ℕ) (v : V) (L : spec.Log) :
    (fsStopSim F good s v).run L = (uniform (Fin m → spec.range ℓ)).bind fun d =>
      ((F.tree d).runRandom L).bind fun z => stopLaw F good s v d z := by
  rw [fsStopSim]
  cases hg : good v with
  | true =>
    simp only [↓reduceIte, stopLaw, hg]
    rw [run_fsTrySim]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, stopLaw, hg]
    rw [run_fsJunk_bind, PMF.bind_bind]
    rfl

/-- **A programmed attempt with a stop is `fsStopSim` on an interactive view.** On every cache,
the attempt runs as `fsStopSim` does on the view of an interactive run with uniform coins `bs`,
with the number of rounds that ran before the stop. A view that passes the test belongs to a run
that did not stop (`hgood`), and `fsStopSim` then programs the whole tape and opens. The tree
must not ask the transcript oracle (`hTτ`). -/
theorem run_fsHaltHybrid (P : FSProver F Ω) (n : ℕ) (good : V → Bool)
    (halt : Ω → List (spec.range τ) → Bool)
    (hgood : ∀ ω bs, good (P.view ω bs) = true → ∀ i < bs.length, halt ω (bs.take i) = false)
    {qT : ι → ℕ} (hT : ∀ d, (F.tree d).QueryBound qT) (hTτ : qT τ = 0) (ω : Ω) (L : spec.Log) :
    (fsHaltHybrid P n good halt ω).run L = (uniform (Fin n → spec.range τ)).bind fun bs =>
      (fsStopSim F good (haltLen (halt ω) [] (List.ofFn bs)) (P.view ω (List.ofFn bs))).run L := by
  have htree (d : Fin m → spec.range ℓ) :
      (ProgComp.lift (F.tree d)).programQueries (fun j => j = τ) = ProgComp.lift (F.tree d) :=
    ProgComp.programQueries_lift _ (hT d) fun j hj => hj ▸ hTτ
  have hopen (d : Fin m → spec.range ℓ) (I : Finset (Fin m)) (o : (j : Fin m) → j ∈ I → Row) :
      (delayedOpen F.enc d I o).programQueries (fun j => j = τ) = delayedOpen F.enc d I o := by
    simp only [delayedOpen, ProgComp.programQueries, ProgComp.programQueries_programAll]
  have hpure {α β : Type} (a : α) (f : α → ProgComp spec β) : ProgComp.pure a >>= f = f a := rfl
  have hform : fsHaltHybrid P n good halt ω = ProgComp.draw (Fin m → spec.range ℓ) fun d =>
      ProgComp.lift (F.tree d) >>= fun tr =>
        (ProgComp.lift (fsRoundsHalt τ (P.next ω (F.root tr)) (halt ω) n [])).programQueries
          (fun j => j = τ) >>= fun bs => haltTail P n good ω d tr bs := by
    simp only [fsHaltHybrid, delayedTry, fsChooseHalt, ProgComp.programQueries,
      ProgComp.lift_bind, ProgComp.programQueries_bind, ProgComp.bind_assoc, htree,
      ProgComp.lift, hpure]
    refine congrArg _ (funext fun d => congrArg _ (funext fun tr => congrArg _
      (funext fun bs => ?_)))
    have hrows : F.openedRow (P.view ω bs) = fun j _ => P.rows ω j :=
      funext₂ (P.openedRow_view ω _)
    rw [haltTail, tryTail, hrows]
    by_cases hlen : bs.length = n
    · cases hg : good (P.view ω bs) with
      | false =>
        simp only [hlen, Bool.false_eq_true, ↓reduceIte]
        rfl
      | true =>
        simp only [hlen, ↓reduceIte]
        rw [ProgComp.programQueries_bind, hopen]
        rfl
    · simp only [hlen, ↓reduceIte]
      rfl
  rw [hform, ProgComp.run]
  simp only [run_fsStopSim]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun d => ?_)
  rw [ProgComp.run_lift_bind, PMF.bind_comm]
  refine congrArg _ (funext fun z => ?_)
  rw [run_programQueries_fsRoundsHalt]
  refine congrArg _ (funext fun bs => ?_)
  rw [ProgComp.run_programAll, stopLaw, P.inputs_view, P.coins_view, List.nil_append]
  have hlen : (List.ofFn bs).length = n := List.length_ofFn
  cases hg : good (P.view ω (List.ofFn bs)) with
  | true =>
    -- The view passes, so no round stopped: the whole tape is programmed.
    have hs : haltLen (halt ω) [] (List.ofFn bs) = n := by
      rw [haltLen_eq_length _ _ _ fun i hi => by simpa using hgood ω _ hg i hi, hlen]
    simp only [hs, ↓reduceIte]
    rw [List.take_of_length_le (by rw [length_chainInputs, hlen]),
      List.take_of_length_le hlen.le]
    cases ProgComp.installAll (tapeEntries τ (chainInputs (P.next ω (F.root z.1)) []
        (List.ofFn bs)) (List.ofFn bs)) z.2 with
    | none => rfl
    | some L₂ =>
      change (haltTail P n good ω d z.1 (List.ofFn bs)).run L₂ = tryOpenLaw F good _ d z.1 L₂
      rw [haltTail]
      simp only [hlen, ↓reduceIte]
      exact run_tryTail good _ d z.1 L₂
  | false =>
    -- The view fails: a prefix of the tape is programmed and nothing is returned.
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases ProgComp.installAll (tapeEntries τ
        ((chainInputs (P.next ω (F.root z.1)) [] (List.ofFn bs)).take
          (haltLen (halt ω) [] (List.ofFn bs)))
        ((List.ofFn bs).take (haltLen (halt ω) [] (List.ofFn bs)))) z.2 with
    | none => rfl
    | some L₂ =>
      have hnone : haltTail P n good ω d z.1
          ((List.ofFn bs).take (haltLen (halt ω) [] (List.ofFn bs))) = ProgComp.pure none := by
        rw [haltTail]
        split_ifs with hl
        · have hfull : (List.ofFn bs).take (haltLen (halt ω) [] (List.ofFn bs)) =
              List.ofFn bs := by
            refine List.take_of_length_le ?_
            rw [List.length_take, hlen] at hl
            rw [hlen]
            omega
          rw [hfull, tryTail]
          simp only [hg, Bool.false_eq_true, ↓reduceIte]
        · rfl
      change (haltTail P n good ω d z.1 _).run L₂ = _
      rw [hnone]
      rfl

/-- Stopping early does not make an attempt fail more often. `fsStopSim` fails no more often
than `fsSim` on the same view and cache: on a view that fails the test it programs a prefix of
the tape, and a prefix that cannot be installed is part of a tape that cannot. -/
theorem fsStopSim_fail_le (good : V → Bool) (s : ℕ) (v : V) (L : spec.Log) :
    ((fsStopSim F good s v).run L).toOuterMeasure {none} ≤
      ((fsSim F v).run L).toOuterMeasure {none} := by
  refine le_trans ?_ (fsTrySim_fail_le good v L)
  rw [run_fsStopSim, run_fsTrySim, ← expect_indicator, ← expect_indicator, expect_bind,
    expect_bind]
  refine expect_mono fun d _ => ?_
  rw [expect_bind, expect_bind]
  refine expect_mono fun z _ => ?_
  rw [stopLaw]
  cases hg : good v with
  | true => simp only [↓reduceIte, le_refl]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases h₁ : ProgComp.installAll
        (tapeEntries τ ((F.inputs (F.root z.1) v).take s) ((F.coins v).take s)) z.2 with
    | some L₂ => simp [expect_pure]
    | none =>
      rw [tapeEntries_take] at h₁
      rw [installAll_take_eq_none h₁]
      exact le_rfl

/-- One attempt of `fsStopSim` adds at most the entries that `fsSim` adds. -/
theorem fsStopSim_count_le {qT : ι → ℕ} (hT : ∀ d, (F.tree d).QueryBound qT) (good : V → Bool)
    (s : ℕ) (v : V) {L L' : spec.Log} {out : Option (LeafOut spec ℓ Salt (Tr × V) m)}
    (h : some (out, L') ∈ ((fsStopSim F good s v).run L).support) (i : ι) :
    L'.count i ≤ L.count i +
      (qT i + (if i = τ then (F.coins v).length else 0) + (if i = ℓ then m else 0)) := by
  cases hg : good v with
  | true =>
    have he : fsStopSim F good s v = fsTrySim F good v := by
      rw [fsStopSim]
      simp only [hg, ↓reduceIte]
    rw [he] at h
    exact fsTrySim_count_le hT good v h i
  | false =>
    rw [run_fsStopSim] at h
    obtain ⟨d, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
    obtain ⟨z, hz, h⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
    rw [stopLaw] at h
    simp only [hg, Bool.false_eq_true, ↓reduceIte] at h
    cases h₂ : ProgComp.installAll
        (tapeEntries τ ((F.inputs (F.root z.1) v).take s) ((F.coins v).take s)) z.2 with
    | none =>
      rw [h₂] at h
      exact absurd ((PMF.mem_support_pure_iff _ _).mp h) (by simp)
    | some L₂ =>
      rw [h₂] at h
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj ((PMF.mem_support_pure_iff _ _).mp h))
      obtain ⟨-, -, -, -, hcount⟩ := discard_entries hT (n := (F.coins v).length) le_rfl hz h₂
      exact hcount i

/-- The programmed loop of a prover with a stop rarely fails. The bound is that of `n` complete
rounds. -/
theorem fsHaltHybrid_retry_fail_prob_le (P : FSProver F Ω) (n c : ℕ)
    (henc : ∀ row, Function.Injective fun a => F.enc a row) (hτℓ : τ ≠ ℓ) {qT : ι → ℕ}
    (hT : ∀ d, (F.tree d).QueryBound qT) (hTτ : qT τ = 0) (hTℓ : qT ℓ = 0)
    (hnodup : ∀ ω r bs, (F.inputs r (P.view ω bs)).Nodup) {q₁ : ι → ℕ} {δ : Fin n → ℝ≥0∞}
    (hguess : ∀ i : Fin n, InputGuess P n (retryBudget qT τ ℓ m n c q₁) i (δ i))
    (good : V → Bool) (halt : Ω → List (spec.range τ) → Bool)
    (hgood : ∀ ω bs, good (P.view ω bs) = true → ∀ i < bs.length, halt ω (bs.take i) = false)
    (ωs : Fin c → Ω) {L : spec.Log} (hL : ∀ j, L.count j ≤ q₁ j) :
    ((retryLoop Option.isSome c fun k => fsHaltHybrid P n good halt (ωs k)).run L).toOuterMeasure
        {none} ≤
      c * (retryBudget qT τ ℓ m n c q₁ τ * ∑ i, δ i +
        ((m * retryBudget qT τ ℓ m n c q₁ ℓ + m.choose 2 : ℕ) : ℝ≥0∞) / Fintype.card Salt) := by
  refine retryLoop_fail_prob_le _ _ c _
    (fun j L => ∀ i, L.count i ≤ q₁ i + j * fsFootprint qT τ ℓ m n i)
    (fun k L hI => ⟨?_, fun o L' ho i => ?_⟩) L (by simpa using hL)
  · rw [run_fsHaltHybrid P n good halt hgood hT hTτ, ← expect_indicator, expect_bind]
    simp only [expect_indicator]
    refine (expect_mono fun bs _ => fsStopSim_fail_le good _ _ L).trans ?_
    refine fsSim_fail_prob_le P n henc hτℓ hT hTτ hTℓ hnodup hguess (ωs k) fun j =>
      (hI j).trans ?_
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  · rw [run_fsHaltHybrid P n good halt hgood hT hTτ] at ho
    obtain ⟨bs, -, ho⟩ := (PMF.mem_support_bind_iff _ _ _).mp ho
    have h := fsStopSim_count_le hT good _ _ ho i
    rw [P.coins_view, List.length_ofFn] at h
    have h' := hI i
    rw [Nat.add_mul, one_mul, fsFootprint]
    rw [fsFootprint] at h'
    omega

/-! ## The games -/

/-- The real game with retries, for a prover that may stop. Up to `c` attempts of `fsChooseHalt` run
on one cache: an attempt stops before a round when `halt` holds, and an attempt that stopped or
whose view fails `good` publishes nothing. -/
noncomputable def fsHaltRealGame (P : FSProver F Ω) (n c : ℕ) (μ : PMF Ω) (good : V → Bool)
    (halt : Ω → List (spec.range τ) → Bool) (pre : MultiOracleComp spec Aux)
    (post : Option Out → Aux → MultiOracleComp spec β) : PMF (Option β) :=
  (piLaw c fun _ => μ).bind fun ωs => (uniform (Fin c → Fin m → Salt)).bind fun S =>
    twoPhase pre
      (ProgComp.lift (honestLoop F.enc c (fun k => P.rows (ωs k))
        (fun k => fsChooseHalt P n good halt (ωs k)) S))
      fun o aux => post (o.map F.output) aux

/-- The view of an interactive run with uniform coins, and the number of rounds after which the
prover of that run stops. -/
noncomputable def haltView (P : FSProver F Ω) (n : ℕ) (μ : PMF Ω)
    (halt : Ω → List (spec.range τ) → Bool) : PMF (V × ℕ) :=
  μ.bind fun ω => (uniform (Fin n → spec.range τ)).map fun bs =>
    (P.view ω (List.ofFn bs), haltLen (halt ω) [] (List.ofFn bs))

omit [Fintype Salt] [Nonempty Salt] [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] in
/-- The view of `haltView` is the interactive view. -/
theorem haltView_map_fst (P : FSProver F Ω) (n : ℕ) (μ : PMF Ω)
    (halt : Ω → List (spec.range τ) → Bool) :
    (haltView P n μ halt).map Prod.fst = interactiveView P n μ := by
  rw [haltView, PMF.map_bind]
  simp only [PMF.map_comp]
  rfl

/-- The loop of `fsStopSim` on independent draws of `haltView` is the loop of the programmed
attempts of the prover with a stop, for independent states. -/
theorem haltGame_views_eq (P : FSProver F Ω) (n c : ℕ) (μ : PMF Ω) (good : V → Bool)
    (halt : Ω → List (spec.range τ) → Bool)
    (hgood : ∀ ω bs, good (P.view ω bs) = true → ∀ i < bs.length, halt ω (bs.take i) = false)
    {qT : ι → ℕ} (hT : ∀ d, (F.tree d).QueryBound qT) (hTτ : qT τ = 0)
    (pre : MultiOracleComp spec Aux)
    (post : Option (Option (LeafOut spec ℓ Salt (Tr × V) m)) → Aux → MultiOracleComp spec β) :
    ((piLaw c fun _ => haltView P n μ halt).bind fun xs =>
        twoPhase pre (retryLoop Option.isSome c fun k => fsStopSim F good (xs k).2 (xs k).1)
          post) =
      (piLaw c fun _ => μ).bind fun ωs =>
        twoPhase pre (retryLoop Option.isSome c fun k => fsHaltHybrid P n good halt (ωs k))
          post := by
  rw [haltView, piLaw_bind_const, PMF.bind_bind]
  refine congrArg _ (funext fun ωs => ?_)
  exact (twoPhase_eq_bind_of_run _ _ _ _ _
    (run_retryLoop_of_mixture Option.isSome (fun x : V × ℕ => fsStopSim F good x.2 x.1) c _ _
      fun k L => by
        rw [run_fsHaltHybrid P n good halt hgood hT hTτ, PMF.bind_map]
        rfl)).symm

/-- The loop of `fsStopSim` on views of a prover with a stop rarely fails. The bound is that of `n`
complete rounds. -/
theorem haltGame_views_fail_prob_le (P : FSProver F Ω) (n c : ℕ) (μ : PMF Ω) (good : V → Bool)
    (halt : Ω → List (spec.range τ) → Bool)
    (hgood : ∀ ω bs, good (P.view ω bs) = true → ∀ i < bs.length, halt ω (bs.take i) = false)
    (henc : ∀ row, Function.Injective fun a => F.enc a row) (hτℓ : τ ≠ ℓ)
    {qT : ι → ℕ} (hT : ∀ d, (F.tree d).QueryBound qT) (hTτ : qT τ = 0) (hTℓ : qT ℓ = 0)
    (hnodup : ∀ ω r bs, (F.inputs r (P.view ω bs)).Nodup) {q₁ : ι → ℕ} {δ : Fin n → ℝ≥0∞}
    (hguess : ∀ i : Fin n, InputGuess P n (retryBudget qT τ ℓ m n c q₁) i (δ i))
    {pre : MultiOracleComp spec Aux} (hpre : pre.QueryBound q₁)
    (post : Option (Option (LeafOut spec ℓ Salt (Tr × V) m)) → Aux → MultiOracleComp spec β) :
    ((piLaw c fun _ => haltView P n μ halt).bind fun xs =>
        twoPhase pre (retryLoop Option.isSome c fun k => fsStopSim F good (xs k).2 (xs k).1)
          post).toOuterMeasure {none} ≤
      c * ((q₁ τ + (c - 1) * n : ℕ) * ∑ i, δ i +
        ((m * (q₁ ℓ + (c - 1) * m) + m.choose 2 : ℕ) : ℝ≥0∞) / Fintype.card Salt) := by
  have e₁ : retryBudget qT τ ℓ m n c q₁ τ = q₁ τ + (c - 1) * n := by
    simp [retryBudget, fsFootprint, hTτ, hτℓ]
  have e₂ : retryBudget qT τ ℓ m n c q₁ ℓ = q₁ ℓ + (c - 1) * m := by
    simp [retryBudget, fsFootprint, hTℓ, hτℓ.symm]
  rw [haltGame_views_eq P n c μ good halt hgood hT hTτ]
  refine toOuterMeasure_bind_le fun ωs _ => ?_
  rw [twoPhase_none]
  refine (expect_mono fun y hy => ?_).trans_eq (expect_const _ _)
  obtain ⟨new, hnew, hcount⟩ := exists_append_of_mem_support hpre hy
  have hfail := fsHaltHybrid_retry_fail_prob_le P n c henc hτℓ hT hTτ hTℓ hnodup hguess good halt
    hgood ωs (L := y.2) fun j => by
      rw [hnew, List.append_nil]
      exact hcount j
  rwa [e₁, e₂] at hfail

/-- **The real loop of a prover with a stop is the loop of `fsStopSim` on real views.** The error is
the hiding of the leaves and the failure of the programmed loop. Each attempt of the second game
gets the view of a whole interactive run and the number of rounds after which the prover stops.
Stepped through in the body. -/
theorem fsHaltRealGame_views_error_bound (P : FSProver F Ω) (n c : ℕ) (μ : PMF Ω)
    (good : V → Bool) (halt : Ω → List (spec.range τ) → Bool)
    (hgood : ∀ ω bs, good (P.view ω bs) = true → ∀ i < bs.length, halt ω (bs.take i) = false)
    (henc : ∀ row, Function.Injective fun a => F.enc a row) (hτℓ : τ ≠ ℓ) {qT : ι → ℕ}
    (hT : ∀ d, (F.tree d).QueryBound qT) (hTτ : qT τ = 0) (hTℓ : qT ℓ = 0)
    (hnodup : ∀ ω r bs, (F.inputs r (P.view ω bs)).Nodup) {q₁ q₃ : ι → ℕ} {δ : Fin n → ℝ≥0∞}
    (hguess : ∀ i : Fin n, InputGuess P n (retryBudget qT τ ℓ m n c q₁) i (δ i))
    {pre : MultiOracleComp spec Aux} {post : Option Out → Aux → MultiOracleComp spec β}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃) :
    EventClose (fsHaltRealGame P n c μ good halt pre post)
      ((piLaw c fun _ => haltView P n μ halt).bind fun xs =>
        twoPhase pre (retryLoop Option.isSome c fun k => fsStopSim F good (xs k).2 (xs k).1)
          fun r aux => post (r.join.map F.output) aux)
      (((c * m * (q₁ ℓ + q₃ ℓ) + (c * m).choose 2 : ℕ) : ℝ≥0∞) / Fintype.card Salt +
        c * ((q₁ τ + (c - 1) * n : ℕ) * ∑ i, δ i +
          ((m * (q₁ ℓ + (c - 1) * m) + m.choose 2 : ℕ) : ℝ≥0∞) / Fintype.card Salt)) := by
  have e₁ : retryBudget qT τ ℓ m n c q₁ τ = q₁ τ + (c - 1) * n := by
    simp [retryBudget, fsFootprint, hTτ, hτℓ]
  have e₂ : retryBudget qT τ ℓ m n c q₁ ℓ = q₁ ℓ + (c - 1) * m := by
    simp [retryBudget, fsFootprint, hTℓ, hτℓ.symm]
  -- For fixed states: delayed leaves in every attempt, then programmed challenges.
  have hω (ωs : Fin c → Ω) :
      EventClose
        ((uniform (Fin c → Fin m → Salt)).bind fun S =>
          twoPhase pre
            (ProgComp.lift (honestLoop F.enc c (fun k => P.rows (ωs k))
              (fun k => fsChooseHalt P n good halt (ωs k)) S))
            fun o aux => post (o.map F.output) aux)
        (twoPhase pre (retryLoop Option.isSome c fun k => fsHaltHybrid P n good halt (ωs k))
          fun r aux => post (r.join.map F.output) aux)
        (((c * m * (q₁ ℓ + q₃ ℓ) + (c * m).choose 2 : ℕ) : ℝ≥0∞) / Fintype.card Salt +
          c * ((q₁ τ + (c - 1) * n : ℕ) * ∑ i, δ i +
            ((m * (q₁ ℓ + (c - 1) * m) + m.choose 2 : ℕ) : ℝ≥0∞) / Fintype.card Salt)) := by
    have hL := honestLoop_twoPhase_error_bound F.enc henc
      (q₂ := fun j => qT j + (Function.update (fun _ => 0) τ n j + 0))
      (by rw [hTℓ, Function.update_of_ne hτℓ.symm]) c (fun k => P.rows (ωs k))
      (fun k => fsChooseHalt P n good halt (ωs k))
      (fun k d => fsChooseHalt_queryBound P n good halt (ωs k) hT d) hpre
      (post := fun o aux => post (o.map F.output) aux) (fun o aux => hpost _ aux)
    rw [delayedLoop_eq_retryLoop, twoPhase_map] at hL
    have h₂ := programQueries_error_bound (fun j => j = τ) pre
      (retryLoop Option.isSome c fun k =>
        delayedTry F.enc (P.rows (ωs k)) (fsChooseHalt P n good halt (ωs k)))
      (fun r aux => post (r.join.map F.output) aux)
    rw [programQueries_retryLoop] at h₂
    refine hL.trans (h₂.mono ?_)
    rw [twoPhase_none]
    refine (expect_mono fun y hy => ?_).trans_eq (expect_const _ _)
    obtain ⟨new, hnew, hcount⟩ := exists_append_of_mem_support hpre hy
    have hfail := fsHaltHybrid_retry_fail_prob_le P n c henc hτℓ hT hTτ hTℓ hnodup hguess good
      halt hgood ωs (L := y.2) fun j => by
        rw [hnew, List.append_nil]
        exact hcount j
    rwa [e₁, e₂] at hfail
  -- Average over the states: each attempt has the view and the stop of an interactive run.
  have h := eventClose_bind_const (piLaw c fun _ => μ) fun ωs _ => hω ωs
  rw [haltGame_views_eq P n c μ good halt hgood hT hTτ]
  exact h

/-- **Fiat–Shamir with retries keeps zero knowledge for a prover that stops early, when only the
views that pass are simulated.** The prover stops before a round when `halt` holds. The simulated
game is `fsForgetSimGame`, and `hint` is the hypothesis on the interactive layer. The bound is:

`c * εint + (c * m * (q₁ ℓ + q₃ ℓ) + C(c * m, 2)) / |Salt|
  + 2 * c * ((q₁ τ + (c - 1) * n) * ∑ i, δ i + (m * (q₁ ℓ + (c - 1) * m) + C(m, 2)) / |Salt|)
  + c * (q₁ τ * ∑ i, δ i + (m * q₁ ℓ + C(m, 2)) / |Salt|) + c * εd`.

`hgood` says that a view that passes belongs to a run that did not stop. `hdiscard` is needed
for every number `s` of rounds of a discarded attempt. Stepped through in the body. -/
theorem fiatShamir_halt_forget_error_bound (P : FSProver F Ω) (n c : ℕ) (μ : PMF Ω)
    (sim : PMF (Option V)) (good : V → Bool) (halt : Ω → List (spec.range τ) → Bool)
    (hgood : ∀ ω bs, good (P.view ω bs) = true → ∀ i < bs.length, halt ω (bs.take i) = false)
    {εint : ℝ≥0∞}
    (hint : EventClose ((interactiveView P n μ).map (forgetView good)) sim εint)
    (henc : ∀ row, Function.Injective fun a => F.enc a row) (hτℓ : τ ≠ ℓ) {qT : ι → ℕ}
    (hT : ∀ d, (F.tree d).QueryBound qT) (hTτ : qT τ = 0) (hTℓ : qT ℓ = 0)
    (hnodup : ∀ ω r bs, (F.inputs r (P.view ω bs)).Nodup) {q₁ q₃ : ι → ℕ} {δ : Fin n → ℝ≥0∞}
    (hguess : ∀ i : Fin n, InputGuess P n (retryBudget qT τ ℓ m n c q₁) i (δ i)) {εd : ℝ≥0∞}
    (hdiscard : ∀ ω (bs : Fin n → spec.range τ) (s : ℕ),
      DiscardGuess F s (P.view ω (List.ofFn bs)) (retryBudget qT τ ℓ m n c q₁)
        (fun j => q₁ j + fsFootprint qT τ ℓ m n j + q₃ j) εd)
    {pre : MultiOracleComp spec Aux} {post : Option Out → Aux → MultiOracleComp spec β}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃) :
    EventClose (fsHaltRealGame P n c μ good halt pre post) (fsForgetSimGame F c sim pre post)
      (c * εint +
        ((((c * m * (q₁ ℓ + q₃ ℓ) + (c * m).choose 2 : ℕ) : ℝ≥0∞) / Fintype.card Salt +
            c * ((q₁ τ + (c - 1) * n : ℕ) * ∑ i, δ i +
              ((m * (q₁ ℓ + (c - 1) * m) + m.choose 2 : ℕ) : ℝ≥0∞) / Fintype.card Salt)) +
          (c * ((q₁ τ + (c - 1) * n : ℕ) * ∑ i, δ i +
              ((m * (q₁ ℓ + (c - 1) * m) + m.choose 2 : ℕ) : ℝ≥0∞) / Fintype.card Salt) +
            c * (q₁ τ * ∑ i, δ i + ((m * q₁ ℓ + m.choose 2 : ℕ) : ℝ≥0∞) / Fintype.card Salt) +
            c * εd))) := by
  -- The real game is the loop of `fsStopSim` on interactive views with their stops.
  have hreal := fsHaltRealGame_views_error_bound P n c μ good halt hgood henc hτℓ hT hTτ hTℓ
    hnodup hguess hpre hpost
  have hξ : ∀ x ∈ (haltView P n μ halt).support, (F.coins x.1).length ≤ n ∧
      DiscardGuess F x.2 x.1 (retryBudget qT τ ℓ m n c q₁)
        (fun j => q₁ j + fsFootprint qT τ ℓ m n j + q₃ j) εd := by
    intro x hx
    rw [haltView] at hx
    obtain ⟨ω, -, hx⟩ := (PMF.mem_support_bind_iff _ _ _).mp hx
    obtain ⟨bs, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
    exact ⟨by rw [P.coins_view, List.length_ofFn], hdiscard ω bs _⟩
  have hforget : (piLaw c fun _ => (haltView P n μ halt).map fun x => forgetView good x.1) =
      piLaw c fun _ => (interactiveView P n μ).map (forgetView good) := by
    rw [← haltView_map_fst P n μ halt, PMF.map_comp]
    rfl
  -- The forgetting simulator on what is simulated of the interactive views. It does not read
  -- where an attempt stopped.
  have hmix := forget_mixture_eventClose good hT hpre
    (post := fun r aux => post (r.join.map F.output) aux) (fun r aux => hpost _ aux)
    (haltView P n μ halt) hξ
  rw [hforget] at hmix
  have hA := haltGame_views_fail_prob_le P n c μ good halt hgood henc hτℓ hT hTτ hTℓ hnodup
    hguess hpre fun r aux => post (r.join.map F.output) aux
  have hB := fsForget_views_fail_prob_le P n c μ good henc hτℓ hT hTτ hTℓ hnodup
    (fun i => (hguess i).mono fun j => Nat.le_add_right _ _) hpre
    fun r aux => post (r.join.map F.output) aux
  -- The interactive simulator, once for each attempt.
  have hsim := Retry.eventClose_bind_kernel
    (Retry.eventClose_piLaw c fun _ : Fin c => hint)
    fun os => twoPhase pre (retryLoop Option.isSome c fun k => fsForgetSim F (os k))
      fun r aux => post (r.join.map F.output) aux
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsim
  rw [add_comm (c * εint)]
  exact (hreal.trans (hmix.mono (add_le_add (add_le_add hA hB) le_rfl))).trans hsim

end Halt

end PQZcash.Hinoki.ZK
