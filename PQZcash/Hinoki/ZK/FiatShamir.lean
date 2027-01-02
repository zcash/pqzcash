module

public import PQZcash.Hinoki.ZK.Retry
public import PQZcash.Hinoki.ZK.RootGuess

@[expose] public section

/-!
# Fiat–Shamir for a protocol with one salted commitment

A public-coin protocol with a salted commitment is made non-interactive by hashing. This file has
the format of such a protocol, its honest prover, the simulator that programs the hashes, and the
bound on the failure of that simulator. The theorems about the retry loop (`FiatShamirHalt.lean`,
`LeavesOpen.lean`) build on them. No protocol is fixed.

## The protocol

Two oracles of `spec` have a role: the leaf oracle `ℓ` and the transcript oracle `τ`, with
`τ ≠ ℓ`. `Block` below is the range of `τ`.

* `FSFormat` is the public format. The prover commits to `m` columns: leaf `j` is the answer of `ℓ`
  at `enc (salt j) (row j)`, and `tree` hashes the `m` leaf digests to a tree with a root. A view
  `v : V` of the interactive protocol has the verifier's coins `coins v`, one whole block for each
  round, the opened positions `opened v`, and the columns `openedRow v` at opened positions only.
  `inputs r v` are the transcript inputs that derive the challenges, for the root `r`. `publish`
  builds the proof from the tree, the view and the opened salts.
* `FSProver` is the honest prover with the private state `ω`, which holds the witness and the
  coins. `next ω r bs` is the transcript input of the round after the blocks `bs`. It is any
  function of the root and of all earlier blocks, so it may hold the context, the root, the
  prover's messages so far, and the earlier challenges. `view ω bs` is the view of the interactive
  run with the verifier's coins `bs`.
* A challenge may use less than a block. The view holds the whole block, the protocol uses the
  prefix that it needs, and the simulator programs the whole block. So the interactive statement
  that is fed in is about a verifier who sends whole blocks.

## The failure of the simulator

`fsSim_fail_prob_le` bounds the probability that the simulator cannot program, where `q₁` bounds
the queries of the first phase `pre`. It has two terms.

* The failed opening: an opened salted column that `pre` asked, or two equal ones.
* A **prior hit**: `pre` asked a transcript input of the proof. `δ i` bounds the probability that
  the input of round `i` equals a fixed value (`InputGuess`). Each of the `q₁ τ` entries of `pre`
  is counted against each round.

`InputGuess` is proved in two ways. `inputGuess_of_root`: an input that is injective in the root is
as hard to guess as the root. `inputGuess_of_answer`: an input that is injective in the block before
it is hit with probability `1 / |Block|`. `inputGuess_chain` uses the first for round `0` and the
second for the later rounds, and the last term becomes `q₁ τ * (ρ + (n - 1) / |Block|)`. For the
Merkle tree of BLAKE2s, `RootGuess.lean` gives `ρ = rootGuess h c` (`merkleLevels_root_guess_le`).

## What this file does not cover

* One proof and one commitment. A protocol with two trees, such as Hinoki, needs the hiding of
  leaves for a second commitment made after oracle queries of the challenger. `Trees.lean` has it
  for one commitment.
* The honest schedule: the prover hashes the leaves, then the tree, then one transcript input for
  each round. No work nonce is searched and no attempt is retried.
* Classical queries. The observer is a computation with query budgets, not a quantum algorithm.
* Zero knowledge only. Nothing here is about soundness of the hashed protocol.
-/

namespace PQZcash.Oracle

open PQZcash.Hinoki.ZK
open scoped ENNReal

universe u uι ud ur

/-! ## More on programming in place of querying -/

namespace ProgComp

variable {ι : Type uι} {spec : OracleSpec.{uι, ud, ur} ι} [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)] {α β : Type u} (S : ι → Prop) [DecidablePred S]

/-- Programming in place of querying commutes with sequencing. -/
theorem programQueries_bind (A : ProgComp spec α) (f : α → ProgComp spec β) :
    (A >>= f).programQueries S = A.programQueries S >>= fun a => (f a).programQueries S := by
  induction A with
  | pure a => rfl
  | query j t k ih =>
    change programQueries S (.query j t fun r => k r >>= f) = _
    by_cases hS : S j
    · simp only [programQueries, hS, ↓reduceIte]
      exact congrArg (ProgComp.draw _) (funext fun r => congrArg (ProgComp.program j t r) (ih r))
    · simp only [programQueries, hS, ↓reduceIte]
      exact congrArg (ProgComp.query j t) (funext ih)
  | draw γ k ih => exact congrArg (ProgComp.draw γ) (funext ih)
  | program j t r k ih => exact congrArg (ProgComp.program j t r) ih

/-- Programming a list of entries is not changed, only what follows it. -/
theorem programQueries_programAll (entries : spec.Log) (k : ProgComp spec α) :
    (programAll entries k).programQueries S = programAll entries (k.programQueries S) := by
  induction entries with
  | nil => rfl
  | cons e entries ih => exact congrArg (ProgComp.program e.1.1 e.1.2 e.2) ih

/-- A computation that never asks an oracle in `S` is not changed. -/
theorem programQueries_lift [DecidableEq ι] {A : MultiOracleComp spec α} {q : ι → ℕ}
    (hq : A.QueryBound q) (hS : ∀ j, S j → q j = 0) :
    (lift A).programQueries S = lift A := by
  induction hq with
  | pure a q => rfl
  | @query i t k q _ ih =>
    have hi : ¬S i := fun h => by
      have := hS i h
      rw [Function.update_self] at this
      omega
    have hq' : ∀ j, S j → q j = 0 := fun j hj => by
      have := hS j hj
      rcases eq_or_ne j i with rfl | hji
      · exact absurd hj hi
      · rwa [Function.update_of_ne hji] at this
    simp only [lift, programQueries, hi, ↓reduceIte]
    exact congrArg (ProgComp.query i t) (funext fun r => ih r hq')

end ProgComp

/-! ## More on the two-phase experiment -/

section TwoPhase

variable {ι : Type uι} {spec : OracleSpec.{uι, ud, ur} ι} [DecidableEq ι]
  [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)] [∀ i, Nonempty (spec.range i)]
  {Aux Out Out' β : Type u}

/-- A public function of the challenger's output may be applied by the challenger or by the
observer. -/
theorem twoPhase_map (pre : MultiOracleComp spec Aux) (chal : ProgComp spec Out) (f : Out → Out')
    (post : Out' → Aux → MultiOracleComp spec β) :
    twoPhase pre (chal >>= fun o => ProgComp.pure (f o)) post =
      twoPhase pre chal fun o aux => post (f o) aux := by
  simp only [twoPhase, twoPhaseComp, ProgComp.bind_assoc]
  rfl

/-- **A challenger that is a mixture.** If on every cache the challenger runs like `c' a` for a
draw `a` from `μ`, the experiment is the mixture of the experiments with `c' a`. The draw does not
depend on the first phase, so it may be made before it. -/
theorem twoPhase_eq_bind_of_run {Ω : Type*} (pre : MultiOracleComp spec Aux)
    (chal : ProgComp spec Out) (μ : PMF Ω) (c' : Ω → ProgComp spec Out)
    (post : Out → Aux → MultiOracleComp spec β)
    (h : ∀ L, chal.run L = μ.bind fun a => (c' a).run L) :
    twoPhase pre chal post = μ.bind fun a => twoPhase pre (c' a) post := by
  simp only [twoPhase_eq, h, PMF.bind_bind]
  exact PMF.bind_comm _ _ _

/-- The experiment fails exactly when the challenger does. -/
theorem twoPhase_none (pre : MultiOracleComp spec Aux) (chal : ProgComp spec Out)
    (post : Out → Aux → MultiOracleComp spec β) :
    (twoPhase pre chal post).toOuterMeasure {none} =
      expect (pre.runRandom []) fun y => (chal.run y.2).toOuterMeasure {none} := by
  rw [twoPhase_eq, ← expect_indicator, expect_bind]
  refine congrArg _ (funext fun y => ?_)
  rw [expect_bind, ← expect_indicator]
  refine congrArg _ (funext fun o => ?_)
  cases o with
  | none => simp
  | some z =>
    rw [ProgComp.andThen_some, expect_map]
    simp

end TwoPhase

/-! ## Entries that a successful installation leaves -/

section Install

variable {ι : Type uι} {spec : OracleSpec.{uι, ud, ur} ι} [DecidableEq ι]
  [∀ i, DecidableEq (spec.domain i)]

omit [∀ i, DecidableEq (spec.domain i)] in
/-- A cache holds an entry of every oracle that has one of its inputs. -/
theorem count_pos_of_mem_keys {L : spec.Log} {i : ι} {t : spec.domain i}
    (h : (⟨i, t⟩ : spec.Query) ∈ L.keys) : 0 < L.count i := by
  obtain ⟨r, hr⟩ := List.exists_of_mem_keys h
  exact List.countP_pos_iff.mpr ⟨_, hr, by simp⟩

omit [∀ i, DecidableEq (spec.domain i)] in
/-- The entries of two caches in sequence add up. -/
theorem count_append (L L' : spec.Log) (i : ι) :
    OracleSpec.Log.count (L ++ L') i = L.count i + L'.count i := by
  simp [OracleSpec.Log.count, List.countP_append]

end Install

end PQZcash.Oracle

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open MeasureTheory
open scoped ENNReal

universe uι ud

/-! ## Challenges that chain -/

section Chain

variable {ι : Type uι} {spec : OracleSpec.{uι, ud, 0} ι} {τ : ι}

/-- The transcript inputs of the rounds that draw the blocks `tail`, after the blocks `bs`. Each
round hashes `next` of all blocks before it. -/
def chainInputs {T B : Type*} (next : List B → T) : List B → List B → List T
  | _, [] => []
  | bs, b :: tail => next bs :: chainInputs next (bs ++ [b]) tail

/-- Every input of a chain is `next` of a prefix of the blocks. -/
theorem mem_chainInputs {T B : Type*} {next : List B → T} {bs tail : List B} {t : T}
    (h : t ∈ chainInputs next bs tail) : ∃ i < tail.length, t = next (bs ++ tail.take i) := by
  induction tail generalizing bs with
  | nil => cases h
  | cons b tail ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨0, by simp, by simp⟩
    · obtain ⟨i, hi, rfl⟩ := ih h
      exact ⟨i + 1, by simpa using hi, by simp⟩

/-- The cache entries that answer the transcript inputs `ts` with the blocks `bs`, in order. -/
def tapeEntries (τ : ι) (ts : List (spec.domain τ)) (bs : List (spec.range τ)) : spec.Log :=
  (ts.zip bs).map fun p => ⟨⟨τ, p.1⟩, p.2⟩

/-- The inputs of `tapeEntries` are among the given transcript inputs. -/
theorem mem_of_mem_keys_tapeEntries {ts : List (spec.domain τ)} {bs : List (spec.range τ)}
    {x : spec.Query} (h : x ∈ (tapeEntries τ ts bs).keys) : ∃ t ∈ ts, x = ⟨τ, t⟩ := by
  obtain ⟨r, hr⟩ := List.exists_of_mem_keys h
  obtain ⟨p, hp, heq⟩ := List.mem_map.mp hr
  exact ⟨p.1, (List.of_mem_zip hp).1, (congrArg Sigma.fst heq).symm⟩

/-- Distinct transcript inputs give entries with distinct inputs. -/
theorem nodupKeys_tapeEntries {ts : List (spec.domain τ)} (bs : List (spec.range τ))
    (h : ts.Nodup) : (tapeEntries τ ts bs).NodupKeys := by
  induction ts generalizing bs with
  | nil => simp [tapeEntries]
  | cons t ts ih =>
    cases bs with
    | nil => simp [tapeEntries]
    | cons b bs =>
      obtain ⟨hnot, hts⟩ := List.nodup_cons.mp h
      refine List.nodupKeys_cons.mpr ⟨fun hmem => hnot ?_, ih bs hts⟩
      obtain ⟨t', ht', heq⟩ := mem_of_mem_keys_tapeEntries hmem
      have heq' : (⟨τ, t⟩ : spec.Query) = ⟨τ, t'⟩ := heq
      obtain rfl : t = t' := eq_of_heq (Sigma.mk.inj heq').2
      exact ht'

/-- The entries of the transcript oracle are not entries of another oracle. -/
theorem count_tapeEntries_of_ne [DecidableEq ι] (ts : List (spec.domain τ))
    (bs : List (spec.range τ)) {i : ι} (h : τ ≠ i) :
    OracleSpec.Log.count (tapeEntries τ ts bs) i = 0 := by
  refine List.countP_eq_zero.mpr fun e he => ?_
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp he
  simpa using h

end Chain

/-! ## The protocol and its two sides -/

section Model

variable {ι : Type uι}

/-- **The public format of a non-interactive proof with one salted commitment.** These are the
functions that the verifier and the simulator share. `V` is the type of the view of the
interactive protocol: the messages, the verifier's coins as whole answer blocks, the opened
positions and the columns at those positions. `Tr` is the hashed tree, with its root in `R`. -/
structure FSFormat (spec : OracleSpec.{uι, ud, 0} ι) (τ ℓ : ι) (Salt Row V Tr R Out : Type)
    (m : ℕ) where
  /-- The input of the leaf oracle `ℓ` for a salt and a column. -/
  enc : Salt → Row → spec.domain ℓ
  /-- Hash the `m` leaf digests up to a tree. For a Merkle tree this is `merkleLevels`. -/
  tree : (Fin m → spec.range ℓ) → MultiOracleComp spec Tr
  /-- The root of a tree. -/
  root : Tr → R
  /-- The inputs of the transcript oracle `τ` that derive the challenges of a view, first round
  first. They read the commitment through its root. -/
  inputs : R → V → List (spec.domain τ)
  /-- The verifier's coins in a view: one whole answer block of `τ` for each round. -/
  coins : V → List (spec.range τ)
  /-- The opened positions of a view. -/
  opened : V → Finset (Fin m)
  /-- The columns of a view, at opened positions only. -/
  openedRow : (v : V) → (j : Fin m) → j ∈ opened v → Row
  /-- The published proof: from the tree, the view and the salts of the opened positions. It
  holds the root, the messages, the opened columns with their salts, and the paths. -/
  publish : Tr → V → (Fin m → Option Salt) → Out

variable {spec : OracleSpec.{uι, ud, 0} ι} {τ ℓ : ι} {Salt Row V Tr R Out : Type} {m : ℕ}

/-- **The honest prover of the interactive protocol.** `Ω` is its private state: the witness and
its coins. `rows` are the committed columns. `view ω bs` is the view of a run in which the
verifier's coins are the blocks `bs`. `next ω r bs` is the transcript input that derives the next
challenge after the blocks `bs`, for the root `r`. It has the prover's messages so far in it,
which are functions of `ω` and `bs`.

The three laws say that the view agrees with the public format: its coins are `bs`, its transcript
inputs are those of the chain `next`, and its opened columns are committed columns. -/
structure FSProver (F : FSFormat spec τ ℓ Salt Row V Tr R Out m) (Ω : Type) where
  /-- The committed columns. -/
  rows : Ω → Fin m → Row
  /-- The transcript input of the round after the blocks `bs`. -/
  next : Ω → R → List (spec.range τ) → spec.domain τ
  /-- The view of the interactive run with the verifier's coins `bs`. -/
  view : Ω → List (spec.range τ) → V
  coins_view : ∀ ω bs, F.coins (view ω bs) = bs
  inputs_view : ∀ ω r bs, F.inputs r (view ω bs) = chainInputs (next ω r) [] bs
  openedRow_view : ∀ ω bs j (h : j ∈ F.opened (view ω bs)), F.openedRow (view ω bs) j h = rows ω j

/-- The proof that the observer gets, from what the challenger of `Trees.lean` returns. The leaf
digests are published only as far as `publish` reads them from the tree. -/
def FSFormat.output (F : FSFormat spec τ ℓ Salt Row V Tr R Out m)
    (out : (Fin m → spec.range ℓ) × Finset (Fin m) × (Tr × V) × (Fin m → Option Salt)) : Out :=
  F.publish out.2.2.1.1 out.2.2.1.2 out.2.2.2

variable {F : FSFormat spec τ ℓ Salt Row V Tr R Out m} {Ω : Type}

variable [Fintype Salt] [Nonempty Salt]

variable [∀ i, Fintype (spec.range i)] [∀ i, Nonempty (spec.range i)]

variable (F) in
/-- **The Fiat–Shamir simulator, from a view of the interactive protocol.** It draws every leaf
digest, hashes the tree, programs the transcript oracle to answer the inputs of the view with the
coins of the view, programs the leaf oracle at the opened salted columns, and publishes. It takes no
witness and no prover, and `openedRow` gives it the opened columns only. -/
def fsSim (v : V) : ProgComp spec Out :=
  ProgComp.draw (Fin m → spec.range ℓ) fun d =>
    ProgComp.lift (F.tree d) >>= fun tr =>
      ProgComp.programAll (tapeEntries τ (F.inputs (F.root tr) v) (F.coins v))
        (delayedOpen F.enc d (F.opened v) (F.openedRow v) >>= fun salts =>
          ProgComp.pure (F.publish tr v salts))

/-- The law of the view of the interactive protocol with an honest verifier: the prover's state
is drawn from `μ` and the verifier's `n` blocks are uniform and independent of it. -/
noncomputable def interactiveView (P : FSProver F Ω) (n : ℕ) (μ : PMF Ω) : PMF V :=
  μ.bind fun ω => (uniform (Fin n → spec.range τ)).map fun bs => P.view ω (List.ofFn bs)

variable [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] {Aux β : Type}

/-! ## The simulator, run on a cache -/

/-- The delayed opening followed by `f`, on a cache: draw the salts, install the opened leaves or
fail, and continue. -/
theorem run_delayedOpen_bind {α : Type} (enc : Salt → Row → spec.domain ℓ)
    (d : Fin m → spec.range ℓ) (I : Finset (Fin m)) (o : (j : Fin m) → j ∈ I → Row)
    (f : (Fin m → Option Salt) → ProgComp spec α) (L : spec.Log) :
    (delayedOpen enc d I o >>= f).run L = (uniform (Fin m → Salt)).bind fun s =>
      (ProgComp.installAll (openedEntries enc I o s d) L).elim (PMF.pure none)
        fun L' => (f (reveal I s)).run L' := by
  change ProgComp.run (.draw (Fin m → Salt) fun s =>
    ProgComp.programAll (openedEntries enc I o s d) (ProgComp.pure (reveal I s)) >>= f) L = _
  rw [ProgComp.run]
  refine congrArg _ (funext fun s => ?_)
  rw [ProgComp.programAll_bind, ProgComp.run_programAll]
  cases ProgComp.installAll (openedEntries enc I o s d) L <;> rfl

variable (F) in
/-- The end of the simulator on a cache, for the digests `d` and the tree `tr`: draw the salts,
install the opened leaves or fail, and publish. -/
noncomputable def openLaw (v : V) (d : Fin m → spec.range ℓ) (tr : Tr) (L : spec.Log) :
    PMF (Option (Out × spec.Log)) :=
  (uniform (Fin m → Salt)).bind fun s =>
    (ProgComp.installAll (openedEntries F.enc (F.opened v) (F.openedRow v) s d) L).elim
      (PMF.pure none) fun L' => PMF.pure (some (F.publish tr v (reveal (F.opened v) s), L'))

variable (F) in
/-- The simulator on a cache, step by step: draw the digests, hash the tree, install the
challenge blocks or fail, then `openLaw`. -/
theorem run_fsSim (v : V) (L : spec.Log) :
    (fsSim F v).run L = (uniform (Fin m → spec.range ℓ)).bind fun d =>
      ((F.tree d).runRandom L).bind fun z =>
        (ProgComp.installAll (tapeEntries τ (F.inputs (F.root z.1) v) (F.coins v)) z.2).elim
          (PMF.pure none) fun L₂ => openLaw F v d z.1 L₂ := by
  rw [fsSim, ProgComp.run]
  refine congrArg _ (funext fun d => ?_)
  rw [ProgComp.run_lift_bind]
  refine congrArg _ (funext fun z => ?_)
  rw [ProgComp.run_programAll]
  cases ProgComp.installAll (tapeEntries τ (F.inputs (F.root z.1) v) (F.coins v)) z.2 with
  | none => rfl
  | some L₂ => exact run_delayedOpen_bind _ _ _ _ _ _

/-! ## The simulator rarely fails

The simulator fails when an input that it programs is in the cache. For the transcript oracle
that is a prior hit: the first phase asked an input of the chain. For the leaf oracle it is a
salted column that the first phase asked, or two equal salted columns. -/

/-- **A transcript input is hard to guess.** After the first phase left a cache `L` within the
budget `q₁`, the input of round `i` of an honest run equals any fixed `t` with probability at most
`δ`. The probability is over the verifier's uniform blocks, the leaf digests and the answers that
the tree gets. `inputGuess_of_root` and `inputGuess_of_answer` derive it. -/
def InputGuess (P : FSProver F Ω) (n : ℕ) (q₁ : ι → ℕ) (i : ℕ) (δ : ℝ≥0∞) : Prop :=
  ∀ (ω : Ω) (L : spec.Log), (∀ j, L.count j ≤ q₁ j) → ∀ t : spec.domain τ,
    ((uniform (Fin n → spec.range τ)).bind fun bs =>
        ((uniform (Fin m → spec.range ℓ)).bind fun d =>
          (F.tree d).runRandom L).map (Prod.mk bs)).toOuterMeasure
      {y | P.next ω (F.root y.2.1) ((List.ofFn y.1).take i) = t} ≤ δ

variable (F) in
/-- The opening of the simulator fails with probability at most `(m * c + C(m, 2)) / |Salt|` on
a cache with `c` entries of the leaf oracle, when the opened columns are columns of a total table
`rows`. The table is only used to count. -/
theorem openLaw_fail_prob_le (henc : ∀ row, Function.Injective fun a => F.enc a row) (v : V)
    (rows : Fin m → Row) (hrows : ∀ j (h : j ∈ F.opened v), F.openedRow v j h = rows j)
    (d : Fin m → spec.range ℓ) (tr : Tr) {L : spec.Log} {c : ℕ} (hL : L.count ℓ ≤ c) :
    (openLaw F v d tr L).toOuterMeasure {none} ≤
      ((m * c + m.choose 2 : ℕ) : ℝ≥0∞) / Fintype.card Salt := by
  refine le_trans ?_ (leafInputs_bad_prob_le F.enc henc rows hL)
  rw [openLaw, ← expect_indicator, ← expect_indicator, expect_bind]
  refine expect_mono fun s _ => ?_
  by_cases hs : Function.Injective (leafInputs F.enc rows s) ∧
      ∀ j, (⟨ℓ, leafInputs F.enc rows s j⟩ : spec.Query) ∉ L.keys
  · have hopen : F.openedRow v = fun j _ => rows j := funext₂ hrows
    rw [hopen, installAll_openedEntries F.enc hs.1 (unasked_entriesAt.mpr fun j _ => hs.2 j)]
    simp
  · rw [Set.indicator_of_mem (show s ∈ {s | ¬(Function.Injective (leafInputs F.enc rows s) ∧
      ∀ j, (⟨ℓ, leafInputs F.enc rows s j⟩ : spec.Query) ∉ L.keys)} from hs)]
    exact expect_le_one fun o _ => indicator_one_le_one _ o

/-- **The simulator rarely fails on an honest view, for a fixed cache.** Let `L` be a cache
within the budget `q₁`. Over uniform coins `bs` of the verifier, the simulator on the view of the
run with `bs` fails with probability at most
`q₁ τ * ∑ i, δ i + (m * q₁ ℓ + C(m, 2)) / |Salt|`. The first term is a prior hit at a transcript
input, the second a failed opening. Stepped through in the body. -/
theorem fsSim_fail_prob_le (P : FSProver F Ω) (n : ℕ)
    (henc : ∀ row, Function.Injective fun a => F.enc a row) (hτℓ : τ ≠ ℓ) {qT : ι → ℕ}
    (hT : ∀ d, (F.tree d).QueryBound qT) (hTτ : qT τ = 0) (hTℓ : qT ℓ = 0)
    (hnodup : ∀ ω r bs, (F.inputs r (P.view ω bs)).Nodup) {q₁ : ι → ℕ} {δ : Fin n → ℝ≥0∞}
    (hguess : ∀ i : Fin n, InputGuess P n q₁ i (δ i)) (ω : Ω) {L : spec.Log}
    (hL : ∀ j, L.count j ≤ q₁ j) :
    (expect (uniform (Fin n → spec.range τ)) fun bs =>
        ((fsSim F (P.view ω (List.ofFn bs))).run L).toOuterMeasure {none}) ≤
      q₁ τ * ∑ i, δ i + ((m * q₁ ℓ + m.choose 2 : ℕ) : ℝ≥0∞) / Fintype.card Salt := by
  -- A hit: the first phase asked an input of the chain.
  let Hit : Set ((Fin n → spec.range τ) × (Tr × spec.Log)) := {y | ∃ i : Fin n,
    (⟨τ, P.next ω (F.root y.2.1) ((List.ofFn y.1).take i)⟩ : spec.Query) ∈ L.keys}
  -- Without a hit the challenge blocks are installed, and only the opening can fail.
  have hpt (bs : Fin n → spec.range τ) (d : Fin m → spec.range ℓ) (z : Tr × spec.Log)
      (hz : z ∈ ((F.tree d).runRandom L).support) :
      ((ProgComp.installAll (tapeEntries τ (F.inputs (F.root z.1) (P.view ω (List.ofFn bs)))
          (F.coins (P.view ω (List.ofFn bs)))) z.2).elim (PMF.pure none)
        fun L₂ => openLaw F (P.view ω (List.ofFn bs)) d z.1 L₂).toOuterMeasure {none} ≤
        Hit.indicator (fun _ => 1) (bs, z) +
          ((m * q₁ ℓ + m.choose 2 : ℕ) : ℝ≥0∞) / Fintype.card Salt := by
    by_cases hhit : (bs, z) ∈ Hit
    · rw [Set.indicator_of_mem hhit]
      exact (toOuterMeasure_apply_le_one _ _).trans le_self_add
    · obtain ⟨new, hnew, hcount⟩ := exists_append_of_mem_support (hT d) hz
      have hfresh : ∀ x ∈ (tapeEntries τ (F.inputs (F.root z.1) (P.view ω (List.ofFn bs)))
          (F.coins (P.view ω (List.ofFn bs)))).keys, x ∉ z.2.keys := by
        intro x hx hmem
        obtain ⟨t, ht, rfl⟩ := mem_of_mem_keys_tapeEntries hx
        rw [P.inputs_view] at ht
        obtain ⟨i, hi, rfl⟩ := mem_chainInputs ht
        rw [hnew, List.keys_append, List.mem_append] at hmem
        rcases hmem with hmem | hmem
        · have := count_pos_of_mem_keys hmem
          have := hcount τ
          omega
        · rw [List.length_ofFn] at hi
          exact hhit ⟨⟨i, hi⟩, by simpa using hmem⟩
      rw [ProgComp.installAll_of_fresh (nodupKeys_tapeEntries _ (hnodup ω _ _)) hfresh,
        Set.indicator_of_notMem hhit, zero_add]
      refine openLaw_fail_prob_le F henc _ (P.rows ω) (P.openedRow_view ω _) d z.1 ?_
      have h₀ : OracleSpec.Log.count (tapeEntries τ (F.inputs (F.root z.1)
          (P.view ω (List.ofFn bs))) (F.coins (P.view ω (List.ofFn bs)))).reverse ℓ = 0 := by
        rw [OracleSpec.Log.count, List.countP_reverse]
        exact count_tapeEntries_of_ne _ _ hτℓ
      have h₁ := hcount ℓ
      have h₂ := hL ℓ
      rw [count_append, hnew, count_append, h₀]
      omega
  -- The joint law of the verifier's blocks and the tree.
  let ν : PMF ((Fin n → spec.range τ) × (Tr × spec.Log)) :=
    (uniform (Fin n → spec.range τ)).bind fun bs =>
      ((uniform (Fin m → spec.range ℓ)).bind fun d => (F.tree d).runRandom L).map (Prod.mk bs)
  -- A hit at round `i` is a prior hit of an input that is hard to guess.
  have hround (i : Fin n) : ν.toOuterMeasure {y | ∃ t, (⟨τ, t⟩ : spec.Query) ∈ L.keys ∧
      t = P.next ω (F.root y.2.1) ((List.ofFn y.1).take i)} ≤ L.count τ * δ i :=
    prior_hit_prob_le ν (fun y => P.next ω (F.root y.2.1) ((List.ofFn y.1).take i)) τ
      (fun t => t) (δ i) (hguess i ω L hL) L
  have hhit : ν.toOuterMeasure Hit ≤ q₁ τ * ∑ i, δ i := by
    have hsub : Hit ⊆ ⋃ i ∈ (Finset.univ : Finset (Fin n)),
        {y | ∃ t, (⟨τ, t⟩ : spec.Query) ∈ L.keys ∧
          t = P.next ω (F.root y.2.1) ((List.ofFn y.1).take i)} := by
      rintro y ⟨i, hi⟩
      exact Set.mem_biUnion (Finset.mem_univ i) ⟨_, hi, rfl⟩
    calc ν.toOuterMeasure Hit
        ≤ ∑ i : Fin n, ν.toOuterMeasure {y | ∃ t, (⟨τ, t⟩ : spec.Query) ∈ L.keys ∧
            t = P.next ω (F.root y.2.1) ((List.ofFn y.1).take i)} :=
          (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
      _ ≤ ∑ i : Fin n, (L.count τ : ℝ≥0∞) * δ i := Finset.sum_le_sum fun i _ => hround i
      _ ≤ q₁ τ * ∑ i, δ i := by
          rw [← Finset.mul_sum]
          gcongr
          exact hL τ
  calc (expect (uniform (Fin n → spec.range τ)) fun bs =>
        ((fsSim F (P.view ω (List.ofFn bs))).run L).toOuterMeasure {none})
      ≤ expect ν fun y => Hit.indicator (fun _ => 1) y +
          ((m * q₁ ℓ + m.choose 2 : ℕ) : ℝ≥0∞) / Fintype.card Salt := by
        simp only [ν, expect_bind, expect_map]
        refine expect_mono fun bs _ => ?_
        rw [← expect_indicator, run_fsSim, expect_bind]
        refine expect_mono fun d _ => ?_
        rw [expect_bind]
        refine expect_mono fun z hz => ?_
        rw [expect_indicator]
        exact hpt bs d z hz
    _ = ν.toOuterMeasure Hit + ((m * q₁ ℓ + m.choose 2 : ℕ) : ℝ≥0∞) / Fintype.card Salt := by
        rw [expect_add, expect_const, expect_indicator]
    _ ≤ _ := by
        exact add_le_add hhit le_rfl

/-! ## Two ways to see that an input is hard to guess -/

omit [Fintype Salt] [Nonempty Salt] in
/-- **An input that holds the root is as hard to guess as the root.** Let the root of the tree
on fresh digests equal any fixed value with probability at most `ρ`, after any first phase within
the budget. If the input of round `i` is injective in the root, it is hard to guess with the
same `ρ`. For the Merkle tree of BLAKE2s, `merkleRoot_guess_le` gives `ρ = rootGuess h c`. -/
theorem inputGuess_of_root (P : FSProver F Ω) (n : ℕ) {q₁ : ι → ℕ} {ρ : ℝ≥0∞}
    (hroot : ∀ L : spec.Log, (∀ j, L.count j ≤ q₁ j) → ∀ r₀ : R,
      ((uniform (Fin m → spec.range ℓ)).bind fun d => (F.tree d).runRandom L).toOuterMeasure
        {z | F.root z.1 = r₀} ≤ ρ)
    (i : ℕ) (hinj : ∀ ω (bs : Fin n → spec.range τ),
      Function.Injective fun r => P.next ω r ((List.ofFn bs).take i)) :
    InputGuess P n q₁ i ρ := by
  intro ω L hL t
  refine toOuterMeasure_bind_le fun bs _ => ?_
  rw [PMF.toOuterMeasure_map_apply]
  by_cases h : ∃ r, P.next ω r ((List.ofFn bs).take i) = t
  · obtain ⟨r, rfl⟩ := h
    exact (measure_mono fun z hz => hinj ω bs hz).trans (hroot L hL r)
  · have hempty : Prod.mk bs ⁻¹' {y : (Fin n → spec.range τ) × (Tr × spec.Log) |
        P.next ω (F.root y.2.1) ((List.ofFn y.1).take i) = t} = ∅ :=
      Set.eq_empty_of_forall_notMem fun z hz => h ⟨_, hz⟩
    rw [hempty]
    simp

omit [Fintype Salt] [Nonempty Salt] in
/-- **An input that holds the last answer is as hard to guess as the answer.** If the input of
round `i + 1` is injective in the block of round `i`, it equals a fixed value with probability at
most `1 / |Block|`. The block is uniform and independent of the earlier blocks and of the tree.
No bound on the first phase is used. -/
theorem inputGuess_of_answer (P : FSProver F Ω) (n : ℕ) (q₁ : ι → ℕ) (i : Fin n)
    (hinj : ∀ ω r bs, Function.Injective fun b => P.next ω r (bs ++ [b])) :
    InputGuess P n q₁ (i + 1) (1 / Fintype.card (spec.range τ)) := by
  intro ω L _ t
  have htake (bs : Fin n → spec.range τ) :
      (List.ofFn bs).take (i + 1) = (List.ofFn bs).take i ++ [bs i] := by
    rw [List.take_add_one, List.getElem?_ofFn]
    simp
  have hpre {s s' : Fin n → spec.range τ} (hs : ∀ k, k ≠ i → s k = s' k) :
      (List.ofFn s).take i = (List.ofFn s').take i := by
    refine List.ext_getElem (by simp) fun k h₁ h₂ => ?_
    have hk : k < i := by
      rw [List.length_take] at h₁
      omega
    simp only [List.getElem_take, List.getElem_ofFn]
    exact hs ⟨k, hk.trans i.isLt⟩ (Fin.ne_of_lt hk)
  have h := coord_prob_le (Salt := spec.range τ) i
    (fun _ => (uniform (Fin m → spec.range ℓ)).bind fun d => (F.tree d).runRandom L)
    (fun bs z => {b | P.next ω (F.root z.1) ((List.ofFn bs).take i ++ [b]) = t}) 1
    (fun s s' hs a => by simp only [hpre hs])
    (fun s z _ => (Set.ncard_le_one (Set.toFinite _)).mpr fun a ha b hb =>
      hinj ω _ _ (ha.trans hb.symm))
  simp only [htake]
  rw [Nat.cast_one] at h
  exact h

omit [Fintype Salt] [Nonempty Salt] in
/-- **The chain.** The first input holds the root, and each later input holds the answer before
it. So the first input is as hard to guess as the root, and each later one as a block. -/
theorem inputGuess_chain (P : FSProver F Ω) (n : ℕ) {q₁ : ι → ℕ} {ρ : ℝ≥0∞}
    (hroot : ∀ L : spec.Log, (∀ j, L.count j ≤ q₁ j) → ∀ r₀ : R,
      ((uniform (Fin m → spec.range ℓ)).bind fun d => (F.tree d).runRandom L).toOuterMeasure
        {z | F.root z.1 = r₀} ≤ ρ)
    (hfirst : ∀ ω, Function.Injective fun r => P.next ω r [])
    (hlater : ∀ ω r bs, Function.Injective fun b => P.next ω r (bs ++ [b])) (i : Fin n) :
    InputGuess P n q₁ i (if (i : ℕ) = 0 then ρ else 1 / Fintype.card (spec.range τ)) := by
  obtain ⟨_ | k, hk⟩ := i
  · exact inputGuess_of_root P n hroot 0 fun ω bs => by simpa using hfirst ω
  · exact inputGuess_of_answer P n q₁ ⟨k, Nat.lt_of_succ_lt hk⟩ hlater

/-- The guesses of a chain of `n` rounds add up to that of the root and `n - 1` blocks. -/
theorem sum_chain_le (n : ℕ) (ρ c : ℝ≥0∞) :
    ∑ i : Fin n, (if (i : ℕ) = 0 then ρ else c) ≤ ρ + (n - 1 : ℕ) * c := by
  cases n with
  | zero => simp
  | succ k => simp [Fin.sum_univ_succ]

end Model

/-! ## The root of the BLAKE2s Merkle tree -/

/-- **The hypothesis on the root holds for the Merkle tree of BLAKE2s.** With the tree
`merkleLevels h` and the root `treeRoot`, after a first phase that asked the node oracle at most
`q₁ .merkleNode` times, the root of fresh leaf digests equals any fixed digest with probability at
most `rootGuess h (q₁ .merkleNode)`. This is the hypothesis `hroot` of `inputGuess_of_root`. -/
theorem merkleLevels_root_guess_le (h : ℕ) (q₁ : Blake2sOracle → ℕ) (L : blake2s.Log)
    (hL : ∀ j, L.count j ≤ q₁ j) (r₀ : Digest) :
    ((uniform (Fin (2 ^ h) → Digest)).bind fun d =>
        (merkleLevels h d).runRandom L).toOuterMeasure {z | treeRoot z.1 = r₀} ≤
      rootGuess h (q₁ .merkleNode) :=
  merkleRoot_guess_le h (fun _ => L) _ (fun _ _ => rfl) (fun _ => hL _) r₀

end PQZcash.Hinoki.ZK
