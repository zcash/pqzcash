module

public import PQZcash.Hinoki.ZK.FiatShamirTry
public import PQZcash.Hinoki.ZK.HiddenRun

@[expose] public section

/-!
# Fiat–Shamir with retries when only the views that pass are simulated

A prover makes one attempt and discards it when the public test `good` fails, up to `c` times. This
file compares the retry loop on real views with a loop that is given only the views that pass, and
the probability of failure. Nothing is assumed about the content of a failed view.
`FiatShamirHalt.lean` proves zero knowledge of the retry loop from it. The model is the programmable
random-oracle model, one statement, one commitment tree, a classical oracle, no proof of work.

## The games

* The real game is `fsHaltRealGame` of `FiatShamirHalt.lean`. Up to `c` honest attempts run on one
  cache, with fresh coins each. A failed attempt publishes nothing, and its entries stay in the
  cache: `m` leaves, the tree, and up to `n` transcript inputs. The observer `post` gets the first
  proof, or `none`.
* `fsForgetSimGame` draws for each attempt, from `sim : PMF (Option V)`, a simulated view or
  `none` for a failure. `fsForgetSim` on a view programs and opens as `fsSim` does. On `none` it
  does nothing. It takes no witness and does not read `good`.

## What the simulator does for a failed attempt

Nothing: a failed attempt of `fsForgetSim` leaves no entry in the cache. The alternatives fail,
as follows.

* It cannot program the transcript inputs of the failed attempt. They are functions of the
  messages of a failed view, and the hypothesis gives no simulator for those.
* It could hash a tree over fresh digests and leave only those entries. The proof would then
  need the root of that tree to stay unknown to the rest of the simulated game, which is the
  bound below once more, and it would need to reorder the simulated game around those entries.
* With nothing left, the rest of the simulated game does not depend on the discarded attempt.
  The real entries of a discarded attempt are then compared with a cache that lacks them, and
  the two runs agree until someone asks one of them (`expect_run_le_of_hidden` and
  `expect_run_ge_of_hidden` of `HiddenRun.lean`).

So the real game holds entries that the simulated game lacks, and the theorem pays for each way
to find one: the term `c * εd` of `§ The bound`. The counts of the bound need no entries from
the simulator: every budget is that of the real game.

## The input

* **Exact hiding given the public predicate** is an input, `hint`: what is simulated of one
  interactive view, the view if `good` holds and `none` if not (`forgetView`), is within `εint` of
  `sim`. It says nothing about a failed view beyond its probability.

## The bound

  `c * εint + (c * m * (q₁ ℓ + q₃ ℓ) + C(c * m, 2)) / |Salt|
    + 2 * c * ((q₁ τ + (c - 1) * n) * ∑ i, δ i + (m * (q₁ ℓ + (c - 1) * m) + C(m, 2)) / |Salt|)
    + c * (q₁ τ * ∑ i, δ i + (m * q₁ ℓ + C(m, 2)) / |Salt|) + c * εd`

This is the bound of `fiatShamir_halt_forget_error_bound`, which states the third term as two equal
summands.

* `c * εint`: the interactive simulator of the views that pass, once for each attempt.
* The second term is the hiding of the leaves of all attempts, as in `FiatShamirTry.lean`.
* The third term is twice the failure of the programmed loop on real views. Once for programming the
  challenges. Once more because the comparison with the forgetting game loses track of a run that
  fails: a run that fails on the cache without the discarded entries may have asked one of them
  first.
* The fourth term is the failure of the forgetting loop (`fsForget_views_fail_prob_le`). It
  programs in one attempt only, on the cache of the first phase, so no `(c - 1)` enters.
* `c * εd`: for each of the `c` attempts, the rest of the game holds an entry of that attempt
  if it is discarded. The factor is `c` and not `c - 1`: when the loop runs out, all `c`
  attempts are discarded. `εd` is the hypothesis `DiscardGuess`: a fixed cache within the budget
  `q₁ + fsFootprint + q₃` holds a new input of the tree of the attempt or one of its transcript
  inputs. `discardGuess_of_root` gives `εd = ν + (q₁ τ + n + q₃ τ) * (n * ρ)`, where `ν` bounds
  a hit at a new input of the tree (`TreeGuess`), `ρ` bounds a guess of the root, and every
  transcript input determines the root. The leaves of a discarded attempt are in the second
  term, not here.

## The proof

`stop_forget_twoPhase_eventClose` compares the loop on real views, failed or not, with the loop of
`fsForgetSim` on what is simulated of the same views, for a fixed tuple of views. Its induction over
the attempts (`expect_stopEnd_le`, `expect_forgetEnd_le`) keeps the entries of the discarded
attempts so far as a hidden part of the cache of the first game. Since the forgetting game does not
depend on a discarded attempt, the probability that its final cache holds an entry of that attempt
is an average over the tree of the attempt for a fixed cache, which `DiscardGuess` bounds
(`discard_hit_expect_le`). `forget_mixture_eventClose` averages over the views.

The comparison is stated for an attempt that stops programming after any number `s` of rounds
when its view fails (`fsStopSim`, `fsJunk`). `FiatShamirHalt.lean` uses this general form.

## What is not covered

* Two commitments in one attempt.
* A test that reads the root or the salts, proofs of work, and the search for a nonce.
* One proof is published. The oracle is classical.
* `εint` and `p` are inputs from the interactive layer and the completeness analysis.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open MeasureTheory
open scoped ENNReal

universe uι ud

/-! ## The loop, one attempt at a time -/

section Loop

variable {ι : Type uι} {spec : OracleSpec.{uι, ud, 0} ι} {Out β : Type}

/-- The loop with one more attempt, followed by `k`: run the first attempt, and continue with `k`
on its output if it passes, and with the rest of the loop if not. -/
theorem retryLoop_succ_bind (ok : Out → Bool) (c : ℕ) (A : Fin (c + 1) → ProgComp spec Out)
    (k : Option Out → ProgComp spec β) :
    retryLoop ok (c + 1) A >>= k =
      A 0 >>= fun o => if ok o then k (some o) else retryLoop ok c (fun j => A j.succ) >>= k := by
  rw [retryLoop, ProgComp.bind_assoc]
  refine congrArg _ (funext fun o => ?_)
  cases ok o <;> rfl

/-- The indicator of an event with the value `a` is at most `a`. -/
theorem indicator_const_le {α : Type*} (S : Set α) (a : ℝ≥0∞) (x : α) :
    S.indicator (fun _ => a) x ≤ a := by
  by_cases h : x ∈ S <;> simp [h]

/-- A chain has one input for each block. -/
theorem length_chainInputs {T B : Type*} (next : List B → T) (bs tail : List B) :
    (chainInputs next bs tail).length = tail.length := by
  induction tail generalizing bs with
  | nil => rfl
  | cons b tail ih => rw [chainInputs, List.length_cons, List.length_cons, ih]

variable [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)]

/-- A lifted computation within a budget adds at most that many entries, and never fails. -/
theorem lift_count_le {A : MultiOracleComp spec β} {q : ι → ℕ} (hq : A.QueryBound q)
    {L L' : spec.Log} {b : β} (h : some (b, L') ∈ ((ProgComp.lift A).run L).support) (j : ι) :
    L'.count j ≤ L.count j + q j := by
  rw [ProgComp.run_lift] at h
  obtain ⟨y, hy, hyeq⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  obtain rfl : y = (b, L') := Option.some.inj hyeq
  obtain ⟨new, rfl, hnew⟩ := exists_append_of_mem_support hq hy
  rw [count_append]
  have := hnew j
  omega

end Loop

section Forget

variable {ι : Type uι} {spec : OracleSpec.{uι, ud, 0} ι} {τ ℓ : ι}
  {Salt Row V Tr R Out : Type} {m : ℕ} {F : FSFormat spec τ ℓ Salt Row V Tr R Out m} {Ω : Type}

/-- What is simulated of a view: the view if it passes the public test, and `none` if it
fails. -/
def forgetView (good : V → Bool) (v : V) : Option V :=
  if good v then some v else none

variable [Fintype Salt] [Nonempty Salt] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)]

variable (F) in
/-- One attempt of the simulator that knows of a failed attempt only that it failed. On a view
it programs and opens as `fsSim` does. On `none` it does nothing: no entry is left in the cache.
It takes no witness and does not read the public test. -/
def fsForgetSim : Option V → ProgComp spec (Option (LeafOut spec ℓ Salt (Tr × V) m))
  | some v => fsTrySim F (fun _ => true) v
  | none => .pure none

variable (F) in
/-- What a discarded attempt with delayed leaves and programmed challenges leaves in the cache: it
draws the leaf digests, hashes the tree, and programs the first `s` transcript inputs of the view
`v`. `s` is the number of rounds that the attempt ran before it stopped. -/
def fsJunk (s : ℕ) (v : V) : ProgComp spec Unit :=
  .draw (Fin m → spec.range ℓ) fun d => ProgComp.lift (F.tree d) >>= fun tr =>
    ProgComp.programAll (tapeEntries τ ((F.inputs (F.root tr) v).take s) ((F.coins v).take s))
      (.pure ())

variable (F) in
/-- One attempt on a view, for a prover that stops a failed attempt after `s` rounds: `fsTrySim`
on a view that passes, and `fsJunk` with the result `none` on a view that fails. -/
def fsStopSim (good : V → Bool) (s : ℕ) (v : V) :
    ProgComp spec (Option (LeafOut spec ℓ Salt (Tr × V) m)) :=
  if good v then fsTrySim F good v else fsJunk F s v >>= fun _ => .pure none

variable (F) in
/-- The attempt of the simulator on a view that passes, with its proof as the result: draw the
digests, hash the tree, program the transcript inputs, and open. -/
def fsPass (v : V) : ProgComp spec (LeafOut spec ℓ Salt (Tr × V) m) :=
  .draw (Fin m → spec.range ℓ) fun d => ProgComp.lift (F.tree d) >>= fun tr =>
    ProgComp.programAll (tapeEntries τ (F.inputs (F.root tr) v) (F.coins v))
      (delayedOpen F.enc d (F.opened v) (F.openedRow v) >>= fun salts =>
        .pure (d, F.opened v, (tr, v), salts))

variable (F) in
/-- On a view that passes the test, `fsTrySim` is `fsPass` with the proof wrapped in `some`. -/
theorem fsTrySim_eq_pass (good : V → Bool) (v : V) (hv : good v = true) :
    fsTrySim F good v = fsPass F v >>= fun z => ProgComp.pure (some z) := by
  rw [fsTrySim]
  simp only [tryTail, hv, ↓reduceIte]
  change _ = ProgComp.draw (Fin m → spec.range ℓ) fun d => (ProgComp.lift (F.tree d) >>= _) >>= _
  refine congrArg _ (funext fun d => ?_)
  rw [ProgComp.bind_assoc]
  refine congrArg _ (funext fun tr => ?_)
  rw [ProgComp.programAll_bind, ProgComp.bind_assoc]
  rfl

variable {β : Type}

variable (F) in
/-- The end of the game on views of a stopping prover, from a cache: the loop over `fsStopSim`
and then the last phase `K` of the observer. -/
def stopEnd (good : V → Bool)
    (K : Option (Option (LeafOut spec ℓ Salt (Tr × V) m)) → MultiOracleComp spec β) (c : ℕ)
    (ss : Fin c → ℕ) (vs : Fin c → V) : ProgComp spec β :=
  retryLoop Option.isSome c (fun k => fsStopSim F good (ss k) (vs k)) >>= fun r =>
    ProgComp.lift (K r)

variable (F) in
/-- The end of the game of the simulator that forgets failed views, from a cache: the loop over
`fsForgetSim` and then the last phase `K` of the observer. -/
def forgetEnd (K : Option (Option (LeafOut spec ℓ Salt (Tr × V) m)) → MultiOracleComp spec β)
    (c : ℕ) (os : Fin c → Option V) : ProgComp spec β :=
  retryLoop Option.isSome c (fun k => fsForgetSim F (os k)) >>= fun r => ProgComp.lift (K r)

variable (F) in
/-- The end of either game after a view that passes: the simulator's attempt on it, and the last
phase on its proof. The later attempts do not run. -/
def passEnd (K : Option (Option (LeafOut spec ℓ Salt (Tr × V) m)) → MultiOracleComp spec β)
    (v : V) : ProgComp spec β :=
  fsPass F v >>= fun z => ProgComp.lift (K (some (some z)))

/-- A view that passes ends the game on the views of a stopping prover. -/
theorem stopEnd_succ_pass (good : V → Bool)
    (K : Option (Option (LeafOut spec ℓ Salt (Tr × V) m)) → MultiOracleComp spec β) {c : ℕ}
    (ss : Fin (c + 1) → ℕ) (vs : Fin (c + 1) → V) (hv : good (vs 0) = true) :
    stopEnd F good K (c + 1) ss vs = passEnd F K (vs 0) := by
  have h : fsStopSim F good (ss 0) (vs 0) =
      fsPass F (vs 0) >>= fun z => ProgComp.pure (some z) := by
    rw [fsStopSim]
    simp only [hv, ↓reduceIte]
    exact fsTrySim_eq_pass F good _ hv
  rw [stopEnd, retryLoop_succ_bind, h, ProgComp.bind_assoc]
  rfl

/-- A view that fails leaves `fsJunk` in the cache, and the game goes on to the next attempt. -/
theorem stopEnd_succ_fail (good : V → Bool)
    (K : Option (Option (LeafOut spec ℓ Salt (Tr × V) m)) → MultiOracleComp spec β) {c : ℕ}
    (ss : Fin (c + 1) → ℕ) (vs : Fin (c + 1) → V) (hv : good (vs 0) = false) :
    stopEnd F good K (c + 1) ss vs =
      fsJunk F (ss 0) (vs 0) >>= fun _ =>
        stopEnd F good K c (fun k => ss k.succ) fun k => vs k.succ := by
  have h : fsStopSim F good (ss 0) (vs 0) =
      fsJunk F (ss 0) (vs 0) >>= fun _ => ProgComp.pure none := by
    rw [fsStopSim]
    simp only [hv, Bool.false_eq_true, ↓reduceIte]
  rw [stopEnd, retryLoop_succ_bind, h, ProgComp.bind_assoc]
  rfl

/-- A simulated view ends the game of the forgetting simulator. -/
theorem forgetEnd_succ_some
    (K : Option (Option (LeafOut spec ℓ Salt (Tr × V) m)) → MultiOracleComp spec β) {c : ℕ}
    (os : Fin (c + 1) → Option V) {v : V} (h : os 0 = some v) :
    forgetEnd F K (c + 1) os = passEnd F K v := by
  rw [forgetEnd, retryLoop_succ_bind, h]
  change (fsTrySim F (fun _ => true) v >>= _) = _
  rw [fsTrySim_eq_pass F _ v rfl, ProgComp.bind_assoc]
  rfl

/-- A failure leaves nothing, and the game of the forgetting simulator goes on. -/
theorem forgetEnd_succ_none
    (K : Option (Option (LeafOut spec ℓ Salt (Tr × V) m)) → MultiOracleComp spec β) {c : ℕ}
    (os : Fin (c + 1) → Option V) (h : os 0 = none) :
    forgetEnd F K (c + 1) os = forgetEnd F K c fun k => os k.succ := by
  rw [forgetEnd, retryLoop_succ_bind, h]
  rfl

variable [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)]

omit [Fintype Salt] [Nonempty Salt] in
/-- `fsJunk` followed by `f`, on a cache: draw the digests, hash the tree, install the first `s`
challenge blocks or fail, and continue. -/
theorem run_fsJunk_bind {α : Type} (s : ℕ) (v : V) (f : Unit → ProgComp spec α) (L : spec.Log) :
    (fsJunk F s v >>= f).run L =
      ((uniform (Fin m → spec.range ℓ)).bind fun d => (F.tree d).runRandom L).bind fun z =>
        (ProgComp.installAll
          (tapeEntries τ ((F.inputs (F.root z.1) v).take s) ((F.coins v).take s)) z.2).elim
          (PMF.pure none) fun L₂ => (f ()).run L₂ := by
  change ProgComp.run (.draw (Fin m → spec.range ℓ) fun d =>
    (ProgComp.lift (F.tree d) >>= _) >>= f) L = _
  rw [ProgComp.run, PMF.bind_bind]
  refine congrArg _ (funext fun d => ?_)
  rw [ProgComp.bind_assoc, ProgComp.run_lift_bind]
  refine congrArg _ (funext fun z => ?_)
  rw [ProgComp.programAll_bind, ProgComp.run_programAll]
  cases ProgComp.installAll
    (tapeEntries τ ((F.inputs (F.root z.1) v).take s) ((F.coins v).take s)) z.2 <;> rfl

/-! ## What a discarded attempt hides -/

variable (F) in
/-- The caches that hold an input of a discarded attempt, for the tree `z.1` that the attempt
hashed from the cache `L` to the cache `z.2`: a new input of the tree, or one of the first `s`
transcript inputs of the view `v`. -/
def discardHit (s : ℕ) (v : V) (L : spec.Log) (z : Tr × spec.Log) : Set spec.Log :=
  {K | (∃ x ∈ z.2.keys, x ∉ L.keys ∧ x ∈ K.keys) ∨
    ∃ t ∈ (F.inputs (F.root z.1) v).take s, (⟨τ, t⟩ : spec.Query) ∈ K.keys}

variable (F) in
/-- The inputs of a discarded attempt are hard to find. Let a discarded attempt with the view
`v` hash its tree over fresh leaf digests on a cache `L` within the budget `qL`. Then a fixed
cache `K` within the budget `qK` holds a new input of that tree, or one of the first `s`
transcript inputs of `v` for its root, with probability at most `ε`. `discardGuess_of_root`
derives it. -/
def DiscardGuess (s : ℕ) (v : V) (qL qK : ι → ℕ) (ε : ℝ≥0∞) : Prop :=
  ∀ L K : spec.Log, (∀ j, L.count j ≤ qL j) → (∀ j, K.count j ≤ qK j) →
    ((uniform (Fin m → spec.range ℓ)).bind fun d => (F.tree d).runRandom L).toOuterMeasure
      {z | K ∈ discardHit F s v L z} ≤ ε

omit [Fintype Salt] [Nonempty Salt] in
/-- The entries of a discarded attempt. After the tree and the first `s` challenge blocks are
in, the cache is the old cache `l` with new entries `hk` in front. Their inputs were not in `l`,
a cache that holds one of them is in `discardHit`, and they are at most `fsFootprint` many. -/
theorem discard_entries {qT : ι → ℕ} (hT : ∀ d, (F.tree d).QueryBound qT) {n s : ℕ} {v : V}
    (hlen : (F.coins v).length ≤ n) {l : spec.Log} {d : Fin m → spec.range ℓ}
    {z : Tr × spec.Log} (hz : z ∈ ((F.tree d).runRandom l).support) {l₂ : spec.Log}
    (h₂ : ProgComp.installAll
      (tapeEntries τ ((F.inputs (F.root z.1) v).take s) ((F.coins v).take s)) z.2 = some l₂) :
    ∃ hk : spec.Log, l₂ = hk ++ l ∧ (∀ x ∈ hk.keys, x ∉ l.keys) ∧
      (∀ K : spec.Log, ¬Unasked hk K → K ∈ discardHit F s v l z) ∧
      ∀ j, l₂.count j ≤ l.count j + fsFootprint qT τ ℓ m n j := by
  obtain ⟨tr, l₁⟩ := z
  dsimp only at h₂ hz ⊢
  obtain ⟨new, rfl, hcount⟩ := exists_append_of_mem_support (hT d) hz
  have hfresh := fresh_of_mem_support hz
  obtain ⟨-, hfr, rfl⟩ := ProgComp.fresh_of_installAll h₂
  refine ⟨(tapeEntries τ ((F.inputs (F.root tr) v).take s) ((F.coins v).take s)).reverse ++ new,
    (List.append_assoc _ _ _).symm, fun x hx => ?_, fun K hK => ?_, fun j => ?_⟩
  · rw [List.keys_append] at hx
    rcases List.mem_append.mp hx with hx | hx
    · have hx' : x ∈ (tapeEntries τ ((F.inputs (F.root tr) v).take s)
          ((F.coins v).take s)).keys := by simpa [List.keys] using hx
      exact fun hmem => hfr x hx' (by simp [hmem])
    · exact hfresh x hx
  · have hex : ∃ x ∈ ((tapeEntries τ ((F.inputs (F.root tr) v).take s)
        ((F.coins v).take s)).reverse ++ new).keys, x ∈ K.keys := by
      by_contra hne
      exact hK fun x hx hmem => hne ⟨x, hx, hmem⟩
    obtain ⟨x, hx, hmem⟩ := hex
    rw [List.keys_append] at hx
    rcases List.mem_append.mp hx with hx | hx
    · have hx' : x ∈ (tapeEntries τ ((F.inputs (F.root tr) v).take s)
          ((F.coins v).take s)).keys := by simpa [List.keys] using hx
      obtain ⟨t, ht, rfl⟩ := mem_of_mem_keys_tapeEntries hx'
      exact Or.inr ⟨t, ht, hmem⟩
    · exact Or.inl ⟨x, by simp [hx], hfresh x hx, hmem⟩
  · have h₁ := count_tapeEntries_le ((F.inputs (F.root tr) v).take s) ((F.coins v).take s) j
    have h₃ := hcount j
    have h₄ : ((F.coins v).take s).length ≤ n := by
      rw [List.length_take]
      omega
    rw [count_append, count_append, count_reverse, fsFootprint]
    split_ifs at h₁ ⊢ <;> omega

omit [Fintype Salt] [Nonempty Salt] in
/-- A discarded attempt is rarely found. Average over the tree of a discarded attempt on the
cache `l`. A law `B` of outcomes whose caches are within the budget `qK`, and which does not
depend on that tree, ends in a cache that holds an input of the attempt with probability at most
the `ε` of `DiscardGuess`. -/
theorem discard_hit_expect_le {s : ℕ} {v : V} {qL qK : ι → ℕ} {ε : ℝ≥0∞}
    (hguess : DiscardGuess F s v qL qK ε) {l : spec.Log} (hl : ∀ j, l.count j ≤ qL j)
    (B : PMF (Option (β × spec.Log)))
    (hB : ∀ b r', some (b, r') ∈ B.support → ∀ j, r'.count j ≤ qK j) :
    (expect ((uniform (Fin m → spec.range ℓ)).bind fun d => (F.tree d).runRandom l) fun z =>
      expect B fun o => o.elim 0 fun y =>
        (discardHit F s v l z).indicator (fun _ => 1) y.2) ≤ ε := by
  rw [expect_comm]
  refine (expect_mono fun o ho => ?_).trans_eq (expect_const B ε)
  cases o with
  | none => simp
  | some y =>
    have h := hguess l y.2 hl (hB y.1 y.2 ho)
    rw [← expect_indicator] at h
    exact h

/-! ## The two games from related caches -/

/-- A run on the cache with hidden entries scores at most the run on the cache without them, when
the latter counts a failure and a hidden input in full. -/
theorem expect_run_le_asked (A : ProgComp spec β) {φ : β → ℝ≥0∞} (hφ : ∀ b, φ b ≤ 1)
    {h l r : spec.Log} (hrel : HiddenIn h l r) (hclean : Unasked h r) :
    expect (A.run l) (fun o => o.elim 0 fun y => φ y.1) ≤
      expect (A.run r) fun o => o.elim 1 fun y =>
        φ y.1 + ({r' | ¬Unasked h r'} : Set spec.Log).indicator (fun _ => 1) y.2 := by
  refine expect_run_le_of_hidden (fun o => ?_) (fun a l r _ _ => le_self_add) le_rfl
    (fun a r hr => ?_) A hrel hclean
  · cases o with
    | none => simp
    | some y => exact hφ y.1
  · change 1 ≤ φ a + ({r' | ¬Unasked h r'} : Set spec.Log).indicator (fun _ => 1) r
    rw [Set.indicator_of_mem (show r ∈ {r' | ¬Unasked h r'} from hr)]
    exact le_add_self

/-- A run on the cache without hidden entries, scored only when it ends without a hidden input,
scores at most the run on the cache with them, when the latter counts a failure in full. -/
theorem expect_run_ge_asked (A : ProgComp spec β) (φ : β → ℝ≥0∞) {h l r : spec.Log}
    (hrel : HiddenIn h l r) (hclean : Unasked h r) :
    expect (A.run r) (fun o => o.elim 0 fun y =>
        ({r' | Unasked h r'} : Set spec.Log).indicator (fun _ => φ y.1) y.2) ≤
      expect (A.run l) fun o => o.elim 1 fun y => φ y.1 := by
  refine expect_run_ge_of_hidden (fun a l r _ hr => ?_) rfl (fun a r hr => ?_) A hrel hclean
  · change ({r' | Unasked h r'} : Set spec.Log).indicator (fun _ => φ a) r ≤ φ a
    rw [Set.indicator_of_mem (show r ∈ {r' | Unasked h r'} from hr)]
  · change ({r' | Unasked h r'} : Set spec.Log).indicator (fun _ => φ a) r = 0
    exact Set.indicator_of_notMem (fun hmem => hr hmem) _

/-- The game after a view that passes adds at most the entries of one attempt and of the last
phase. -/
theorem passEnd_count_le {qT q₃ : ι → ℕ} (hT : ∀ d, (F.tree d).QueryBound qT)
    {K : Option (Option (LeafOut spec ℓ Salt (Tr × V) m)) → MultiOracleComp spec β}
    (hK : ∀ r, (K r).QueryBound q₃) {n : ℕ} {v : V} (hlen : (F.coins v).length ≤ n)
    {L L' : spec.Log} {b : β} (h : some (b, L') ∈ ((passEnd F K v).run L).support) (j : ι) :
    L'.count j ≤ L.count j + fsFootprint qT τ ℓ m n j + q₃ j := by
  obtain ⟨z, L₁, h₁, h₂⟩ := ProgComp.mem_support_run_bind h
  have h₁' : some (some z, L₁) ∈ ((fsTrySim F (fun _ => true) v).run L).support := by
    rw [fsTrySim_eq_pass F _ v rfl, ProgComp.run_bind]
    exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨_, h₁, (PMF.mem_support_pure_iff _ _).mpr rfl⟩
  have hc₁ := fsTrySim_count_le hT _ v h₁' j
  have hc₂ := lift_count_le (hK _) h₂ j
  rw [fsFootprint]
  split_ifs at hc₁ ⊢ <;> omega

/-- The game of the forgetting simulator adds at most the entries of one attempt and of the last
phase, whatever the number of attempts: a failure leaves nothing. -/
theorem forgetEnd_count_le {qT q₃ : ι → ℕ} (hT : ∀ d, (F.tree d).QueryBound qT)
    {K : Option (Option (LeafOut spec ℓ Salt (Tr × V) m)) → MultiOracleComp spec β}
    (hK : ∀ r, (K r).QueryBound q₃) {n : ℕ} :
    ∀ (c : ℕ) (os : Fin c → Option V), (∀ k v, os k = some v → (F.coins v).length ≤ n) →
      ∀ {L L' : spec.Log} {b : β}, some (b, L') ∈ ((forgetEnd F K c os).run L).support →
        ∀ j, L'.count j ≤ L.count j + fsFootprint qT τ ℓ m n j + q₃ j
  | 0, _, _, L, L', b, h, j => by
    have := lift_count_le (hK none) (show some (b, L') ∈
      ((ProgComp.lift (K none)).run L).support from h) j
    omega
  | c + 1, os, hlen, L, L', b, h, j => by
    cases h0 : os 0 with
    | none =>
      rw [forgetEnd_succ_none K os h0] at h
      exact forgetEnd_count_le hT hK c _ (fun k v hk => hlen k.succ v hk) h j
    | some v =>
      rw [forgetEnd_succ_some K os h0] at h
      exact passEnd_count_le hT hK (hlen 0 v h0) h j

/-- The views game is below the forgetting game, from related caches. Let `l` be the cache
`r` with hidden entries `h`. A score `φ ≤ 1` of the result of `stopEnd` on `l`, with a failure
counted as `0`, is at most the same score of `forgetEnd` on `r`, with a failure and a final cache
that holds a hidden input counted in full, plus `ε` for each attempt.

By induction on the attempts. A view that passes runs one computation in both games
(`expect_run_le_asked`). A view that fails adds the entries of `fsJunk` to the hidden ones, and
the forgetting game, which does not depend on them, ends in a cache that holds one with
probability at most `ε` (`discard_hit_expect_le`). -/
theorem expect_stopEnd_le (good : V → Bool)
    {K : Option (Option (LeafOut spec ℓ Salt (Tr × V) m)) → MultiOracleComp spec β}
    {qT q₃ : ι → ℕ} (hT : ∀ d, (F.tree d).QueryBound qT) (hK : ∀ r, (K r).QueryBound q₃) {n : ℕ}
    {qL qK : ι → ℕ} {ε : ℝ≥0∞} {φ : β → ℝ≥0∞} (hφ : ∀ b, φ b ≤ 1) :
    ∀ (c : ℕ) (ss : Fin c → ℕ) (vs : Fin c → V), (∀ k, (F.coins (vs k)).length ≤ n) →
      (∀ k, DiscardGuess F (ss k) (vs k) qL qK ε) →
      ∀ h l r : spec.Log, HiddenIn h l r → Unasked h r →
        (∀ j, l.count j + c * fsFootprint qT τ ℓ m n j ≤ qL j + fsFootprint qT τ ℓ m n j) →
        (∀ j, r.count j + fsFootprint qT τ ℓ m n j + q₃ j ≤ qK j) →
        expect ((stopEnd F good K c ss vs).run l) (fun o => o.elim 0 fun y => φ y.1) ≤
          expect ((forgetEnd F K c fun k => forgetView good (vs k)).run r)
            (fun o => o.elim 1 fun y =>
              φ y.1 + ({r' | ¬Unasked h r'} : Set spec.Log).indicator (fun _ => 1) y.2) + c * ε
  | 0, ss, vs, _, _, h, l, r, hrel, hclean, _, _ => by
    rw [Nat.cast_zero, zero_mul, add_zero]
    exact expect_run_le_asked _ hφ hrel hclean
  | c + 1, ss, vs, hlen, hguess, h, l, r, hrel, hclean, hl, hr => by
    cases hv : good (vs 0) with
    | true =>
      rw [stopEnd_succ_pass good K ss vs hv,
        forgetEnd_succ_some K _
          (show forgetView good (vs 0) = some (vs 0) by simp [forgetView, hv])]
      exact (expect_run_le_asked _ hφ hrel hclean).trans le_self_add
    | false =>
      rw [stopEnd_succ_fail good K ss vs hv,
        forgetEnd_succ_none K _ (show forgetView good (vs 0) = none by simp [forgetView, hv]),
        run_fsJunk_bind, expect_bind]
      have hl0 : ∀ j, l.count j ≤ qL j := fun j => by
        have := hl j
        rw [Nat.succ_mul] at this
        omega
      -- The forgetting game from `r`. It does not depend on the tree of this attempt.
      let B := (forgetEnd F K c fun k => forgetView good (vs k.succ)).run r
      have hBcount : ∀ b r', some (b, r') ∈ B.support → ∀ j, r'.count j ≤ qK j :=
        fun b r' hb j => (forgetEnd_count_le hT hK c _ (fun k v hk => by
          have hk' : forgetView good (vs k.succ) = some v := hk
          rw [forgetView] at hk'
          split at hk'
          · exact Option.some.inj hk' ▸ hlen k.succ
          · cases hk') hb j).trans (hr j)
      refine (expect_mono (g := fun z =>
        (expect B (fun o => o.elim 1 fun y =>
          φ y.1 + ({r' | ¬Unasked h r'} : Set spec.Log).indicator (fun _ => 1) y.2) + c * ε) +
        expect B fun o => o.elim 0 fun y =>
          (discardHit F (ss 0) (vs 0) l z).indicator (fun _ => 1) y.2) fun z hz => ?_).trans ?_
      · obtain ⟨d, -, hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
        cases h₂ : ProgComp.installAll (tapeEntries τ ((F.inputs (F.root z.1) (vs 0)).take (ss 0))
            ((F.coins (vs 0)).take (ss 0))) z.2 with
        | none => simp
        | some l₂ =>
          obtain ⟨hk, rfl, hfresh, hhit, hcount⟩ := discard_entries hT (hlen 0) hz h₂
          have hih := expect_stopEnd_le good hT hK hφ c (fun k => ss k.succ) (fun k => vs k.succ)
            (fun k => hlen k.succ) (fun k => hguess k.succ) (hk ++ h) (hk ++ l) r
            (hrel.append_left hk)
            (unasked_append_iff.mpr ⟨fun x hx hmem => hfresh x hx (hrel.mem_keys hmem), hclean⟩)
            (fun j => by
              have h₁ := hl j
              have h₃ := hcount j
              rw [Nat.succ_mul] at h₁
              omega) hr
          refine hih.trans ?_
          rw [add_right_comm, ← expect_add]
          refine add_le_add (expect_mono fun o _ => ?_) le_rfl
          cases o with
          | none => simp
          | some y =>
            have hind : ({r' | ¬Unasked (hk ++ h) r'} : Set spec.Log).indicator
                (fun _ => (1 : ℝ≥0∞)) y.2 ≤
                ({r' | ¬Unasked h r'} : Set spec.Log).indicator (fun _ => 1) y.2 +
                  (discardHit F (ss 0) (vs 0) l z).indicator (fun _ => 1) y.2 := by
              by_cases hb : Unasked (hk ++ h) y.2
              · rw [Set.indicator_of_notMem (show y.2 ∉ {r' | ¬Unasked (hk ++ h) r'} from
                  fun hmem : ¬Unasked (hk ++ h) y.2 => hmem hb)]
                exact zero_le
              · rcases not_and_or.mp (fun H => hb (unasked_append_iff.mpr H)) with h1 | h2
                · rw [Set.indicator_of_mem (hhit _ h1)]
                  exact (indicator_one_le_one _ _).trans le_add_self
                · rw [Set.indicator_of_mem (show y.2 ∈ {r' | ¬Unasked h r'} from h2)]
                  exact (indicator_one_le_one _ _).trans le_self_add
            exact (add_le_add le_rfl hind).trans_eq (add_assoc _ _ _).symm
      · rw [expect_add, expect_const]
        refine (add_le_add le_rfl (discard_hit_expect_le (hguess 0) hl0 B hBcount)).trans_eq ?_
        rw [Nat.cast_succ, add_mul, one_mul, add_assoc]

/-- The forgetting game is below the views game, from related caches. As
`expect_stopEnd_le`, in the other direction. A score `φ ≤ 1` of the result of `forgetEnd` on `r`,
counted only when the run ends without a failure and without a hidden input, is at most the score
of `stopEnd` on `l` with a failure counted in full, plus `ε` for each attempt. -/
theorem expect_forgetEnd_le (good : V → Bool)
    {K : Option (Option (LeafOut spec ℓ Salt (Tr × V) m)) → MultiOracleComp spec β}
    {qT q₃ : ι → ℕ} (hT : ∀ d, (F.tree d).QueryBound qT) (hK : ∀ r, (K r).QueryBound q₃) {n : ℕ}
    {qL qK : ι → ℕ} {ε : ℝ≥0∞} {φ : β → ℝ≥0∞} (hφ : ∀ b, φ b ≤ 1) :
    ∀ (c : ℕ) (ss : Fin c → ℕ) (vs : Fin c → V), (∀ k, (F.coins (vs k)).length ≤ n) →
      (∀ k, DiscardGuess F (ss k) (vs k) qL qK ε) →
      ∀ h l r : spec.Log, HiddenIn h l r → Unasked h r →
        (∀ j, l.count j + c * fsFootprint qT τ ℓ m n j ≤ qL j + fsFootprint qT τ ℓ m n j) →
        (∀ j, r.count j + fsFootprint qT τ ℓ m n j + q₃ j ≤ qK j) →
        expect ((forgetEnd F K c fun k => forgetView good (vs k)).run r)
            (fun o => o.elim 0 fun y =>
              ({r' | Unasked h r'} : Set spec.Log).indicator (fun _ => φ y.1) y.2) ≤
          expect ((stopEnd F good K c ss vs).run l) (fun o => o.elim 1 fun y => φ y.1) + c * ε
  | 0, ss, vs, _, _, h, l, r, hrel, hclean, _, _ => by
    rw [Nat.cast_zero, zero_mul, add_zero]
    exact expect_run_ge_asked _ φ hrel hclean
  | c + 1, ss, vs, hlen, hguess, h, l, r, hrel, hclean, hl, hr => by
    cases hv : good (vs 0) with
    | true =>
      rw [stopEnd_succ_pass good K ss vs hv,
        forgetEnd_succ_some K _
          (show forgetView good (vs 0) = some (vs 0) by simp [forgetView, hv])]
      exact (expect_run_ge_asked _ φ hrel hclean).trans le_self_add
    | false =>
      rw [stopEnd_succ_fail good K ss vs hv,
        forgetEnd_succ_none K _ (show forgetView good (vs 0) = none by simp [forgetView, hv]),
        run_fsJunk_bind, expect_bind]
      have hl0 : ∀ j, l.count j ≤ qL j := fun j => by
        have := hl j
        rw [Nat.succ_mul] at this
        omega
      let B := (forgetEnd F K c fun k => forgetView good (vs k.succ)).run r
      have hBcount : ∀ b r', some (b, r') ∈ B.support → ∀ j, r'.count j ≤ qK j :=
        fun b r' hb j => (forgetEnd_count_le hT hK c _ (fun k v hk => by
          have hk' : forgetView good (vs k.succ) = some v := hk
          rw [forgetView] at hk'
          split at hk'
          · exact Option.some.inj hk' ▸ hlen k.succ
          · cases hk') hb j).trans (hr j)
      -- The score of the forgetting game is a constant for the tree of this attempt.
      let ν := (uniform (Fin m → spec.range ℓ)).bind fun d => (F.tree d).runRandom l
      let Ψ : Tr × spec.Log → ℝ≥0∞ := fun z =>
        expect ((ProgComp.installAll (tapeEntries τ ((F.inputs (F.root z.1) (vs 0)).take (ss 0))
          ((F.coins (vs 0)).take (ss 0))) z.2).elim (PMF.pure none) fun L₂ =>
            (stopEnd F good K c (fun k => ss k.succ) fun k => vs k.succ).run L₂)
          fun o => o.elim 1 fun y => φ y.1
      have hscore : ∀ o : Option (β × spec.Log), (o.elim 0 fun y =>
          ({r' | Unasked h r'} : Set spec.Log).indicator (fun _ => φ y.1) y.2) ≤ 1 := by
        intro o
        cases o with
        | none => simp
        | some y =>
          exact (indicator_const_le _ _ _).trans (hφ y.1)
      calc expect B (fun o => o.elim 0 fun y =>
            ({r' | Unasked h r'} : Set spec.Log).indicator (fun _ => φ y.1) y.2)
          = expect ν fun _ => expect B (fun o => o.elim 0 fun y =>
            ({r' | Unasked h r'} : Set spec.Log).indicator (fun _ => φ y.1) y.2) :=
            (expect_const _ _).symm
        _ ≤ expect ν fun z => (Ψ z + c * ε) + expect B fun o => o.elim 0 fun y =>
            (discardHit F (ss 0) (vs 0) l z).indicator (fun _ => 1) y.2 := by
          refine expect_mono fun z hz => ?_
          obtain ⟨d, -, hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
          cases h₂ : ProgComp.installAll (tapeEntries τ
              ((F.inputs (F.root z.1) (vs 0)).take (ss 0)) ((F.coins (vs 0)).take (ss 0))) z.2 with
          | none =>
            have hΨ : Ψ z = 1 := by simp [Ψ, h₂]
            rw [hΨ, add_assoc]
            exact (expect_le_one fun o _ => hscore o).trans le_self_add
          | some l₂ =>
            obtain ⟨hk, rfl, hfresh, hhit, hcount⟩ := discard_entries hT (hlen 0) hz h₂
            have hih := expect_forgetEnd_le good hT hK hφ c (fun k => ss k.succ)
              (fun k => vs k.succ) (fun k => hlen k.succ) (fun k => hguess k.succ) (hk ++ h)
              (hk ++ l) r (hrel.append_left hk)
              (unasked_append_iff.mpr ⟨fun x hx hmem => hfresh x hx (hrel.mem_keys hmem), hclean⟩)
              (fun j => by
                have h₁ := hl j
                have h₃ := hcount j
                rw [Nat.succ_mul] at h₁
                omega) hr
            have hΨ : Ψ z = expect ((stopEnd F good K c (fun k => ss k.succ)
                fun k => vs k.succ).run (hk ++ l)) fun o => o.elim 1 fun y => φ y.1 := by
              simp [Ψ, h₂]
            rw [hΨ]
            refine le_trans ?_ (add_le_add hih le_rfl)
            rw [← expect_add]
            refine expect_mono fun o _ => ?_
            cases o with
            | none => simp
            | some y =>
              change ({r' | Unasked h r'} : Set spec.Log).indicator (fun _ => φ y.1) y.2 ≤
                ({r' | Unasked (hk ++ h) r'} : Set spec.Log).indicator (fun _ => φ y.1) y.2 +
                  (discardHit F (ss 0) (vs 0) l z).indicator (fun _ => 1) y.2
              by_cases hb : Unasked h y.2
              · by_cases hb' : Unasked hk y.2
                · rw [Set.indicator_of_mem (show y.2 ∈ {r' | Unasked h r'} from hb),
                    Set.indicator_of_mem (show y.2 ∈ {r' | Unasked (hk ++ h) r'} from
                      unasked_append_iff.mpr ⟨hb', hb⟩)]
                  exact le_self_add
                · rw [Set.indicator_of_mem (hhit _ hb')]
                  exact ((indicator_const_le _ _ _).trans (hφ y.1)).trans le_add_self
              · rw [Set.indicator_of_notMem (show y.2 ∉ {r' | Unasked h r'} from hb)]
                exact zero_le
        _ = expect ν Ψ + c * ε + expect ν fun z => expect B fun o => o.elim 0 fun y =>
            (discardHit F (ss 0) (vs 0) l z).indicator (fun _ => 1) y.2 := by
          rw [expect_add, expect_add, expect_const]
        _ ≤ expect ν Ψ + c * ε + ε :=
          add_le_add le_rfl (discard_hit_expect_le (hguess 0) hl0 B hBcount)
        _ = expect ν Ψ + (c + 1 : ℕ) * ε := by
          rw [Nat.cast_succ, add_mul, one_mul, add_assoc]

/-! ## The two games on one tuple of views -/

omit [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)] [Fintype Salt] [Nonempty Salt] in
/-- The probability of an event of the result of a run, as an expectation over the run with its
cache. -/
theorem toOuterMeasure_map_fst (p : PMF (Option (β × spec.Log))) (T : Set (Option β)) :
    (p.map (Option.map Prod.fst)).toOuterMeasure T =
      expect p fun o => T.indicator (fun _ => 1) (o.map Prod.fst) := by
  rw [← expect_indicator, expect_map]

/-- The two games from one cache. On a cache within the budget `q₁`, the result of the game
on views of a stopping prover and the result of the forgetting game are within the probability
that either fails, plus `c * ε`. `ε` is the `DiscardGuess` of every view, for the cache of the
last attempt of the first game and the final cache of the second. -/
theorem stopEnd_forgetEnd_eventClose (good : V → Bool)
    {K : Option (Option (LeafOut spec ℓ Salt (Tr × V) m)) → MultiOracleComp spec β}
    {qT q₁ q₃ : ι → ℕ} (hT : ∀ d, (F.tree d).QueryBound qT) (hK : ∀ r, (K r).QueryBound q₃)
    {n c : ℕ} {ε : ℝ≥0∞} (ss : Fin c → ℕ) (vs : Fin c → V)
    (hlen : ∀ k, (F.coins (vs k)).length ≤ n)
    (hguess : ∀ k, DiscardGuess F (ss k) (vs k) (retryBudget qT τ ℓ m n c q₁)
      (fun j => q₁ j + fsFootprint qT τ ℓ m n j + q₃ j) ε)
    {L : spec.Log} (hL : ∀ j, L.count j ≤ q₁ j) :
    EventClose (((stopEnd F good K c ss vs).run L).map (Option.map Prod.fst))
      (((forgetEnd F K c fun k => forgetView good (vs k)).run L).map (Option.map Prod.fst))
      ((((stopEnd F good K c ss vs).run L).map (Option.map Prod.fst)).toOuterMeasure {none} +
        (((forgetEnd F K c fun k => forgetView good (vs k)).run L).map
          (Option.map Prod.fst)).toOuterMeasure {none} + c * ε) := by
  have hrel : HiddenIn ([] : spec.Log) L L := hiddenIn_append [] L
  have hclean : Unasked ([] : spec.Log) L := unasked_nil L
  have hl : ∀ j, L.count j + c * fsFootprint qT τ ℓ m n j ≤
      retryBudget qT τ ℓ m n c q₁ j + fsFootprint qT τ ℓ m n j := fun j => by
    have := hL j
    rw [retryBudget]
    cases c with
    | zero => omega
    | succ c =>
      rw [Nat.succ_mul, Nat.add_sub_cancel]
      omega
  have hr : ∀ j, L.count j + fsFootprint qT τ ℓ m n j + q₃ j ≤
      q₁ j + fsFootprint qT τ ℓ m n j + q₃ j := fun j => by
    have := hL j
    omega
  intro T
  let φ : β → ℝ≥0∞ := fun b => T.indicator (fun _ => 1) (some b)
  have hφ : ∀ b, φ b ≤ 1 := fun b => indicator_one_le_one _ _
  have up := expect_stopEnd_le good hT hK hφ c ss vs hlen hguess [] L L hrel hclean hl hr
  have lo := expect_forgetEnd_le good hT hK hφ c ss vs hlen hguess [] L L hrel hclean hl hr
  have hnil : ∀ r' : spec.Log, r' ∉ ({r' | ¬Unasked ([] : spec.Log) r'} : Set spec.Log) :=
    fun r' (hmem : ¬Unasked ([] : spec.Log) r') => hmem (unasked_nil r')
  -- The scores of the two lemmas against the indicators of `T` and of a failure.
  have h1 : ∀ o : Option (β × spec.Log), T.indicator (fun _ => (1 : ℝ≥0∞)) (o.map Prod.fst) ≤
      (o.elim 0 fun y => φ y.1) +
        ({none} : Set (Option β)).indicator (fun _ => 1) (o.map Prod.fst) := by
    rintro (_ | y)
    · exact (indicator_one_le_one _ _).trans (by simp)
    · exact le_self_add
  have h2 : ∀ o : Option (β × spec.Log), (o.elim 1 fun y => φ y.1 +
      ({r' | ¬Unasked ([] : spec.Log) r'} : Set spec.Log).indicator (fun _ => 1) y.2) ≤
      T.indicator (fun _ => (1 : ℝ≥0∞)) (o.map Prod.fst) +
        ({none} : Set (Option β)).indicator (fun _ => 1) (o.map Prod.fst) := by
    rintro (_ | y)
    · refine le_trans ?_ le_add_self
      simp
    · change φ y.1 + _ ≤ _
      rw [Set.indicator_of_notMem (hnil y.2), add_zero]
      exact le_self_add
  have h3 : ∀ o : Option (β × spec.Log), T.indicator (fun _ => (1 : ℝ≥0∞)) (o.map Prod.fst) ≤
      (o.elim 0 fun y => ({r' | Unasked ([] : spec.Log) r'} : Set spec.Log).indicator
        (fun _ => φ y.1) y.2) +
        ({none} : Set (Option β)).indicator (fun _ => 1) (o.map Prod.fst) := by
    rintro (_ | y)
    · exact (indicator_one_le_one _ _).trans (by simp)
    · change _ ≤ ({r' | Unasked ([] : spec.Log) r'} : Set spec.Log).indicator
        (fun _ => φ y.1) y.2 + _
      rw [Set.indicator_of_mem (show y.2 ∈ {r' | Unasked ([] : spec.Log) r'} from unasked_nil _)]
      exact le_self_add
  have h4 : ∀ o : Option (β × spec.Log), (o.elim 1 fun y => φ y.1) ≤
      T.indicator (fun _ => (1 : ℝ≥0∞)) (o.map Prod.fst) +
        ({none} : Set (Option β)).indicator (fun _ => 1) (o.map Prod.fst) := by
    rintro (_ | y)
    · refine le_trans ?_ le_add_self
      simp
    · exact le_self_add
  simp only [toOuterMeasure_map_fst]
  constructor
  · calc _ ≤ _ := expect_mono fun o _ => h1 o
      _ = _ := expect_add _ _ _
      _ ≤ _ := add_le_add up le_rfl
      _ ≤ _ := add_le_add (add_le_add (expect_mono fun o _ => h2 o) le_rfl) le_rfl
      _ = _ := by
        rw [expect_add]
        ring
  · calc _ ≤ _ := expect_mono fun o _ => h3 o
      _ = _ := expect_add _ _ _
      _ ≤ _ := add_le_add lo le_rfl
      _ ≤ _ := add_le_add (add_le_add (expect_mono fun o _ => h4 o) le_rfl) le_rfl
      _ = _ := by
        rw [expect_add]
        ring

variable {Aux : Type}

/-- **The two games on one tuple of views.** In the two-phase experiment, the loop over
`fsStopSim` on the views `vs` and the loop over `fsForgetSim` on what is simulated of them are
within the probability that either game fails, plus `c * ε`. The failure terms are not estimated
here. -/
theorem stop_forget_twoPhase_eventClose (good : V → Bool) {qT q₁ q₃ : ι → ℕ}
    (hT : ∀ d, (F.tree d).QueryBound qT) {n c : ℕ} {ε : ℝ≥0∞} {pre : MultiOracleComp spec Aux}
    {post : Option (Option (LeafOut spec ℓ Salt (Tr × V) m)) → Aux → MultiOracleComp spec β}
    (hpre : pre.QueryBound q₁) (hpost : ∀ r aux, (post r aux).QueryBound q₃) (ss : Fin c → ℕ)
    (vs : Fin c → V) (hlen : ∀ k, (F.coins (vs k)).length ≤ n)
    (hguess : ∀ k, DiscardGuess F (ss k) (vs k) (retryBudget qT τ ℓ m n c q₁)
      (fun j => q₁ j + fsFootprint qT τ ℓ m n j + q₃ j) ε) :
    EventClose
      (twoPhase pre (retryLoop Option.isSome c fun k => fsStopSim F good (ss k) (vs k)) post)
      (twoPhase pre (retryLoop Option.isSome c fun k => fsForgetSim F (forgetView good (vs k)))
        post)
      ((twoPhase pre (retryLoop Option.isSome c fun k => fsStopSim F good (ss k) (vs k))
          post).toOuterMeasure {none} +
        (twoPhase pre (retryLoop Option.isSome c fun k => fsForgetSim F (forgetView good (vs k)))
          post).toOuterMeasure {none} + c * ε) := by
  have h := eventClose_bind (pre.runRandom []) (fun y =>
    (((stopEnd F good (fun r => post r y.1) c ss vs).run y.2).map
        (Option.map Prod.fst)).toOuterMeasure {none} +
      (((forgetEnd F (fun r => post r y.1) c fun k => forgetView good (vs k)).run y.2).map
        (Option.map Prod.fst)).toOuterMeasure {none} + c * ε)
    (f := fun y => ((stopEnd F good (fun r => post r y.1) c ss vs).run y.2).map
      (Option.map Prod.fst))
    (g := fun y => ((forgetEnd F (fun r => post r y.1) c fun k => forgetView good (vs k)).run
      y.2).map (Option.map Prod.fst))
    fun y hy => by
      obtain ⟨new, hnew, hcount⟩ := exists_append_of_mem_support hpre hy
      exact stopEnd_forgetEnd_eventClose good hT (fun r => hpost r y.1) ss vs hlen hguess
        fun j => by
          rw [hnew, List.append_nil]
          exact hcount j
  simp only [twoPhase_eq_end, PMF.toOuterMeasure_bind_apply]
  refine h.mono (le_of_eq ?_)
  simp only [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rfl

end Forget

/-! ## Independent attempts -/

/-- Each entry of an independent tuple is in the support of its law. -/
theorem mem_support_of_piLaw {α : Type*} : ∀ (c : ℕ) (μ : Fin c → PMF α) (xs : Fin c → α),
    xs ∈ (piLaw c μ).support → ∀ k, xs k ∈ (μ k).support
  | 0, _, _, _, k => k.elim0
  | c + 1, μ, xs, h, k => by
    rw [piLaw] at h
    obtain ⟨a, ha, h⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
    obtain ⟨t, ht, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
    refine Fin.cases ?_ (fun j => ?_) k
    · simpa using ha
    · simpa using mem_support_of_piLaw c _ t ht j

/-- The expectation of a sum over independent draws is the number of draws times the expectation
of one term. -/
theorem expect_piLaw_sum {α : Type} (μ : PMF α) (g : α → ℝ≥0∞) : ∀ c : ℕ,
    expect (piLaw c fun _ => μ) (fun xs => ∑ k, g (xs k)) = c * expect μ g
  | 0 => by simp [piLaw]
  | c + 1 => by
    rw [piLaw, expect_bind]
    simp only [expect_map, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp only [expect_add, expect_const, expect_piLaw_sum μ g c]
    rw [Nat.cast_succ, add_mul, one_mul, add_comm]

section Mixture

variable {ι : Type uι} {spec : OracleSpec.{uι, ud, 0} ι} {τ ℓ : ι}
  {Salt Row V Tr R Out : Type} {m : ℕ} {F : FSFormat spec τ ℓ Salt Row V Tr R Out m} {Ω : Type}
  [Fintype Salt] [Nonempty Salt] [∀ i, Fintype (spec.range i)] [∀ i, Nonempty (spec.range i)]
  [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] {Aux β : Type}

/-- The two games on independent views. Let each attempt draw a view and the number of rounds
after which a failed attempt stops, from one law `ξ`. If every pair that `ξ` can give has at most
`n` coins and the `DiscardGuess` `ε`, the game on these views and the forgetting game on what is
simulated of them are within the probability that either game fails, plus `c * ε`. -/
theorem forget_mixture_eventClose (good : V → Bool) {qT q₁ q₃ : ι → ℕ}
    (hT : ∀ d, (F.tree d).QueryBound qT) {n c : ℕ} {ε : ℝ≥0∞} {pre : MultiOracleComp spec Aux}
    {post : Option (Option (LeafOut spec ℓ Salt (Tr × V) m)) → Aux → MultiOracleComp spec β}
    (hpre : pre.QueryBound q₁) (hpost : ∀ r aux, (post r aux).QueryBound q₃) (ξ : PMF (V × ℕ))
    (hξ : ∀ x ∈ ξ.support, (F.coins x.1).length ≤ n ∧
      DiscardGuess F x.2 x.1 (retryBudget qT τ ℓ m n c q₁)
        (fun j => q₁ j + fsFootprint qT τ ℓ m n j + q₃ j) ε) :
    EventClose
      ((piLaw c fun _ => ξ).bind fun xs =>
        twoPhase pre (retryLoop Option.isSome c fun k => fsStopSim F good (xs k).2 (xs k).1) post)
      ((piLaw c fun _ => ξ.map fun x => forgetView good x.1).bind fun os =>
        twoPhase pre (retryLoop Option.isSome c fun k => fsForgetSim F (os k)) post)
      (((piLaw c fun _ => ξ).bind fun xs =>
          twoPhase pre (retryLoop Option.isSome c fun k => fsStopSim F good (xs k).2 (xs k).1)
            post).toOuterMeasure {none} +
        ((piLaw c fun _ => ξ.map fun x => forgetView good x.1).bind fun os =>
          twoPhase pre (retryLoop Option.isSome c fun k => fsForgetSim F (os k))
            post).toOuterMeasure {none} + c * ε) := by
  have h := eventClose_bind (piLaw c fun _ => ξ) _ fun xs hxs =>
    stop_forget_twoPhase_eventClose good hT hpre hpost (fun k => (xs k).2) (fun k => (xs k).1)
      (fun k => (hξ _ (mem_support_of_piLaw c _ xs hxs k)).1)
      (fun k => (hξ _ (mem_support_of_piLaw c _ xs hxs k)).2)
  rw [← Retry.piLaw_const_map (fun x : V × ℕ => forgetView good x.1), PMF.bind_map]
  refine h.mono (le_of_eq ?_)
  simp only [PMF.toOuterMeasure_bind_apply, mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right,
    PMF.tsum_coe, one_mul]
  rfl

/-- The attempt of the forgetting simulator on what is simulated of a view fails no more often
than `fsSim` on the view. On a view that fails the test it does nothing. -/
theorem fsForgetSim_fail_le (good : V → Bool) (v : V) (L : spec.Log) :
    ((fsForgetSim F (forgetView good v)).run L).toOuterMeasure {none} ≤
      ((fsSim F v).run L).toOuterMeasure {none} := by
  rw [forgetView]
  cases good v with
  | true => exact fsTrySim_fail_le (fun _ => true) v L
  | false =>
    refine le_of_eq_of_le ?_ zero_le
    simp [fsForgetSim, ProgComp.run]

/-- The forgetting loop fails only in an attempt that passes. Its probability of failure on
a cache is at most the sum over the attempts of the probability that the attempt fails on that
same cache. A failed view leaves the cache as it was, and a view that passes ends the loop. -/
theorem forgetLoop_fail_le : ∀ (c : ℕ) (os : Fin c → Option V) (L : spec.Log),
    ((retryLoop Option.isSome c fun k => fsForgetSim F (os k)).run L).toOuterMeasure {none} ≤
      ∑ k, ((fsForgetSim F (os k)).run L).toOuterMeasure {none}
  | 0, _, L => by simp [retryLoop, ProgComp.run]
  | c + 1, os, L => by
    rw [Fin.sum_univ_succ, retryLoop]
    cases h0 : os 0 with
    | none =>
      change ((retryLoop Option.isSome c fun k => fsForgetSim F (os k.succ)).run L).toOuterMeasure
        {none} ≤ _
      exact (forgetLoop_fail_le c _ L).trans le_add_self
    | some v =>
      refine (run_bind_fail_le _ _ L (b := 0) fun o L' ho => ?_).trans ?_
      · have hsome : o.isSome = true := fsTrySim_isSome (fun _ => true) v rfl ho
        simp [hsome, ProgComp.run]
      · rw [add_zero]
        exact le_self_add

omit [Fintype Salt] [Nonempty Salt] in
/-- A hypothesis `InputGuess` for a budget holds for every smaller budget. -/
theorem InputGuess.mono {P : FSProver F Ω} {n : ℕ} {q q' : ι → ℕ} {i : ℕ} {δ : ℝ≥0∞}
    (h : InputGuess P n q' i δ) (hq : ∀ j, q j ≤ q' j) : InputGuess P n q i δ :=
  fun ω L hL t => h ω L (fun j => (hL j).trans (hq j)) t

/-- The forgetting game on interactive views rarely fails. Its loop fails only in the one
attempt that passes, on the cache of the first phase. So the game fails with probability at most
`c * (q₁ τ * ∑ i, δ i + (m * q₁ ℓ + C(m, 2)) / |Salt|)`: for each attempt, a prior hit at a
transcript input or a failed opening (`fsSim_fail_prob_le`). -/
theorem fsForget_views_fail_prob_le (P : FSProver F Ω) (n c : ℕ) (μ : PMF Ω) (good : V → Bool)
    (henc : ∀ row, Function.Injective fun a => F.enc a row) (hτℓ : τ ≠ ℓ) {qT : ι → ℕ}
    (hT : ∀ d, (F.tree d).QueryBound qT) (hTτ : qT τ = 0) (hTℓ : qT ℓ = 0)
    (hnodup : ∀ ω r bs, (F.inputs r (P.view ω bs)).Nodup) {q₁ : ι → ℕ} {δ : Fin n → ℝ≥0∞}
    (hguess : ∀ i : Fin n, InputGuess P n q₁ i (δ i)) {pre : MultiOracleComp spec Aux}
    (hpre : pre.QueryBound q₁)
    (post : Option (Option (LeafOut spec ℓ Salt (Tr × V) m)) → Aux → MultiOracleComp spec β) :
    ((piLaw c fun _ => (interactiveView P n μ).map (forgetView good)).bind fun os =>
        twoPhase pre (retryLoop Option.isSome c fun k => fsForgetSim F (os k))
          post).toOuterMeasure {none} ≤
      c * (q₁ τ * ∑ i, δ i + ((m * q₁ ℓ + m.choose 2 : ℕ) : ℝ≥0∞) / Fintype.card Salt) := by
  rw [← expect_indicator, expect_bind]
  simp only [expect_indicator, twoPhase_none]
  refine (expect_mono fun os _ => expect_mono fun y _ => forgetLoop_fail_le c os y.2).trans ?_
  rw [expect_comm]
  refine (expect_mono fun y hy => ?_).trans_eq (expect_const _ _)
  obtain ⟨new, hnew, hcount⟩ := exists_append_of_mem_support hpre hy
  rw [expect_piLaw_sum _ fun o => ((fsForgetSim F o).run y.2).toOuterMeasure {none}]
  refine mul_le_mul_right ?_ _
  rw [expect_map, interactiveView, expect_bind]
  refine (expect_mono fun ω _ => ?_).trans_eq (expect_const _ _)
  rw [expect_map]
  refine (expect_mono fun bs _ => fsForgetSim_fail_le good _ y.2).trans ?_
  refine fsSim_fail_prob_le P n henc hτℓ hT hTτ hTℓ hnodup hguess ω fun j => ?_
  rw [hnew, List.append_nil]
  exact hcount j

/-! ## The inputs of a discarded attempt are hard to find -/

variable (F) in
/-- The new inputs of a tree over fresh digests are hard to find. Hash a tree over fresh
leaf digests on a cache `L` within the budget `qL`. Then a fixed cache `K` within the budget `qK`
holds an input that the tree added to `L` with probability at most `ν`. For the Merkle tree of
BLAKE2s this is `merkleLevels_treeGuess`. -/
def TreeGuess (qL qK : ι → ℕ) (ν : ℝ≥0∞) : Prop :=
  ∀ L K : spec.Log, (∀ j, L.count j ≤ qL j) → (∀ j, K.count j ≤ qK j) →
    ((uniform (Fin m → spec.range ℓ)).bind fun d => (F.tree d).runRandom L).toOuterMeasure
      {z | ∃ x ∈ z.2.keys, x ∉ L.keys ∧ x ∈ K.keys} ≤ ν

omit [Fintype Salt] [Nonempty Salt] in
/-- **A discarded attempt is hidden by its tree and its root.** Let the new inputs of the tree be
found with probability at most `ν` (`htree`), let the root equal a fixed value with probability
at most `ρ` (`hroot`), and let every transcript input determine the root (`hinj`). Then a fixed
cache holds an input of a discarded attempt of the prover with probability at most
`ν + qK τ * (n * ρ)`, for a run with `n` blocks: each of its transcript entries is counted
against each round. -/
theorem discardGuess_of_root (P : FSProver F Ω) {qL qK : ι → ℕ} {ν ρ : ℝ≥0∞}
    (htree : TreeGuess F qL qK ν)
    (hroot : ∀ L : spec.Log, (∀ j, L.count j ≤ qL j) → ∀ r₀ : R,
      ((uniform (Fin m → spec.range ℓ)).bind fun d => (F.tree d).runRandom L).toOuterMeasure
        {z | F.root z.1 = r₀} ≤ ρ)
    (hinj : ∀ ω bs, Function.Injective fun r => P.next ω r bs) (ω : Ω)
    (bs : List (spec.range τ)) (s : ℕ) :
    DiscardGuess F s (P.view ω bs) qL qK (ν + qK τ * (bs.length * ρ)) := by
  intro L K hL hK
  have hsub : {z : Tr × spec.Log | K ∈ discardHit F s (P.view ω bs) L z} ⊆
      {z | ∃ x ∈ z.2.keys, x ∉ L.keys ∧ x ∈ K.keys} ∪
        {z | ∃ t, (⟨τ, t⟩ : spec.Query) ∈ K.keys ∧
          ∃ i ∈ Finset.range bs.length, P.next ω (F.root z.1) (bs.take i) = t} := by
    rintro z (hz | ⟨t, ht, hmem⟩)
    · exact Or.inl hz
    · refine Or.inr ⟨t, hmem, ?_⟩
      rw [P.inputs_view] at ht
      obtain ⟨i, hi, rfl⟩ := mem_chainInputs (List.mem_of_mem_take ht)
      exact ⟨i, Finset.mem_range.mpr hi, by simp⟩
  -- One fixed input is the input of some round with probability at most `n * ρ`.
  have hone : ∀ t : spec.domain τ,
      ((uniform (Fin m → spec.range ℓ)).bind fun d => (F.tree d).runRandom L).toOuterMeasure
        {z | ∃ i ∈ Finset.range bs.length, P.next ω (F.root z.1) (bs.take i) = t} ≤
      bs.length * ρ := by
    intro t
    have hU : {z : Tr × spec.Log | ∃ i ∈ Finset.range bs.length,
        P.next ω (F.root z.1) (bs.take i) = t} ⊆
        ⋃ i ∈ Finset.range bs.length, {z | P.next ω (F.root z.1) (bs.take i) = t} := by
      rintro z ⟨i, hi, hz⟩
      exact Set.mem_biUnion hi hz
    calc _ ≤ ∑ i ∈ Finset.range bs.length,
          ((uniform (Fin m → spec.range ℓ)).bind fun d =>
            (F.tree d).runRandom L).toOuterMeasure
              {z | P.next ω (F.root z.1) (bs.take i) = t} :=
          (measure_mono hU).trans (measure_biUnion_finset_le _ _)
      _ ≤ ∑ _i ∈ Finset.range bs.length, ρ := by
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases h : ∃ r, P.next ω r (bs.take i) = t
          · obtain ⟨r, rfl⟩ := h
            exact (measure_mono fun z hz => hinj ω _ hz).trans (hroot L hL r)
          · rw [show {z : Tr × spec.Log | P.next ω (F.root z.1) (bs.take i) = t} = ∅ from
              Set.eq_empty_of_forall_notMem fun z hz => h ⟨_, hz⟩]
            simp
      _ = bs.length * ρ := by simp
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add (htree L K hL hK) ?_))
  refine (log_hit_prob_le _ τ (fun (z : Tr × spec.Log) t => ∃ i ∈ Finset.range bs.length,
    P.next ω (F.root z.1) (bs.take i) = t) _ hone K).trans ?_
  gcongr
  exact hK τ

/-! ## The theorem -/

variable (F) in
/-- The simulated game with retries, for a simulator of the views that pass. Each attempt
draws from the law `sim` a simulated view or the fact that the attempt failed. The loop over
`fsForgetSim` stops at the first view. A failure leaves nothing in the cache. The observer gets
the proof, or `none` after `c` failures. -/
noncomputable def fsForgetSimGame (c : ℕ) (sim : PMF (Option V)) (pre : MultiOracleComp spec Aux)
    (post : Option Out → Aux → MultiOracleComp spec β) : PMF (Option β) :=
  (piLaw c fun _ => sim).bind fun os =>
    twoPhase pre (retryLoop Option.isSome c fun k => fsForgetSim F (os k))
      fun r aux => post (r.join.map F.output) aux

end Mixture

end PQZcash.Hinoki.ZK
