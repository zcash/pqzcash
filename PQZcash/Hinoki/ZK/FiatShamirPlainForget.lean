module

public import PQZcash.Hinoki.ZK.FiatShamirPlainRun

@[expose] public section

/-!
# The simulator when the first tree has no salts

`FiatShamirPlainRun.lean` shows that each attempt of the programmed loop runs as `plainAttempt`
on a draw `x = (ω, b, d₁)`: it programs every plain column of the first tree at its digest, in the
order of the columns, and then runs `fsStopSim₃` of `plainFormat F d₁` on the view of the tapes `b`.
A simulator does not know the closed plain columns, so this file forgets them, as junk that the
observer cannot find.

## The simulator

`plainSimAttempt` on a view that passes draws the digests `d₁` of the first tree, programs the
plain columns that the view opens (`plainOpenedEntries`, read from the view), and runs `fsPass₃` of
`plainFormat F d₁`. On a failed attempt it does nothing. `fsPlainSimGame` is the loop of these
attempts on views drawn from `sim`.

## The step

* `RunEquiv`: two computations whose runs have one law once each cache is replaced by the
  answers it holds. The programmed attempt programs every plain column in the order of the columns,
  and the attempt of the forget step programs the closed columns and then the opened ones: these
  are the same entries in another order (`runEquiv_programAll_perm`). A game reads the cache by
  lookups only, so the two loops are one game (`RunEquiv.twoPhase_eq`).
* `plainJunk x`: what an attempt leaves that the simulator does not: the closed plain columns if
  its view passes, and every plain column with `fsJunk₃` if not. `junk_loop_twoPhase_eventClose`
  with `π x = some (v, d₁)` for a view `v` that passes, and `none` for one that fails.
* `plainJunkGuessMix`: the junk is hard to find. For a view that passes this is the guess of a
  closed column given the view (`PlainColumnGuess`): a cache drawn from a law that reads the view
  (and `d₁`, which is independent of the state) holds a closed plain column. For a failed view it is
  `PlainJunkGuess`, on average over the draw: the plain columns and the entries of `fsJunk₃`.

## The result

`fiatShamir_plain_forget_error_bound`: `fsPlainRealGame` and `fsPlainSimGame` are within

`c * εint + Λ + 2 * c * εB + c * ε₁ + c * (εg + εd)`, with
`Λ = (c * m₂ * (q₁ ℓ + q₃ ℓ) + C(c * m₂, 2) + C(c, 2) * m₂ ^ 2 + c * c * m₂ * m₁) / |Salt|`.

`εint` is the interactive simulator, `Λ` hides the salted columns of the second tree, `εB`
(`PlainPassFail`) and `ε₁` (`PlainSimFail`) are failures to program, `εg` (`PlainColumnGuess`) the
guess of a closed plain column of a passing attempt given its view, and `εd` (`PlainJunkGuess`) the
entries of a failed attempt. These four are inputs here; `FiatShamirPlainRoot.lean` derives `εB`,
`ε₁` and `εd` from the freshness of the first root.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open MeasureTheory
open scoped ENNReal

universe uι ud

/-! ## Runs that agree on every lookup -/

section RunEquiv

variable {ι : Type uι} {spec : OracleSpec.{uι, ud, 0} ι} [DecidableEq ι]
  [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)] {α β : Type}

/-- What a computation can read of a cache: the answer at each input, if there is one. -/
abbrev CacheLook (spec : OracleSpec.{uι, ud, 0} ι) : Type _ :=
  (x : spec.Query) → Option (spec.range x.1)

/-- The outcome of a run with its cache replaced by the answers that it holds. -/
def lookView (o : Option (α × spec.Log)) : Option (α × CacheLook spec) :=
  o.map fun y => (y.1, fun x => y.2.dlookup x)

omit [∀ i, Fintype (spec.range i)] [∀ i, Nonempty (spec.range i)] in
/-- A new entry in front of two caches with the same answers gives two caches with the same
answers. -/
theorem dlookup_cons_congr {l r : spec.Log} (h : ∀ x, l.dlookup x = r.dlookup x)
    (e : (x : spec.Query) × spec.range x.1) (x : spec.Query) :
    (e :: l).dlookup x = (e :: r).dlookup x := by
  obtain ⟨y, u⟩ := e
  rcases eq_or_ne x y with rfl | hx
  · rw [List.dlookup_cons_eq, List.dlookup_cons_eq]
  · rw [List.dlookup_cons_ne _ _ hx, List.dlookup_cons_ne _ _ hx, h]

/-- **A run reads its cache by lookups only.** On two caches with the same answers, a
computation has one law of the result and of the answers of the final cache. -/
theorem run_lookView_congr (A : ProgComp spec α) {l r : spec.Log}
    (h : ∀ x, l.dlookup x = r.dlookup x) :
    (A.run l).map lookView = (A.run r).map lookView := by
  induction A generalizing l r with
  | pure a =>
    simp only [ProgComp.run, PMF.pure_map, lookView, Option.map_some, h]
  | query i t k ih =>
    rw [ProgComp.run, ProgComp.run, h ⟨i, t⟩]
    cases r.dlookup (⟨i, t⟩ : spec.Query) with
    | some u => exact ih u h
    | none =>
      dsimp only
      rw [PMF.map_bind, PMF.map_bind]
      exact congrArg _ (funext fun u => ih u (dlookup_cons_congr h _))
  | draw γ k ih =>
    rw [ProgComp.run, ProgComp.run, PMF.map_bind, PMF.map_bind]
    exact congrArg _ (funext fun c => ih c h)
  | program i t u k ih =>
    rw [ProgComp.run, ProgComp.run, h ⟨i, t⟩]
    cases r.dlookup (⟨i, t⟩ : spec.Query) with
    | some _ => rfl
    | none => exact ih (dlookup_cons_congr h _)

/-- Two computations of the challenger run alike up to the order of the cache: on every cache,
their outcomes have one law once each final cache is replaced by the answers it holds. -/
def RunEquiv (A B : ProgComp spec α) : Prop :=
  ∀ L : spec.Log, (A.run L).map lookView = (B.run L).map lookView

/-- A computation runs alike itself. -/
theorem RunEquiv.refl (A : ProgComp spec α) : RunEquiv A A := fun _ => rfl

open Classical in
/-- The continuation `f` after an outcome whose cache is known by its answers only: run `f` on
any cache with these answers. -/
noncomputable def lookCont (f : α → ProgComp spec β) :
    Option (α × CacheLook spec) → PMF (Option (β × CacheLook spec))
  | none => PMF.pure none
  | some (a, φ) =>
    if h : ∃ L : spec.Log, (fun x => L.dlookup x) = φ then ((f a).run h.choose).map lookView
    else PMF.pure none

/-- A computation after another runs on the answers that the first leaves. -/
theorem map_lookView_run_bind (A : ProgComp spec α) (f : α → ProgComp spec β) (L : spec.Log) :
    ((A >>= f).run L).map lookView = ((A.run L).map lookView).bind (lookCont f) := by
  rw [ProgComp.run_bind, PMF.map_bind, PMF.bind_map]
  refine congrArg _ (funext fun o => ?_)
  rcases o with _ | ⟨a, L'⟩
  · simp [lookView, lookCont, PMF.pure_map]
  · have hex : ∃ L'' : spec.Log, (fun x => L''.dlookup x) = fun x => L'.dlookup x := ⟨L', rfl⟩
    simp only [Function.comp_apply, ProgComp.andThen_some, lookView, Option.map_some, lookCont,
      hex, ↓reduceDIte]
    exact run_lookView_congr (f a) fun x => (congrFun hex.choose_spec x).symm

/-- Computations that run alike, followed by continuations that run alike, run alike. -/
theorem RunEquiv.bind {A B : ProgComp spec α} {f g : α → ProgComp spec β} (hA : RunEquiv A B)
    (hf : ∀ a, RunEquiv (f a) (g a)) : RunEquiv (A >>= f) (B >>= g) := by
  intro L
  rw [map_lookView_run_bind, map_lookView_run_bind, hA L]
  refine congrArg _ (funext fun o => ?_)
  rcases o with _ | ⟨a, φ⟩
  · rfl
  · simp only [lookCont]
    split_ifs with h
    · exact hf a _
    · rfl

/-- Loops whose attempts run alike run alike. -/
theorem RunEquiv.retryLoop {Out : Type} (ok : Out → Bool) :
    ∀ (c : ℕ) (A B : Fin c → ProgComp spec Out), (∀ k, RunEquiv (A k) (B k)) →
      RunEquiv (PQZcash.Hinoki.ZK.retryLoop ok c A) (PQZcash.Hinoki.ZK.retryLoop ok c B)
  | 0, _, _, _ => RunEquiv.refl _
  | c + 1, A, B, h => by
    refine (h 0).bind fun o => ?_
    by_cases hok : ok o
    · simp only [hok, ↓reduceIte]
      exact RunEquiv.refl _
    · simp only [hok, Bool.false_eq_true, ↓reduceIte]
      exact RunEquiv.retryLoop ok c _ _ fun k => h k.succ

/-- **The two-phase experiment reads the challenger by lookups only.** Challengers that run alike
give one experiment. -/
theorem RunEquiv.twoPhase_eq {Aux Out : Type} {A B : ProgComp spec Out} (h : RunEquiv A B)
    (pre : MultiOracleComp spec Aux) (post : Out → Aux → MultiOracleComp spec β) :
    twoPhase pre A post = twoPhase pre B post := by
  have hc : RunEquiv (twoPhaseComp pre A post) (twoPhaseComp pre B post) :=
    (RunEquiv.refl _).bind fun _ => h.bind fun _ => RunEquiv.refl _
  have hfst : (Option.map Prod.fst : Option (β × spec.Log) → Option β) =
      Option.map Prod.fst ∘ lookView := by
    funext o
    cases o <;> rfl
  rw [twoPhase, twoPhase, ProgComp.outcome, ProgComp.outcome, hfst, ← PMF.map_comp,
    ← PMF.map_comp, hc []]

omit [∀ i, Fintype (spec.range i)] [∀ i, Nonempty (spec.range i)] in
/-- Installing entries whose inputs are not distinct and new to the cache fails. -/
theorem installAll_eq_none {E L : spec.Log}
    (h : ¬(E.NodupKeys ∧ ∀ x ∈ E.keys, x ∉ L.keys)) : ProgComp.installAll E L = none := by
  cases hI : ProgComp.installAll E L with
  | none => rfl
  | some L' =>
    obtain ⟨h₁, h₂, -⟩ := ProgComp.fresh_of_installAll hI
    exact absurd ⟨h₁, h₂⟩ h

/-- **Programming entries in another order.** Programming a list of entries and programming a
permutation of it run alike: both fail on the same caches, and otherwise they leave caches with
the same answers. -/
theorem runEquiv_programAll_perm {E E' : spec.Log} (hp : E.Perm E') (K : ProgComp spec α) :
    RunEquiv (ProgComp.programAll E K) (ProgComp.programAll E' K) := by
  intro L
  have hk : E.keys.Perm E'.keys := hp.map _
  rw [ProgComp.run_programAll, ProgComp.run_programAll]
  by_cases hc : E.NodupKeys ∧ ∀ x ∈ E.keys, x ∉ L.keys
  · have hc' : E'.NodupKeys ∧ ∀ x ∈ E'.keys, x ∉ L.keys :=
      ⟨(List.perm_nodupKeys hp).mp hc.1, fun x hx => hc.2 x (hk.mem_iff.mpr hx)⟩
    rw [ProgComp.installAll_of_fresh hc.1 hc.2, ProgComp.installAll_of_fresh hc'.1 hc'.2]
    refine run_lookView_congr K fun x => ?_
    rw [List.dlookup_append, List.dlookup_append,
      List.perm_dlookup x ((List.perm_nodupKeys (List.reverse_perm E)).mpr hc.1)
        ((List.reverse_perm E).trans (hp.trans (List.reverse_perm E').symm))]
  · have hc' : ¬(E'.NodupKeys ∧ ∀ x ∈ E'.keys, x ∉ L.keys) := fun h' =>
      hc ⟨(List.perm_nodupKeys hp).mpr h'.1, fun x hx => h'.2 x (hk.mem_iff.mp hx)⟩
    rw [installAll_eq_none hc, installAll_eq_none hc']

omit [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)] in
/-- Programming two lists in turn is programming the one after the other. -/
theorem programAll_append (E E' : spec.Log) (K : ProgComp spec α) :
    ProgComp.programAll (E ++ E') K = ProgComp.programAll E (ProgComp.programAll E' K) := by
  induction E with
  | nil => rfl
  | cons e E ih => exact congrArg (ProgComp.program e.1.1 e.1.2 e.2) ih

end RunEquiv

/-! ## The simulator -/

section Sim

variable {ι : Type uι} {spec : OracleSpec.{uι, ud, 0} ι} {τ ℓ : ι}
  {Salt Row V Tr₁ Tr₂ R₁ R₂ Out : Type} {m₁ m₂ : ℕ}
  {F : FSFormat₃ spec τ ℓ Salt Row V Tr₁ Tr₂ R₁ R₂ Out m₁ m₂} {Ω : Type}

variable (F) in
/-- The positions of the first tree that a view opens, at the first opening or at the last. -/
def plainOpened (v : V) : Finset (Fin m₁) :=
  Finset.univ.filter fun j => Fin.castAdd m₂ j ∈ F.opened₁ v ∪ F.opened v

variable (F) in
/-- The entries of the plain columns that a view opens, read from the view: the leaf input of the
opened column with the digest `d₁ j`, in the order of the columns. -/
def plainOpenedEntries (leaf₀ : Row → spec.domain ℓ) (v : V) (d₁ : Fin m₁ → spec.range ℓ) :
    spec.Log :=
  (List.finRange m₁).filterMap fun j =>
    if h₁ : Fin.castAdd m₂ j ∈ F.opened₁ v then
      some ⟨⟨ℓ, leaf₀ (F.openedRow₁ v _ h₁)⟩, d₁ j⟩
    else if h : Fin.castAdd m₂ j ∈ F.opened v then
      some ⟨⟨ℓ, leaf₀ (F.openedRow v _ h)⟩, d₁ j⟩
    else none

variable [Fintype Salt] [Nonempty Salt] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)]

variable (F) in
/-- The simulator's attempt on a view that passes, for the digests `d₁` of the first tree:
program the plain columns that the view opens, then `fsPass₃` of `plainFormat F d₁`. -/
def plainPass (leaf₀ : Row → spec.domain ℓ) (v : V) (d₁ : Fin m₁ → spec.range ℓ) :
    ProgComp spec (LeafOut spec ℓ Salt ((Tr₁ × Tr₂) × V) (0 + m₂)) :=
  ProgComp.programAll (plainOpenedEntries F leaf₀ v d₁) (fsPass₃ (plainFormat F d₁) v)

variable (F) in
/-- One attempt of the simulator with an unsalted first tree. On a view it draws the digests of
the first tree and runs `plainPass`. On `none`, a failed attempt, it does nothing: no entry is
left in the cache. It takes no witness and does not read the public test. -/
def plainSimAttempt (leaf₀ : Row → spec.domain ℓ) :
    Option V → ProgComp spec (Option (LeafOut spec ℓ Salt ((Tr₁ × Tr₂) × V) (0 + m₂)))
  | some v => .draw (Fin m₁ → spec.range ℓ) fun d₁ =>
      plainPass F leaf₀ v d₁ >>= fun z => .pure (some z)
  | none => .pure none

variable (F) in
/-- The attempt of the simulator for given digests of the first tree: `plainPass` on a view with
its digests, and nothing on `none`. -/
def plainForgetSim (leaf₀ : Row → spec.domain ℓ) :
    Option (V × (Fin m₁ → spec.range ℓ)) →
      ProgComp spec (Option (LeafOut spec ℓ Salt ((Tr₁ × Tr₂) × V) (0 + m₂)))
  | some (v, d₁) => plainPass F leaf₀ v d₁ >>= fun z => .pure (some z)
  | none => .pure none

variable [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] {Aux β : Type}

variable (F) in
/-- **The simulated game with retries when the first tree has no salts.** Each attempt draws
from the law `sim` a simulated view or the fact that the attempt failed. The loop over
`plainSimAttempt` stops at the first view. A failure leaves nothing in the cache. The observer
gets the proof, with no salt at a position of the first tree, or `none` after `c` failures. -/
noncomputable def fsPlainSimGame (leaf₀ : Row → spec.domain ℓ) (c : ℕ) (sim : PMF (Option V))
    (pre : MultiOracleComp spec Aux) (post : Option Out → Aux → MultiOracleComp spec β) :
    PMF (Option β) :=
  (piLaw c fun _ => sim).bind fun os =>
    twoPhase pre (retryLoop Option.isSome c fun k => plainSimAttempt F leaf₀ (os k))
      fun r aux => post (r.join.map (plainOutput F)) aux

end Sim

/-! ## The forget step -/

section Forget

variable {ι : Type uι} {spec : OracleSpec.{uι, ud, 0} ι} {τ ℓ : ι}
  {Salt Row V Tr₁ Tr₂ R₁ R₂ Out : Type} {m₁ m₂ : ℕ}
  {F : FSFormat₃ spec τ ℓ Salt Row V Tr₁ Tr₂ R₁ R₂ Out m₁ m₂} {Ω : Type}

/-- A list of options that keeps some entries is the map of the kept ones. -/
theorem filterMap_eq_map_filter_of {γ δ : Type*} (p : γ → Bool) (g : γ → δ) {f : γ → Option δ}
    (hf : ∀ a, f a = if p a then some (g a) else none) (l : List γ) :
    l.filterMap f = (l.filter p).map g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filterMap_cons, hf a, List.filter_cons]
    cases p a <;> simp [ih]

variable (F) in
/-- The positions of the first tree that a view opens, in the order of the columns. -/
def plainOpenedList (v : V) : List (Fin m₁) :=
  (List.finRange m₁).filter fun j => decide (j ∈ plainOpened F v)

variable (F) in
/-- The positions of the first tree that a view leaves closed, in the order of the columns. -/
def plainClosedList (v : V) : List (Fin m₁) :=
  (List.finRange m₁).filter fun j => !decide (j ∈ plainOpened F v)

/-- The closed positions and then the opened ones are all positions of the first tree. -/
theorem finRange_perm_closed_opened (v : V) :
    (List.finRange m₁).Perm (plainClosedList F v ++ plainOpenedList F v) :=
  (List.filter_append_perm (fun j => decide (j ∈ plainOpened F v)) _).symm.trans
    List.perm_append_comm

/-- An opened column of the first tree, at the first opening, is the column of the state. -/
theorem openedRow₁_openViewOf (P : FSProver₃ F Ω) (S : OpenRules Ω (spec.range τ)) (ω : Ω)
    (b : Tapes₃ (spec.range τ) S.N₁ S.N₂ S.N₃) (j : Fin m₁)
    (h : Fin.castAdd m₂ j ∈ F.opened₁ (openViewOf P S ω b)) :
    F.openedRow₁ (openViewOf P S ω b) (Fin.castAdd m₂ j) h = P.rows₁ ω j :=
  (P.openedRow₁_view ω _ _ _ _ h).trans (Fin.append_left _ _ j)

/-- An opened column of the first tree, at the last opening, is the column of the state. -/
theorem openedRow_openViewOf (P : FSProver₃ F Ω) (S : OpenRules Ω (spec.range τ)) (ω : Ω)
    (b : Tapes₃ (spec.range τ) S.N₁ S.N₂ S.N₃) (j : Fin m₁)
    (h : Fin.castAdd m₂ j ∈ F.opened (openViewOf P S ω b)) :
    F.openedRow (openViewOf P S ω b) (Fin.castAdd m₂ j) h = P.rows₁ ω j :=
  (P.openedRow_view ω _ _ _ _ h).trans (Fin.append_left _ _ j)

/-- The plain columns that the view of an attempt opens, read from the view, are those of its
state at the opened positions. -/
theorem plainOpenedEntries_openViewOf (leaf₀ : Row → spec.domain ℓ) (P : FSProver₃ F Ω)
    (S : OpenRules Ω (spec.range τ)) (ω : Ω) (b : Tapes₃ (spec.range τ) S.N₁ S.N₂ S.N₃)
    (d₁ : Fin m₁ → spec.range ℓ) :
    plainOpenedEntries F leaf₀ (openViewOf P S ω b) d₁ =
      entriesAt ℓ (plainOpenedList F (openViewOf P S ω b)) (fun j => leaf₀ (P.rows₁ ω j)) d₁ := by
  rw [plainOpenedEntries, entriesAt, plainOpenedList]
  refine filterMap_eq_map_filter_of _ _ (fun j => ?_) _
  by_cases h₁ : Fin.castAdd m₂ j ∈ F.opened₁ (openViewOf P S ω b)
  · have hj : j ∈ plainOpened F (openViewOf P S ω b) := by
      simp [plainOpened, h₁]
    simp only [h₁, ↓reduceDIte, hj, decide_true, ↓reduceIte]
    rw [openedRow₁_openViewOf]
  · by_cases h : Fin.castAdd m₂ j ∈ F.opened (openViewOf P S ω b)
    · have hj : j ∈ plainOpened F (openViewOf P S ω b) := by
        simp [plainOpened, h]
      simp only [h₁, h, ↓reduceDIte, hj, decide_true, ↓reduceIte]
      rw [openedRow_openViewOf]
    · have hj : j ∉ plainOpened F (openViewOf P S ω b) := by
        simp [plainOpened, h₁, h]
      simp only [h₁, h, ↓reduceDIte, hj, decide_false, Bool.false_eq_true, ↓reduceIte]

variable [Fintype Salt] [Nonempty Salt] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)] [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)]
  {Aux β : Type}

/-- What a programmed attempt on a draw `(ω, b, d₁)` leaves that the simulator's attempt does
not: the closed plain columns if its view passes, and all of its plain columns with `fsJunk₃` of
`plainFormat F d₁` if not. -/
def plainJunk (leaf₀ : Row → spec.domain ℓ) (P : FSProver₃ F Ω)
    (S : OpenRules Ω (spec.range τ)) (good : V → Bool)
    (x : Ω × Tapes₃ (spec.range τ) S.N₁ S.N₂ S.N₃ × (Fin m₁ → spec.range ℓ)) :
    ProgComp spec Unit :=
  if good (openViewOf P S x.1 x.2.1) then
    ProgComp.programAll (entriesAt ℓ (plainClosedList F (openViewOf P S x.1 x.2.1))
      (fun j => leaf₀ (P.rows₁ x.1 j)) x.2.2) (.pure ())
  else
    ProgComp.programAll (plainEntries leaf₀ (P.rows₁ x.1) x.2.2)
      (fsJunk₃ (plainFormat F x.2.2) (S.stopOf x.1 x.2.1) (openViewOf P S x.1 x.2.1))

/-- What the simulator gets of a draw: its view and the digests of the first tree if the view
passes, and `none` if not. -/
def plainForget (P : FSProver₃ F Ω) (S : OpenRules Ω (spec.range τ)) (good : V → Bool)
    (x : Ω × Tapes₃ (spec.range τ) S.N₁ S.N₂ S.N₃ × (Fin m₁ → spec.range ℓ)) :
    Option (V × (Fin m₁ → spec.range ℓ)) :=
  if good (openViewOf P S x.1 x.2.1) then some (openViewOf P S x.1 x.2.1, x.2.2) else none

/-- **A programmed attempt is its junk and then the simulator's attempt.** Up to the order of
the cache, `plainAttempt` on a draw runs as `plainJunk` and then `plainForgetSim` on what the
simulator gets of the draw. For a view that passes, all plain columns in the order of the columns
are the closed columns and then the opened ones. -/
theorem plainAttempt_runEquiv (leaf₀ : Row → spec.domain ℓ) (P : FSProver₃ F Ω)
    (S : OpenRules Ω (spec.range τ)) (good : V → Bool)
    (x : Ω × Tapes₃ (spec.range τ) S.N₁ S.N₂ S.N₃ × (Fin m₁ → spec.range ℓ)) :
    RunEquiv (plainAttempt leaf₀ P S good x)
      (plainJunk leaf₀ P S good x >>= fun _ =>
        plainForgetSim F leaf₀ (plainForget P S good x)) := by
  rw [plainAttempt, plainJunk, plainForget, fsStopSim₃, stopAttempt]
  cases hg : good (openViewOf P S x.1 x.2.1) with
  | true =>
    simp only [↓reduceIte, plainForgetSim, plainPass]
    rw [ProgComp.programAll_bind, plainOpenedEntries_openViewOf, ProgComp.programAll_bind]
    change RunEquiv _ (ProgComp.programAll _ (ProgComp.programAll _ _))
    rw [← programAll_append, plainEntries, entriesAt, entriesAt, entriesAt, ← List.map_append]
    exact runEquiv_programAll_perm ((finRange_perm_closed_opened _).map _) _
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, plainForgetSim]
    rw [ProgComp.programAll_bind]
    exact RunEquiv.refl _

/-- The loop of programmed attempts on draws is the loop of their junk and the simulator's
attempts, in the two-phase experiment. -/
theorem plainAttempt_loop_eq (leaf₀ : Row → spec.domain ℓ) (P : FSProver₃ F Ω)
    (S : OpenRules Ω (spec.range τ)) (c : ℕ) (μ : PMF Ω) (good : V → Bool)
    (pre : MultiOracleComp spec Aux)
    (post : Option (Option (LeafOut spec ℓ Salt ((Tr₁ × Tr₂) × V) (0 + m₂))) → Aux →
      MultiOracleComp spec β) :
    ((piLaw c fun _ => plainDraw S μ).bind fun xs =>
        twoPhase pre (retryLoop Option.isSome c fun k => plainAttempt leaf₀ P S good (xs k))
          post) =
      (piLaw c fun _ => plainDraw S μ).bind fun xs =>
        twoPhase pre (retryLoop Option.isSome c fun k =>
          plainJunk leaf₀ P S good (xs k) >>= fun _ =>
            plainForgetSim F leaf₀ (plainForget P S good (xs k))) post :=
  congrArg _ (funext fun xs => (RunEquiv.retryLoop Option.isSome c _ _ fun k =>
    plainAttempt_runEquiv leaf₀ P S good (xs k)).twoPhase_eq pre post)

/-! ## The inputs of the forget step -/

/-- **A closed plain column is hard to guess from the view.** Draw a cache from a law `G v` that
reads only the view `v` of an attempt, within the budget `qK` for the views that pass. On average
over the state and the tapes of an attempt whose view passes, the cache holds the leaf input of a
plain column that the view leaves closed with probability at most `ε`. This is an input of the
theorem: per key it is the guess of a closed column of level 0 given the view. -/
def PlainColumnGuess (leaf₀ : Row → spec.domain ℓ) (P : FSProver₃ F Ω)
    (S : OpenRules Ω (spec.range τ)) (good : V → Bool) (μ : PMF Ω) (qK : ι → ℕ) (ε : ℝ≥0∞) :
    Prop :=
  ∀ G : V → PMF (Option spec.Log),
    (∀ ω b K, good (openViewOf P S ω b) = true → some K ∈ (G (openViewOf P S ω b)).support →
      ∀ j, K.count j ≤ qK j) →
    (expect (openDraw S μ) fun x => if good (openViewOf P S x.1 x.2) then
      (G (openViewOf P S x.1 x.2)).toOuterMeasure {o | ∃ K ∈ o, ∃ j,
        j ∉ plainOpened F (openViewOf P S x.1 x.2) ∧
          (⟨ℓ, leaf₀ (P.rows₁ x.1 j)⟩ : spec.Query) ∈ K.keys}
      else 0) ≤ ε

/-- **The entries of a failed attempt are hard to find, on average over the draw.** For every
cache `L` within `qL` and every fixed cache `K` within `qK`, run a failed attempt's junk on `L`:
its plain columns, then `fsJunk₃` of `plainFormat F d₁`. On average over the state, the tapes and
the digests `d₁`, `K` holds an input that the run added with probability at most `ε`. An attempt
whose view passes counts as `0`. This is an input of the theorem. Without salts at level 0 it
cannot hold for a fixed state, and the root of the first tree is fresh only on average over
`d₁`. -/
def PlainJunkGuess (leaf₀ : Row → spec.domain ℓ) (P : FSProver₃ F Ω)
    (S : OpenRules Ω (spec.range τ)) (good : V → Bool) (μ : PMF Ω) (qL qK : ι → ℕ)
    (ε : ℝ≥0∞) : Prop :=
  ∀ L K : spec.Log, (∀ j, L.count j ≤ qL j) → (∀ j, K.count j ≤ qK j) →
    (expect (plainDraw S μ) fun x => if good (openViewOf P S x.1 x.2.1) then 0 else
      ((ProgComp.programAll (plainEntries leaf₀ (P.rows₁ x.1) x.2.2)
        (fsJunk₃ (plainFormat F x.2.2) (S.stopOf x.1 x.2.1)
          (openViewOf P S x.1 x.2.1))).run L).toOuterMeasure (junkHit L K)) ≤ ε

/-- **The simulator's attempt rarely fails to program, on average over the draw.** For every
cache within `q`, `plainPass` on the view of a draw that passes, with its digests, fails with
probability at most `ε` on average over the draw. This is an input of the theorem. -/
def PlainSimFail (leaf₀ : Row → spec.domain ℓ) (P : FSProver₃ F Ω)
    (S : OpenRules Ω (spec.range τ)) (good : V → Bool) (μ : PMF Ω) (q : ι → ℕ) (ε : ℝ≥0∞) :
    Prop :=
  ∀ L : spec.Log, (∀ j, L.count j ≤ q j) →
    (expect (plainDraw S μ) fun x => if good (openViewOf P S x.1 x.2.1) then
      ((plainPass F leaf₀ (openViewOf P S x.1 x.2.1) x.2.2).run L).toOuterMeasure {none}
      else 0) ≤ ε

omit [Fintype Salt] [Nonempty Salt] in
/-- Programming entries and nothing else hits a cache only if the cache holds one of them. -/
theorem programAll_pure_junkHit_le (E L K : spec.Log) :
    ((ProgComp.programAll E (.pure ())).run L).toOuterMeasure (junkHit L K) ≤
      ({K' : spec.Log | ∃ x ∈ E.keys, x ∈ K'.keys}).indicator (fun _ => 1) K := by
  rw [ProgComp.run_programAll]
  cases hI : ProgComp.installAll E L with
  | none =>
    refine le_of_eq_of_le ?_ zero_le
    rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
    intro o ho hmem
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp ho
    obtain ⟨y, hy, -⟩ := hmem
    exact absurd hy (by simp)
  | some L' =>
    dsimp only
    obtain ⟨-, -, rfl⟩ := ProgComp.fresh_of_installAll hI
    rw [ProgComp.run, PMF.toOuterMeasure_pure_apply]
    split_ifs with hmem
    · obtain ⟨y, hy, x, hx, hxL, hxK⟩ := hmem
      obtain rfl := Option.some.inj hy
      have hxE : x ∈ E.keys := by
        rw [List.keys_append, List.mem_append] at hx
        rcases hx with hx | hx
        · rwa [List.keys, List.map_reverse, List.mem_reverse] at hx
        · exact absurd hx hxL
      rw [Set.indicator_of_mem (show K ∈ {K' : spec.Log | ∃ x ∈ E.keys, x ∈ K'.keys} from
        ⟨x, hxE, hxK⟩)]
    · exact zero_le

/-- **The junk of the plain attempts is hard to find.** `JunkGuessMix` for `plainJunk` with
`plainForget`: the closed plain columns of a passing attempt given its view (`PlainColumnGuess`),
and the entries of a failed attempt on average (`PlainJunkGuess`). -/
theorem plainJunkGuessMix (leaf₀ : Row → spec.domain ℓ) (P : FSProver₃ F Ω)
    (S : OpenRules Ω (spec.range τ)) (good : V → Bool) (μ : PMF Ω) {qL qK : ι → ℕ}
    {εg εd : ℝ≥0∞} (hrow : PlainColumnGuess leaf₀ P S good μ qK εg)
    (hdis : PlainJunkGuess leaf₀ P S good μ qL qK εd) :
    JunkGuessMix (plainDraw S μ) (plainForget P S good) (plainJunk leaf₀ P S good) qL qK
      (εg + εd) := by
  classical
  intro L hL B hB
  -- Per draw: the closed columns of a passing view, or the junk of a failed one.
  have hpt : ∀ x : Ω × Tapes₃ (spec.range τ) S.N₁ S.N₂ S.N₃ × (Fin m₁ → spec.range ℓ),
      (expect (B (plainForget P S good x)) fun o => o.elim 0 fun K =>
        ((plainJunk leaf₀ P S good x).run L).toOuterMeasure (junkHit L K)) ≤
        (if good (openViewOf P S x.1 x.2.1) then
          (B (some (openViewOf P S x.1 x.2.1, x.2.2))).toOuterMeasure {o | ∃ K ∈ o, ∃ j,
            j ∉ plainOpened F (openViewOf P S x.1 x.2.1) ∧
              (⟨ℓ, leaf₀ (P.rows₁ x.1 j)⟩ : spec.Query) ∈ K.keys}
          else 0) +
        (if good (openViewOf P S x.1 x.2.1) then 0 else
          expect (B none) fun o => o.elim 0 fun K =>
            ((ProgComp.programAll (plainEntries leaf₀ (P.rows₁ x.1) x.2.2)
              (fsJunk₃ (plainFormat F x.2.2) (S.stopOf x.1 x.2.1)
                (openViewOf P S x.1 x.2.1))).run L).toOuterMeasure (junkHit L K)) := by
    intro x
    rw [plainForget, plainJunk]
    cases hg : good (openViewOf P S x.1 x.2.1) with
    | true =>
      simp only [↓reduceIte, add_zero]
      rw [← expect_indicator]
      refine expect_mono fun o _ => ?_
      rcases o with _ | K
      · exact zero_le
      · refine (programAll_pure_junkHit_le _ L K).trans ?_
        by_cases hK : K ∈ {K' : spec.Log | ∃ x_1 ∈ (entriesAt ℓ
            (plainClosedList F (openViewOf P S x.1 x.2.1)) (fun j => leaf₀ (P.rows₁ x.1 j))
              x.2.2).keys, x_1 ∈ K'.keys}
        · obtain ⟨y, hy, hyK⟩ := hK
          obtain ⟨j, hj, rfl⟩ := mem_keys_entriesAt.mp hy
          have hj' : j ∉ plainOpened F (openViewOf P S x.1 x.2.1) := by
            simpa [plainClosedList] using hj
          rw [Set.indicator_of_mem (show some K ∈ {o : Option spec.Log | ∃ K ∈ o, ∃ j,
            j ∉ plainOpened F (openViewOf P S x.1 x.2.1) ∧
              (⟨ℓ, leaf₀ (P.rows₁ x.1 j)⟩ : spec.Query) ∈ K.keys} from
            ⟨K, rfl, j, hj', hyK⟩)]
          exact indicator_one_le_one _ _
        · rw [Set.indicator_of_notMem hK]
          exact zero_le
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add, le_refl]
  refine (expect_mono fun x _ => hpt x).trans ?_
  rw [expect_add]
  refine add_le_add ?_ ?_
  · -- Passing views: the guess of a closed column given the view.
    let G : V → PMF (Option spec.Log) := fun v =>
      (uniform (Fin m₁ → spec.range ℓ)).bind fun d => B (some (v, d))
    refine le_trans (le_of_eq ?_) (hrow G fun ω b K hg hK j => ?_)
    · rw [plainDraw, expect_bind]
      refine congrArg _ (funext fun x => ?_)
      rw [expect_map]
      by_cases hg : good (openViewOf P S x.1 x.2) = true
      · simp only [hg, ↓reduceIte, G, PMF.toOuterMeasure_bind_apply]
        rfl
      · simp only [hg, Bool.false_eq_true, ↓reduceIte, expect_const]
    · obtain ⟨d, -, hd⟩ := (PMF.mem_support_bind_iff _ _ _).mp hK
      have hπ : plainForget P S good (ω, b, d) = some (openViewOf P S ω b, d) := by
        simp [plainForget, hg]
      exact hB (ω, b, d) K (hπ ▸ hd) j
  · -- Failed views: the junk of the attempt, on average over the draw.
    have hswap : (expect (plainDraw S μ) fun x =>
        if good (openViewOf P S x.1 x.2.1) then 0 else
          expect (B none) fun o => o.elim 0 fun K =>
            ((ProgComp.programAll (plainEntries leaf₀ (P.rows₁ x.1) x.2.2)
              (fsJunk₃ (plainFormat F x.2.2) (S.stopOf x.1 x.2.1)
                (openViewOf P S x.1 x.2.1))).run L).toOuterMeasure (junkHit L K)) =
        expect (B none) fun o => o.elim 0 fun K => expect (plainDraw S μ) fun x =>
          if good (openViewOf P S x.1 x.2.1) then 0 else
            ((ProgComp.programAll (plainEntries leaf₀ (P.rows₁ x.1) x.2.2)
              (fsJunk₃ (plainFormat F x.2.2) (S.stopOf x.1 x.2.1)
                (openViewOf P S x.1 x.2.1))).run L).toOuterMeasure (junkHit L K) := by
      have hin : ∀ o : Option spec.Log, (o.elim 0 fun K => expect (plainDraw S μ) fun x =>
          if good (openViewOf P S x.1 x.2.1) then 0 else
            ((ProgComp.programAll (plainEntries leaf₀ (P.rows₁ x.1) x.2.2)
              (fsJunk₃ (plainFormat F x.2.2) (S.stopOf x.1 x.2.1)
                (openViewOf P S x.1 x.2.1))).run L).toOuterMeasure (junkHit L K)) =
          expect (plainDraw S μ) fun x => o.elim 0 fun K =>
            if good (openViewOf P S x.1 x.2.1) then 0 else
              ((ProgComp.programAll (plainEntries leaf₀ (P.rows₁ x.1) x.2.2)
                (fsJunk₃ (plainFormat F x.2.2) (S.stopOf x.1 x.2.1)
                  (openViewOf P S x.1 x.2.1))).run L).toOuterMeasure (junkHit L K) := by
        intro o
        cases o with
        | none => exact (expect_const _ 0).symm
        | some K => rfl
      simp only [hin]
      rw [← expect_comm]
      refine congrArg _ (funext fun x => ?_)
      cases good (openViewOf P S x.1 x.2.1) with
      | true =>
        simp only [↓reduceIte]
        refine (expect_eq_zero fun o _ => ?_).symm
        cases o <;> rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hswap]
    refine (expect_mono fun o ho => ?_).trans_eq (expect_const (B none) εd)
    rcases o with _ | K
    · exact zero_le
    · by_cases hx₀ : ∃ x₀ : Ω × Tapes₃ (spec.range τ) S.N₁ S.N₂ S.N₃ × (Fin m₁ → spec.range ℓ),
          good (openViewOf P S x₀.1 x₀.2.1) = false
      · obtain ⟨x₀, hx₀⟩ := hx₀
        have hπ : plainForget P S good x₀ = none := by simp [plainForget, hx₀]
        exact hdis L K hL (hB x₀ K (hπ ▸ ho))
      · push Not at hx₀
        refine le_of_eq_of_le (expect_eq_zero fun x _ => ?_) zero_le
        have hgx : good (openViewOf P S x.1 x.2.1) = true := by
          simpa using hx₀ x
        simp [hgx]

/-! ## What the attempts add, and when they fail -/

omit [Fintype Salt] [Nonempty Salt] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)] [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] in
/-- The opened positions and the closed ones of the first tree are `m₁` in all. -/
theorem length_closed_add_opened (v : V) :
    (plainClosedList F v).length + (plainOpenedList F v).length = m₁ := by
  rw [← List.length_append, ← (finRange_perm_closed_opened (F := F) v).length_eq,
    List.length_finRange]

omit [Fintype Salt] [Nonempty Salt] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)] [∀ i, DecidableEq (spec.domain i)] in
/-- The entries at a list `J` of positions of the first tree are at most `J.length` entries of
the leaf oracle and none of another: the per-oracle bound that `Footprint.programAll` takes. -/
theorem count_entriesAt_le_of (rows : Fin m₁ → spec.domain ℓ) (d : Fin m₁ → spec.range ℓ)
    (J : List (Fin m₁)) (j : ι) :
    OracleSpec.Log.count (entriesAt ℓ J rows d) j ≤ if j = ℓ then J.length else 0 :=
  (count_entriesAt ℓ J rows d j).le

/-- The simulator's attempt on the view of a draw adds the opened plain columns and at most
`fsFootprint₃` of `plainFormat F d₁`. -/
theorem plainPass_footprint (leaf₀ : Row → spec.domain ℓ) (P : FSProver₃ F Ω)
    (S : OpenRules Ω (spec.range τ)) {qT₁ qT₂ : ι → ℕ}
    (hT₁ : ∀ d, (F.tree₁ d).QueryBound qT₁) (hT₂ : ∀ d, (F.tree₂ d).QueryBound qT₂)
    (x : Ω × Tapes₃ (spec.range τ) S.N₁ S.N₂ S.N₃ × (Fin m₁ → spec.range ℓ)) :
    Footprint (plainPass F leaf₀ (openViewOf P S x.1 x.2.1) x.2.2) fun j =>
      (if j = ℓ then (plainOpenedList F (openViewOf P S x.1 x.2.1)).length else 0) +
        fsFootprint₃ qT₁ qT₂ τ ℓ 0 m₂ S.N₁ S.N₂ S.N₃ j := by
  have hlen := openViewOf_coins_length_le (plainProver P x.2.2) S x.1 x.2.1
  rw [plainPass, plainOpenedEntries_openViewOf]
  exact Footprint.programAll (count_entriesAt_le_of _ _ _)
    (fsPass₃_footprint (F := plainFormat F x.2.2) (fun _ => hT₁ x.2.2) hT₂ hlen.1 hlen.2.1
      hlen.2.2)

/-- The attempt of the forget step adds at most `plainFootprint` when the view passes and
nothing when it fails. -/
theorem plainForgetSim_footprint (leaf₀ : Row → spec.domain ℓ) (P : FSProver₃ F Ω)
    (S : OpenRules Ω (spec.range τ)) (good : V → Bool) {qT₁ qT₂ : ι → ℕ}
    (hT₁ : ∀ d, (F.tree₁ d).QueryBound qT₁) (hT₂ : ∀ d, (F.tree₂ d).QueryBound qT₂)
    (x : Ω × Tapes₃ (spec.range τ) S.N₁ S.N₂ S.N₃ × (Fin m₁ → spec.range ℓ)) (L L' : spec.Log)
    (o : Option (LeafOut spec ℓ Salt ((Tr₁ × Tr₂) × V) (0 + m₂)))
    (h : some (o, L') ∈ ((plainForgetSim F leaf₀ (plainForget P S good x)).run L).support)
    (j : ι) :
    L'.count j ≤ L.count j +
      if o.isSome then plainFootprint qT₁ qT₂ τ ℓ m₁ m₂ S.N₁ S.N₂ S.N₃ j else 0 := by
  rw [plainForget] at h
  cases hg : good (openViewOf P S x.1 x.2.1) with
  | true =>
    simp only [hg, ↓reduceIte, plainForgetSim] at h
    obtain ⟨z, L₁, h₁, h₂⟩ := ProgComp.mem_support_run_bind h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((PMF.mem_support_pure_iff _ _).mp h₂))
    have e := plainPass_footprint leaf₀ P S hT₁ hT₂ x L L' z h₁ j
    dsimp only at e
    have hl := length_closed_add_opened (F := F) (openViewOf P S x.1 x.2.1)
    simp only [Option.isSome_some, ↓reduceIte, plainFootprint]
    split_ifs at e ⊢ <;> omega
  | false =>
    simp only [hg, Bool.false_eq_true, ↓reduceIte, plainForgetSim] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((PMF.mem_support_pure_iff _ _).mp h))
    simp

/-- An attempt of the first loop of the forget step, its junk and then the simulator's attempt,
adds at most `plainFootprint`. -/
theorem plainJunk_forget_footprint (leaf₀ : Row → spec.domain ℓ) (P : FSProver₃ F Ω)
    (S : OpenRules Ω (spec.range τ)) (good : V → Bool) {qT₁ qT₂ : ι → ℕ}
    (hT₁ : ∀ d, (F.tree₁ d).QueryBound qT₁) (hT₂ : ∀ d, (F.tree₂ d).QueryBound qT₂)
    (x : Ω × Tapes₃ (spec.range τ) S.N₁ S.N₂ S.N₃ × (Fin m₁ → spec.range ℓ))
    (L L₁ L₂ : spec.Log) (o : Option (LeafOut spec ℓ Salt ((Tr₁ × Tr₂) × V) (0 + m₂)))
    (h₁ : some ((), L₁) ∈ ((plainJunk leaf₀ P S good x).run L).support)
    (h₂ : some (o, L₂) ∈ ((plainForgetSim F leaf₀ (plainForget P S good x)).run L₁).support)
    (j : ι) : L₂.count j ≤ L.count j + plainFootprint qT₁ qT₂ τ ℓ m₁ m₂ S.N₁ S.N₂ S.N₃ j := by
  have hlen := openViewOf_coins_length_le (plainProver P x.2.2) S x.1 x.2.1
  rw [plainJunk] at h₁
  rw [plainForget] at h₂
  cases hg : good (openViewOf P S x.1 x.2.1) with
  | true =>
    simp only [hg, ↓reduceIte, plainForgetSim] at h₁ h₂
    obtain ⟨z, L₃, h₃, h₄⟩ := ProgComp.mem_support_run_bind h₂
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((PMF.mem_support_pure_iff _ _).mp h₄))
    have e₁ := Footprint.programAll (count_entriesAt_le_of _ _ _) (Footprint.pure ()) L L₁ ()
      h₁ j
    have e₂ := plainPass_footprint leaf₀ P S hT₁ hT₂ x L₁ L₂ z h₃ j
    dsimp only at e₁ e₂
    have hl := length_closed_add_opened (F := F) (openViewOf P S x.1 x.2.1)
    dsimp only [plainFootprint]
    split_ifs at e₁ e₂ ⊢ <;> omega
  | false =>
    simp only [hg, Bool.false_eq_true, ↓reduceIte, plainForgetSim] at h₁ h₂
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj ((PMF.mem_support_pure_iff _ _).mp h₂))
    have e₁ := Footprint.programAll (fun j => (count_entriesAt_le_of _ _ (List.finRange m₁) j))
      (fsJunk₃_footprint (F := plainFormat F x.2.2) (fun _ => hT₁ x.2.2) hT₂ hlen.1 hlen.2.1
        hlen.2.2 (S.stopOf x.1 x.2.1)) L L₂ () (by rwa [plainEntries] at h₁) j
    dsimp only at e₁
    rw [List.length_finRange] at e₁
    dsimp only [plainFootprint]
    split_ifs at e₁ ⊢ <;> omega

/-- The loop of the simulator fails only in an attempt on a view: at most the sum over the
attempts of the probability that the attempt fails on the same cache. -/
theorem plainForgetLoop_fail_le (leaf₀ : Row → spec.domain ℓ) :
    ∀ (c : ℕ) (ys : Fin c → Option (V × (Fin m₁ → spec.range ℓ))) (L : spec.Log),
      ((retryLoop Option.isSome c fun k => plainForgetSim F leaf₀ (ys k)).run L).toOuterMeasure
          {none} ≤ ∑ k, ((plainForgetSim F leaf₀ (ys k)).run L).toOuterMeasure {none}
  | 0, _, L => by simp [retryLoop, ProgComp.run]
  | c + 1, ys, L => by
    rw [Fin.sum_univ_succ, retryLoop]
    cases h0 : ys 0 with
    | none =>
      change ((retryLoop Option.isSome c fun k =>
        plainForgetSim F leaf₀ (ys k.succ)).run L).toOuterMeasure {none} ≤ _
      exact (plainForgetLoop_fail_le leaf₀ c _ L).trans le_add_self
    | some y =>
      obtain ⟨v, d⟩ := y
      refine (run_bind_fail_le _ _ L (b := 0) fun o L' ho => ?_).trans ?_
      · obtain ⟨z, L₁, -, h₂⟩ := ProgComp.mem_support_run_bind ho
        obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj ((PMF.mem_support_pure_iff _ _).mp h₂))
        simp [ProgComp.run]
      · rw [add_zero]
        exact le_self_add

/-- **The loop of the forget step rarely fails**: at most `c * ε₁`, by `PlainSimFail` on a cache
of the first phase. -/
theorem plainForget_loop_fail_prob_le (leaf₀ : Row → spec.domain ℓ) (P : FSProver₃ F Ω)
    (S : OpenRules Ω (spec.range τ)) (c : ℕ) (μ : PMF Ω) (good : V → Bool) {q₁ : ι → ℕ}
    {ε₁ : ℝ≥0∞} (hsimf : PlainSimFail leaf₀ P S good μ q₁ ε₁)
    {pre : MultiOracleComp spec Aux} (hpre : pre.QueryBound q₁)
    (post : Option (Option (LeafOut spec ℓ Salt ((Tr₁ × Tr₂) × V) (0 + m₂))) → Aux →
      MultiOracleComp spec β) :
    ((piLaw c fun _ => plainDraw S μ).bind fun xs =>
        twoPhase pre (retryLoop Option.isSome c fun k =>
          plainForgetSim F leaf₀ (plainForget P S good (xs k))) post).toOuterMeasure {none} ≤
      c * ε₁ := by
  rw [← expect_indicator, expect_bind]
  simp only [expect_indicator, twoPhase_none]
  refine (expect_mono fun xs _ => expect_mono fun y _ =>
    plainForgetLoop_fail_le leaf₀ c _ y.2).trans ?_
  rw [expect_comm]
  refine (expect_mono fun y hy => ?_).trans_eq (expect_const _ _)
  obtain ⟨new, hnew, hcount⟩ := exists_append_of_mem_support hpre hy
  rw [expect_piLaw_sum _ fun x =>
    ((plainForgetSim F leaf₀ (plainForget P S good x)).run y.2).toOuterMeasure {none}]
  refine mul_le_mul_right ?_ _
  refine le_trans (expect_mono fun x _ => ?_) (hsimf y.2 fun j => by
    rw [hnew, List.append_nil]
    exact hcount j)
  rw [plainForget]
  cases hg : good (openViewOf P S x.1 x.2.1) with
  | true =>
    simp only [↓reduceIte, plainForgetSim]
    refine (run_bind_fail_le _ _ _ (b := 0) fun o L' ho => ?_).trans (add_zero _).le
    simp [ProgComp.run]
  | false =>
    simp [plainForgetSim, ProgComp.run]

/-! ## The law of the simulator -/

/-- What the simulator's attempt draws beyond the view: uniform digests of the first tree with a
view, and nothing on `none`. -/
noncomputable def plainDigests :
    Option V → PMF (Option (V × (Fin m₁ → spec.range ℓ)))
  | some v => (uniform (Fin m₁ → spec.range ℓ)).map fun d => some (v, d)
  | none => PMF.pure none

omit [Fintype Salt] [Nonempty Salt] [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] in
/-- What the simulator gets of a draw has the law of the views that pass, each with uniform
digests of the first tree. The digests are independent of the state and the tapes. -/
theorem plainDraw_map_forget (P : FSProver₃ F Ω) (S : OpenRules Ω (spec.range τ)) (μ : PMF Ω)
    (good : V → Bool) :
    (plainDraw S μ).map (plainForget P S good) =
      ((openView P S μ).map (forgetView good)).bind (plainDigests) := by
  rw [plainDraw, PMF.map_bind, openView, PMF.map_comp, PMF.bind_map]
  refine congrArg _ (funext fun x => ?_)
  simp only [Function.comp_apply, forgetView, PMF.map_comp]
  cases hg : good (openViewOf P S x.1 x.2) with
  | true =>
    simp only [↓reduceIte, plainDigests]
    refine congrArg (fun f => PMF.map f _) (funext fun d => ?_)
    simp [plainForget, hg]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, plainDigests]
    rw [show (plainForget P S good ∘ fun d => (x.1, x.2, d)) = fun _ => none from
      funext fun d => by simp [plainForget, hg]]
    exact PMF.map_const _ _

/-- The simulator's attempt is the attempt of the forget step on its draw of digests. -/
theorem run_plainSimAttempt (leaf₀ : Row → spec.domain ℓ) (o : Option V) (L : spec.Log) :
    (plainSimAttempt F leaf₀ o).run L =
      (plainDigests o).bind fun y => (plainForgetSim F leaf₀ y).run L := by
  cases o with
  | none => rw [plainDigests, PMF.pure_bind]; rfl
  | some v => rw [plainDigests, PMF.bind_map]; rfl

/-- **The loop of the forget step is the simulated game on what is simulated of honest views.**
The simulator gets a view that passes or `none`, and then draws the digests of the first tree
itself: this is the law of what the forget step gets of a draw (`plainDraw_map_forget`). -/
theorem plainForget_loop_eq_sim (leaf₀ : Row → spec.domain ℓ) (P : FSProver₃ F Ω)
    (S : OpenRules Ω (spec.range τ)) (c : ℕ) (μ : PMF Ω) (good : V → Bool)
    (pre : MultiOracleComp spec Aux)
    (post : Option (Option (LeafOut spec ℓ Salt ((Tr₁ × Tr₂) × V) (0 + m₂))) → Aux →
      MultiOracleComp spec β) :
    ((piLaw c fun _ => plainDraw S μ).bind fun xs =>
        twoPhase pre (retryLoop Option.isSome c fun k =>
          plainForgetSim F leaf₀ (plainForget P S good (xs k))) post) =
      (piLaw c fun _ => (openView P S μ).map (forgetView good)).bind fun os =>
        twoPhase pre (retryLoop Option.isSome c fun k => plainSimAttempt F leaf₀ (os k)) post := by
  have h₁ : ((piLaw c fun _ => plainDraw S μ).bind fun xs =>
      twoPhase pre (retryLoop Option.isSome c fun k =>
        plainForgetSim F leaf₀ (plainForget P S good (xs k))) post) =
      (piLaw c fun _ => (plainDraw S μ).map (plainForget P S good)).bind fun ys =>
        twoPhase pre (retryLoop Option.isSome c fun k => plainForgetSim F leaf₀ (ys k)) post := by
    rw [← Retry.piLaw_const_map, PMF.bind_map]
    rfl
  rw [h₁, plainDraw_map_forget, piLaw_bind_const, PMF.bind_bind]
  refine congrArg _ (funext fun os => ?_)
  exact (twoPhase_eq_bind_of_run _ _ _ _ _
    (run_retryLoop_of_mixture Option.isSome (plainForgetSim F leaf₀) c _ _ fun k L =>
      run_plainSimAttempt leaf₀ (os k) L)).symm

/-! ## The forget step and the result -/

/-- **The loop of the programmed attempts and the loop of the forget step are close.** In the
two-phase experiment the loop of `plainAttempt` on draws and the loop of `plainForgetSim` on
what the simulator gets of them are within the failures of the two loops and, for each attempt,
the chance `εg + εd` that a later query finds a closed plain column of an attempt that passed
(`PlainColumnGuess`) or an entry of a failed attempt (`PlainJunkGuess`). -/
theorem plain_forget_mixture_eventClose (leaf₀ : Row → spec.domain ℓ) (P : FSProver₃ F Ω)
    (S : OpenRules Ω (spec.range τ)) (c : ℕ) (μ : PMF Ω) (good : V → Bool)
    {qT₁ qT₂ q₁ q₃ : ι → ℕ}
    (hT₁ : ∀ d, (F.tree₁ d).QueryBound qT₁) (hT₂ : ∀ d, (F.tree₂ d).QueryBound qT₂)
    {εg εd : ℝ≥0∞}
    (hrow : PlainColumnGuess leaf₀ P S good μ
      (fun j => q₁ j + plainFootprint qT₁ qT₂ τ ℓ m₁ m₂ S.N₁ S.N₂ S.N₃ j + q₃ j) εg)
    (hdis : PlainJunkGuess leaf₀ P S good μ
      (fun j => q₁ j + (c - 1) * plainFootprint qT₁ qT₂ τ ℓ m₁ m₂ S.N₁ S.N₂ S.N₃ j)
      (fun j => q₁ j + plainFootprint qT₁ qT₂ τ ℓ m₁ m₂ S.N₁ S.N₂ S.N₃ j + q₃ j) εd)
    {pre : MultiOracleComp spec Aux}
    {post : Option (Option (LeafOut spec ℓ Salt ((Tr₁ × Tr₂) × V) (0 + m₂))) → Aux →
      MultiOracleComp spec β}
    (hpre : pre.QueryBound q₁) (hpost : ∀ r aux, (post r aux).QueryBound q₃) :
    EventClose
      ((piLaw c fun _ => plainDraw S μ).bind fun xs =>
        twoPhase pre (retryLoop Option.isSome c fun k => plainAttempt leaf₀ P S good (xs k))
          post)
      ((piLaw c fun _ => plainDraw S μ).bind fun xs =>
        twoPhase pre (retryLoop Option.isSome c fun k =>
          plainForgetSim F leaf₀ (plainForget P S good (xs k))) post)
      (((piLaw c fun _ => plainDraw S μ).bind fun xs =>
          twoPhase pre (retryLoop Option.isSome c fun k => plainAttempt leaf₀ P S good (xs k))
            post).toOuterMeasure {none} +
        ((piLaw c fun _ => plainDraw S μ).bind fun xs =>
          twoPhase pre (retryLoop Option.isSome c fun k =>
            plainForgetSim F leaf₀ (plainForget P S good (xs k))) post).toOuterMeasure {none} +
        c * (εg + εd)) := by
  rw [plainAttempt_loop_eq]
  refine junk_loop_twoPhase_eventClose (ok := Option.isSome)
    (foot := plainFootprint qT₁ qT₂ τ ℓ m₁ m₂ S.N₁ S.N₂ S.N₃)
    (footP := plainFootprint qT₁ qT₂ τ ℓ m₁ m₂ S.N₁ S.N₂ S.N₃) (footC := fun _ => 0)
    (ξ := plainDraw S μ) (π := plainForget P S good) (J := plainJunk leaf₀ P S good)
    (R := plainForgetSim F leaf₀) hpre hpost
    (fun x L L₁ L₂ o h₁ h₂ j => plainJunk_forget_footprint leaf₀ P S good hT₁ hT₂ x L L₁ L₂ o
      h₁ h₂ j)
    (fun x L L' o h j => by
      have e := plainForgetSim_footprint leaf₀ P S good hT₁ hT₂ x L L' o h j
      cases o <;> simpa using e) ?_
  have hq : (fun j => q₁ j + c * (fun _ => 0) j +
      plainFootprint qT₁ qT₂ τ ℓ m₁ m₂ S.N₁ S.N₂ S.N₃ j + q₃ j) =
      fun j => q₁ j + plainFootprint qT₁ qT₂ τ ℓ m₁ m₂ S.N₁ S.N₂ S.N₃ j + q₃ j :=
    funext fun j => by simp
  rw [hq]
  exact plainJunkGuessMix leaf₀ P S good μ hrow hdis

/-- **Fiat–Shamir with retries keeps zero knowledge when the first tree has no salts.** The real
game `fsPlainRealGame` and the game of the simulator `fsPlainSimGame` are within

`c * εint + Λ + 2 * c * εB + c * ε₁ + c * (εg + εd)`, with
`Λ = (c * m₂ * (q₁ ℓ + q₃ ℓ) + C(c * m₂, 2) + C(c, 2) * m₂ ^ 2 + c * c * m₂ * m₁) / |Salt|`.

`hint` is the interactive simulator of the views that pass, for the law `openView`. `Λ` hides the
salted columns of the second tree: each against each leaf query of the observer, each pair of them,
and each against each plain column of an attempt. `hprogB` bounds the failure of a programmed
attempt (`PlainPassFail`, see `plainPassFail_of_split`) on a cache within the budget of the last
attempt, and `hsimf` that of the simulator's attempt on a cache of the first phase (`PlainSimFail`).
`hrow` says that the closed plain columns of an attempt that passes are hard to guess from its view
(`PlainColumnGuess`), and `hdis` that the entries of a failed attempt are hard to find on average
over the state, the tapes and the digests of the first tree (`PlainJunkGuess`). The simulator draws
the digests of the first tree and programs only the plain columns that the view opens. `hgood` says that a view that passes belongs to an attempt that went on after its first two
stages. The trees ask neither the transcript oracle nor the leaf oracle. -/
theorem fiatShamir_plain_forget_error_bound (leaf₀ : Row → spec.domain ℓ) (P : FSProver₃ F Ω)
    (S : OpenRules Ω (spec.range τ)) (c : ℕ) (μ : PMF Ω) (sim : PMF (Option V))
    (good : V → Bool)
    (hgood : ∀ ω b₁ b₂ b₃, good (P.view ω b₁ b₂ b₃) = true →
      S.go₁ ω b₁ = true ∧ S.go₂ ω b₁ b₂ = true)
    {εint : ℝ≥0∞} (hint : EventClose ((openView P S μ).map (forgetView good)) sim εint)
    (henc : ∀ row, Function.Injective fun a => F.enc a row) (hτℓ : τ ≠ ℓ) {qT₁ qT₂ : ι → ℕ}
    (hT₁ : ∀ d, (F.tree₁ d).QueryBound qT₁) (hTτ₁ : qT₁ τ = 0) (hTℓ₁ : qT₁ ℓ = 0)
    (hT₂ : ∀ d, (F.tree₂ d).QueryBound qT₂) (hTτ₂ : qT₂ τ = 0) (hTℓ₂ : qT₂ ℓ = 0)
    {q₁ q₃ : ι → ℕ} {εB ε₁ εg εd : ℝ≥0∞}
    (hprogB : PlainPassFail leaf₀ P S good μ
      (fun j => q₁ j + (c - 1) * plainFootprint qT₁ qT₂ τ ℓ m₁ m₂ S.N₁ S.N₂ S.N₃ j) εB)
    (hsimf : PlainSimFail leaf₀ P S good μ q₁ ε₁)
    (hrow : PlainColumnGuess leaf₀ P S good μ
      (fun j => q₁ j + plainFootprint qT₁ qT₂ τ ℓ m₁ m₂ S.N₁ S.N₂ S.N₃ j + q₃ j) εg)
    (hdis : PlainJunkGuess leaf₀ P S good μ
      (fun j => q₁ j + (c - 1) * plainFootprint qT₁ qT₂ τ ℓ m₁ m₂ S.N₁ S.N₂ S.N₃ j)
      (fun j => q₁ j + plainFootprint qT₁ qT₂ τ ℓ m₁ m₂ S.N₁ S.N₂ S.N₃ j + q₃ j) εd)
    {pre : MultiOracleComp spec Aux} {post : Option Out → Aux → MultiOracleComp spec β}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃) :
    EventClose (fsPlainRealGame leaf₀ P S c μ good pre post)
      (fsPlainSimGame F leaf₀ c sim pre post)
      (c * εint +
        ((((c * m₂ * (q₁ ℓ + q₃ ℓ) + (c * m₂).choose 2 + c.choose 2 * (m₂ * m₂) +
            c * c * m₂ * m₁ : ℕ) : ℝ≥0∞) / Fintype.card Salt + c * εB) +
          (c * εB + c * ε₁ + c * (εg + εd)))) := by
  have hfoot := fsPlainHybrid_footprint leaf₀ P S good hgood hτℓ hT₁ hTτ₁ hTℓ₁ hT₂ hTτ₂ hTℓ₂
  -- The real game is the loop of programmed attempts on independent states.
  have hreal := fsPlainRealGame_hybrid_error_bound leaf₀ P S c μ good henc hτℓ hT₁ hT₂
    (fun ω L o L' ho j => hfoot ω L L' o ho j) hprogB hpre hpost
  simp only [hTℓ₁, hTℓ₂, Nat.add_zero] at hreal
  have hfail := plainHybrid_loop_fail_prob_le leaf₀ P S c μ good hfoot hprogB hpre
    fun r aux => post (r.join.map (plainOutput F)) aux
  rw [plainGame_attempts_eq leaf₀ P S c μ good hgood hτℓ hT₁ hTτ₁ hTℓ₁ hT₂ hTτ₂ hTℓ₂]
    at hreal hfail
  -- The programmed attempts and the forget step.
  have hmix := plain_forget_mixture_eventClose leaf₀ P S c μ good hT₁ hT₂ hrow hdis hpre
    (post := fun r aux => post (r.join.map (plainOutput F)) aux) (fun r aux => hpost _ aux)
  have hB := plainForget_loop_fail_prob_le leaf₀ P S c μ good hsimf hpre
    fun r aux => post (r.join.map (plainOutput F)) aux
  rw [plainForget_loop_eq_sim] at hmix hB
  -- The interactive simulator, once for each attempt.
  have hsim := Retry.eventClose_bind_kernel
    (Retry.eventClose_piLaw c fun _ : Fin c => hint)
    fun os => twoPhase pre (retryLoop Option.isSome c fun k => plainSimAttempt F leaf₀ (os k))
      fun r aux => post (r.join.map (plainOutput F)) aux
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsim
  rw [add_comm (c * εint)]
  exact (hreal.trans (hmix.mono (add_le_add (add_le_add hfail hB) le_rfl))).trans hsim

/-- **Completeness of the retry policy, simulator with an unsalted first tree.** An observer who
reports whether it got a proof reports exhaustion with probability at most `p ^ c`, where `p` is
the probability that `sim` gives `none`. Its value is an input. -/
theorem fsPlainSimGame_exhaust_prob_le (leaf₀ : Row → spec.domain ℓ) (c : ℕ)
    (sim : PMF (Option V)) (pre : MultiOracleComp spec Aux) :
    (fsPlainSimGame F leaf₀ c sim pre fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure
        {some false} ≤ sim.toOuterMeasure {none} ^ c := by
  have hloop (os : Fin c → Option V) (L : spec.Log) :
      ((retryLoop Option.isSome c fun k => plainSimAttempt F leaf₀ (os k)).run L).toOuterMeasure
          {o | ∃ r L', o = some (r, L') ∧ ∀ a, r = some a → a.isSome = false} ≤
        ∏ k, ({none} : Set (Option V)).indicator (fun _ => 1) (os k) := by
    refine retryLoop_exhaust_prob_le _ c _ _ (fun k L => ?_) L
    cases hk : os k with
    | some v =>
      refine le_of_eq_of_le ?_ zero_le
      rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
      rintro o ho ⟨a, L', rfl, ha⟩
      obtain ⟨d, -, ho⟩ := (PMF.mem_support_bind_iff _ _ _).mp ho
      obtain ⟨z, L₁, -, h₂⟩ := ProgComp.mem_support_run_bind ho
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj ((PMF.mem_support_pure_iff _ _).mp h₂))
      simp at ha
    | none =>
      rw [Set.indicator_of_mem (Set.mem_singleton _)]
      exact toOuterMeasure_apply_le_one _ _
  rw [fsPlainSimGame, ← expect_indicator, expect_bind, ← expect_indicator sim,
    ← expect_piLaw_prod]
  refine expect_mono fun os _ => ?_
  rw [twoPhase_eq, expect_bind]
  refine (expect_mono fun y _ => ?_).trans_eq (expect_const _ _)
  rw [expect_bind]
  refine (expect_mono (g := ({o | ∃ r L', o = some (r, L') ∧ ∀ a, r = some a → a.isSome = false} :
    Set (Option (Option (Option (LeafOut spec ℓ Salt ((Tr₁ × Tr₂) × V) (0 + m₂))) ×
      spec.Log))).indicator fun _ => 1) fun o _ => ?_).trans
        ((expect_indicator _ _).le.trans (hloop os y.2))
  cases o with
  | none => simp
  | some z =>
    rw [ProgComp.andThen_some]
    change expect (PMF.map _ (PMF.pure _)) _ ≤ _
    rw [PMF.pure_map, expect_pure]
    refine indicator_one_le_indicator_one fun hmem => ⟨z.1, z.2, rfl, fun a ha => ?_⟩
    have hb : (z.1.join.map (plainOutput F)).isSome = false := by simpa using hmem
    rw [ha] at hb
    simpa using hb

end Forget

end PQZcash.Hinoki.ZK
