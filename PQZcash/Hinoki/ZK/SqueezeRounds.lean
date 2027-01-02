module

public import PQZcash.Hinoki.ZK.FiatShamirTreesBridge

@[expose] public section

/-!
# One round for each squeeze

A game in rounds of `Rounds.lean` has one challenge type. The opening of Hinoki draws its coins
in groups, and the Rust draws every coin of a group with its own hash call
(`transcript/mod.rs:75-83`): a group of `w` coins is `w` squeezes with no message of the prover
between them. This file turns a game whose challenge of a round is a whole group into a game
with one round for each squeeze, and proves that the two have the same law of what a
success-only publication keeps.

## The construction

* The game of the groups is `G : Prover Ω (Fin k → B) M Z`. Its challenge is a wide challenge of
  `k` blocks. Round `i` consumes the first `ws i` blocks of its challenge, for a list `ws` of
  widths.
* A uniform wide challenge has uniform blocks after the consumed ones. The squeezes give only
  the consumed blocks. The prover draws the others in private: its state has a shadow, one wide
  challenge for each round. The wide challenge of a round is `fill` of its squeezes and its
  shadow. `regroup` reads the wide challenges of the completed rounds from the squeezes.
* `Prover.squeeze` is the game of the squeezes. Before the first squeeze of a round the prover
  sends the message of `G`. Before every other squeeze it sends nothing. Every message carries a
  flag: the public stop `halt` of `G` holds of the transcript of the completed rounds. The game
  stops on a flagged message (`flagStop`).
* `splitView` reads the view of the squeezes from the view of the groups. It is a function of
  the view, the widths and `halt`.

## Results

* `fill_uniform`, `regroup_uniform`: the completed wide challenges of uniform squeezes and a
  uniform shadow are uniform and independent.
* `Prover.squeezeL_rounds`: the transcript of the squeezes is `splitRounds` of the transcript
  of the groups.
* `Prover.squeeze_passed_of_view`: what is kept of an attempt of the game of the squeezes has
  the law of `splitView` of what is kept of an attempt of the game of the groups.
* `Prover.squeeze_successOnly_hvzk_error_bound`: a simulator of the game of the groups, read by
  `splitView`, simulates the game of the squeezes with the same error.

## What the shadow is

Nothing is assumed about how `G` reads a wide challenge. If the messages of `G` read only the
consumed blocks of every challenge, the messages of the game of the squeezes do not depend on the
shadow. This file does not prove that for any game. For the hashed prover of the Recovery proof with
searches it is proved in `ShadowFreeWork.lean` (`workProver₃_sameRuns_rust`). The endpoint without
shadow blocks is in `RecoveryRomWorkPlain.lean`.

## What is not covered

* A round whose number of squeezes is not fixed, as the loop of the positions
  (`pcs/beep/mod.rs:687-693`). `PositionsLoop.lean` treats it.
* The flag is the stop of `G` as the prover computes it. It is in the message, so the game of
  the squeezes stops one squeeze after the stop of `G`.
-/

namespace PQZcash.Hinoki.ZK.Rounds

open PQZcash.Oracle
open scoped ENNReal

variable {Ω B M Z : Type*} {k : ℕ}

/-! ## Wide challenges from squeezes -/

/-- The wide challenge whose first blocks are those of `l` and whose other blocks are those of
the shadow `s`. -/
def fill (l : List B) (s : Fin k → B) : Fin k → B := fun j => l.getD j (s j)

/-- The wide challenges of the completed rounds, from the squeezes `bs`: round `i` has width
`ws i` and shadow `sh i`. A round whose squeezes are not all in `bs` is not completed. -/
def regroup : List ℕ → List (Fin k → B) → List B → List (Fin k → B)
  | w :: ws, s :: sh, bs =>
    if w ≤ bs.length then fill (bs.take w) s :: regroup ws sh (bs.drop w) else []
  | _, _, _ => []

/-- Whether `l` squeezes end where a round of the groups starts: `l` is `0` or the sum of the
first widths. -/
def atStart : List ℕ → ℕ → Bool
  | [], l => decide (l = 0)
  | w :: ws, l => decide (l = 0) || (decide (w ≤ l) && atStart ws (l - w))

/-- No squeezes is the start of the first round. -/
theorem atStart_zero (ws : List ℕ) : atStart ws 0 = true := by
  cases ws <;> simp [atStart]

/-- After the squeezes of the first rounds, the start of a round is a start of the others. -/
theorem atStart_append (ws₀ ws : List ℕ) (j : ℕ) :
    atStart (ws₀ ++ ws) (ws₀.sum + j) = atStart ws j := by
  induction ws₀ with
  | nil => simp
  | cons a ws₀ ih =>
    rw [List.cons_append, atStart, List.sum_cons]
    have h₁ : decide (a ≤ a + ws₀.sum + j) = true := by simp; omega
    have h₂ : a + ws₀.sum + j - a = ws₀.sum + j := by omega
    rw [h₁, h₂, ih, Bool.true_and]
    cases h : atStart ws j with
    | true => rw [Bool.or_true]
    | false =>
      have hj : j ≠ 0 := by
        rintro rfl
        rw [atStart_zero] at h
        cases h
      rw [Bool.or_false, decide_eq_false_iff_not]
      omega

/-- Inside a round only its first squeeze is a start. -/
theorem atStart_cons_of_lt (w : ℕ) (ws : List ℕ) {j : ℕ} (hj : j < w) :
    atStart (w :: ws) j = decide (j = 0) := by
  have h : decide (w ≤ j) = false := by simp; omega
  rw [atStart, h, Bool.false_and, Bool.or_false]

/-- A round with too few squeezes is not completed. -/
theorem regroup_of_lt (w : ℕ) (ws : List ℕ) (s : Fin k → B) (sh : List (Fin k → B))
    {l : List B} (hl : l.length < w) : regroup (w :: ws) (s :: sh) l = [] := by
  rw [regroup, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

/-- The squeezes of one round and then the others. -/
theorem regroup_cons_append (w : ℕ) (ws : List ℕ) (s : Fin k → B) (sh : List (Fin k → B))
    (v t : List B) (hv : v.length = w) :
    regroup (w :: ws) (s :: sh) (v ++ t) = fill v s :: regroup ws sh t := by
  rw [regroup, ite_eq_left_of_eq_true _ _ (eq_true (by rw [List.length_append]; omega)),
    List.take_left' hv, List.drop_left' hv]

/-- The completed rounds of the squeezes of the first rounds followed by more squeezes. -/
theorem regroup_append (ws₀ ws : List ℕ) (sh₀ sh : List (Fin k → B)) (pre l : List B)
    (h₁ : ws₀.sum = pre.length) (h₂ : sh₀.length = ws₀.length) :
    regroup (ws₀ ++ ws) (sh₀ ++ sh) (pre ++ l) = regroup ws₀ sh₀ pre ++ regroup ws sh l := by
  induction ws₀ generalizing sh₀ pre with
  | nil =>
    obtain rfl : sh₀ = [] := List.length_eq_zero_iff.mp h₂
    obtain rfl : pre = [] := List.length_eq_zero_iff.mp h₁.symm
    cases ws <;> rfl
  | cons a ws₀ ih =>
    obtain ⟨s, sh₀, rfl⟩ := List.exists_cons_of_length_eq_add_one h₂
    rw [List.sum_cons] at h₁
    have hpre : pre = pre.take a ++ pre.drop a := (List.take_append_drop a pre).symm
    have hta : (pre.take a).length = a := by rw [List.length_take]; omega
    rw [hpre, List.cons_append, List.cons_append, List.append_assoc,
      regroup_cons_append a _ s _ _ _ hta, regroup_cons_append a _ s _ _ _ hta,
      ih sh₀ (pre.drop a) (by rw [List.length_drop]; omega) (by simpa using h₂),
      List.cons_append]

/-- The completed rounds of the squeezes of three stages, stage by stage. -/
theorem regroup_append₃ (ws₁ ws₂ ws₃ : List ℕ) (sh : List (Fin k → B)) (b₁ b₂ b₃ : List B)
    (hsh : sh.length = (ws₁ ++ ws₂ ++ ws₃).length) (h₁ : ws₁.sum = b₁.length)
    (h₂ : ws₂.sum = b₂.length) :
    regroup (ws₁ ++ ws₂ ++ ws₃) sh (b₁ ++ b₂ ++ b₃) =
      regroup ws₁ (sh.take ws₁.length) b₁ ++
        regroup ws₂ ((sh.drop ws₁.length).take ws₂.length) b₂ ++
          regroup ws₃ ((sh.drop ws₁.length).drop ws₂.length) b₃ := by
  simp only [List.length_append] at hsh
  have hs : sh = sh.take ws₁.length ++ ((sh.drop ws₁.length).take ws₂.length ++
      (sh.drop ws₁.length).drop ws₂.length) := by
    rw [List.take_append_drop, List.take_append_drop]
  conv_lhs => rw [hs, List.append_assoc ws₁, List.append_assoc b₁]
  rw [regroup_append ws₁ _ _ _ b₁ _ h₁ (by rw [List.length_take]; omega),
    regroup_append ws₂ _ _ _ b₂ _ h₂ (by rw [List.length_take, List.length_drop]; omega),
    List.append_assoc]

/-- The completed rounds of the first squeezes are the first of the completed rounds. -/
theorem regroup_take_prefix (ws : List ℕ) (sh : List (Fin k → B)) (bs : List B) (j : ℕ) :
    regroup ws sh (bs.take j) <+: regroup ws sh bs := by
  induction ws generalizing sh bs j with
  | nil => cases sh <;> exact List.prefix_refl _
  | cons w ws ih =>
    cases sh with
    | nil => exact List.prefix_refl _
    | cons s sh =>
      rw [regroup]
      by_cases h : w ≤ (bs.take j).length
      · rw [List.length_take] at h
        have hw : w ≤ bs.length := by omega
        have hj : w ≤ j := by omega
        rw [ite_eq_left_of_eq_true _ _ (eq_true (by rw [List.length_take]; omega)), regroup,
          ite_eq_left_of_eq_true _ _ (eq_true hw), List.take_take, Nat.min_eq_left hj,
          List.drop_take]
        exact (List.prefix_cons_inj _).mpr (ih sh (bs.drop w) (j - w))
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
        exact List.nil_prefix

/-- The consumed blocks of a completed wide challenge are its squeezes. -/
theorem take_ofFn_fill (v : List B) (s : Fin k → B) (hv : v.length ≤ k) :
    (List.ofFn (fill v s)).take v.length = v := by
  refine List.ext_getElem (by rw [List.length_take, List.length_ofFn]; omega) fun i h₁ h₂ => ?_
  rw [List.getElem_take, List.getElem_ofFn]
  simp only [fill, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂, Option.getD_some]

/-! ## The squeezes complete a uniform wide challenge -/

section Uniform

variable [Fintype B] [Nonempty B]

/-- The swap of the first blocks of a wide challenge and `w` blocks. It is its own inverse. -/
def swapHead (w : ℕ) (p : (Fin k → B) × (Fin w → B)) : (Fin k → B) × (Fin w → B) :=
  (fun j => if h : (j : ℕ) < w then p.2 ⟨j, h⟩ else p.1 j,
    fun i => if h : (i : ℕ) < k then p.1 ⟨i, h⟩ else p.2 i)

omit [Fintype B] [Nonempty B] in
/-- `swapHead w` undoes itself, so it is a bijection; `fill_uniform` uses this to keep the
uniform law. -/
theorem swapHead_involutive (w : ℕ) :
    Function.Involutive (swapHead (k := k) (B := B) w) := by
  rintro ⟨s, v⟩
  refine Prod.ext (funext fun j => ?_) (funext fun i => ?_)
  · by_cases h : (j : ℕ) < w
    · simp [swapHead, h]
    · simp [swapHead, h]
  · by_cases h : (i : ℕ) < k
    · simp [swapHead, h]
    · simp [swapHead, h]

omit [Fintype B] [Nonempty B] in
/-- Completing the shadow `s` by `w` squeezes `v` is the first component of `swapHead w (s, v)`.
This turns `fill` into a bijection for `fill_uniform`. -/
theorem fill_ofFn (w : ℕ) (s : Fin k → B) (v : Fin w → B) :
    fill (List.ofFn v) s = (swapHead w (s, v)).1 := by
  funext j
  by_cases h : (j : ℕ) < w
  · simp [fill, swapHead, h, List.getD_eq_getElem?_getD]
  · simp [fill, swapHead, h, List.getD_eq_getElem?_getD]

/-- **A wide challenge completed by a uniform shadow is uniform.** For `w` uniform squeezes and
an independent uniform shadow, `fill` is a uniform wide challenge: the swap of the first blocks
is a bijection. -/
theorem fill_uniform (w : ℕ) :
    ((uniform (Fin k → B)).bind fun s =>
      (uniform (Fin w → B)).map fun v => fill (List.ofFn v) s) = uniform (Fin k → B) := by
  have h₁ : ((uniform (Fin k → B)).bind fun s =>
      (uniform (Fin w → B)).map fun v => fill (List.ofFn v) s) =
      ((uniform ((Fin k → B) × (Fin w → B))).map (swapHead w)).map Prod.fst := by
    rw [uniform_prod, PMF.map_bind, PMF.map_bind]
    refine congrArg _ (funext fun s => ?_)
    rw [PMF.map_comp, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun v => fill_ofFn w s v)
  have h₂ : (uniform ((Fin k → B) × (Fin w → B))).map (swapHead w) =
      uniform ((Fin k → B) × (Fin w → B)) :=
    map_uniform_equiv (swapHead_involutive w).toPerm
  have h₃ (a : Fin k → B) : (uniform (Fin w → B)).map (fun _ => a) = PMF.pure a :=
    PMF.map_const _ _
  rw [h₁, h₂, uniform_prod, PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def, h₃, PMF.bind_pure]

/-- **The wide challenges of uniform squeezes and a uniform shadow are uniform.** With
`ws.sum` uniform squeezes and an independent uniform shadow, the completed wide challenges of
`ws.length` rounds are independent and uniform. -/
theorem regroup_uniform (ws : List ℕ) :
    ((uniform (Fin ws.length → Fin k → B)).bind fun sh =>
      (uniform (Fin ws.sum → B)).map fun bs => regroup ws (List.ofFn sh) (List.ofFn bs)) =
      (uniform (Fin ws.length → Fin k → B)).map List.ofFn := by
  induction ws with
  | nil =>
    have h : (List.ofFn : (Fin 0 → Fin k → B) → List (Fin k → B)) = fun _ => [] :=
      funext fun _ => List.ofFn_zero
    simp only [List.length_nil, List.sum_nil, regroup, PMF.bind_const]
    rw [h]
    exact (PMF.map_const _ _).trans (PMF.map_const _ _).symm
  | cons w ws ih =>
    change ((uniform (Fin (ws.length + 1) → Fin k → B)).bind fun sh =>
      (uniform (Fin (w + ws.sum) → B)).map fun bs =>
        regroup (w :: ws) (List.ofFn sh) (List.ofFn bs)) =
      (uniform (Fin (ws.length + 1) → Fin k → B)).map List.ofFn
    rw [uniform_fin_succ, PMF.bind_bind, PMF.map_bind]
    simp only [PMF.bind_map, PMF.map_comp, Function.comp_def, List.ofFn_cons]
    -- The squeezes of the first round and the others.
    have hsplit (s : Fin k → B) (sh : Fin ws.length → Fin k → B) :
        ((uniform (Fin (w + ws.sum) → B)).map fun bs =>
          regroup (w :: ws) (s :: List.ofFn sh) (List.ofFn bs)) =
        (uniform (Fin w → B)).bind fun v => (uniform (Fin ws.sum → B)).map fun bs =>
          fill (List.ofFn v) s :: regroup ws (List.ofFn sh) (List.ofFn bs) := by
      rw [← uniform_fin_append w ws.sum]
      refine congrArg _ (funext fun v => congrArg (PMF.map · _) (funext fun bs => ?_))
      rw [List.ofFn_fin_append, regroup_cons_append _ _ _ _ _ _ List.length_ofFn]
    simp only [hsplit]
    -- The wide challenges of the other rounds, by induction.
    have hrest (c : Fin k → B) :
        ((uniform (Fin ws.length → Fin k → B)).bind fun sh =>
          (uniform (Fin ws.sum → B)).map fun bs =>
            c :: regroup ws (List.ofFn sh) (List.ofFn bs)) =
        (uniform (Fin ws.length → Fin k → B)).map fun sh => c :: List.ofFn sh := by
      have h := congrArg (PMF.map (c :: ·)) ih
      rw [PMF.map_bind, PMF.map_comp] at h
      simpa only [PMF.map_comp, Function.comp_def] using h
    calc ((uniform (Fin k → B)).bind fun s => (uniform (Fin ws.length → Fin k → B)).bind fun sh =>
          (uniform (Fin w → B)).bind fun v => (uniform (Fin ws.sum → B)).map fun bs =>
            fill (List.ofFn v) s :: regroup ws (List.ofFn sh) (List.ofFn bs))
        = ((uniform (Fin k → B)).bind fun s => (uniform (Fin w → B)).bind fun v =>
            (uniform (Fin ws.length → Fin k → B)).map fun sh =>
              fill (List.ofFn v) s :: List.ofFn sh) := by
          refine congrArg _ (funext fun s => ?_)
          rw [PMF.bind_comm]
          exact congrArg _ (funext fun v => hrest _)
      _ = (((uniform (Fin k → B)).bind fun s =>
            (uniform (Fin w → B)).map fun v => fill (List.ofFn v) s).bind fun c =>
              (uniform (Fin ws.length → Fin k → B)).map fun sh => c :: List.ofFn sh) := by
          rw [PMF.bind_bind]
          refine congrArg _ (funext fun s => ?_)
          rw [PMF.bind_map]
          rfl
      _ = _ := by rw [fill_uniform]

end Uniform

/-! ## The game of the squeezes -/

/-- The squeezes of one round, with the message `m` of the prover before the first of them and
the flag `f` in every message. -/
def headed (m : M) (f : Bool) : List B → List ((Option M × Bool) × B)
  | [] => []
  | b :: l => ((some m, f), b) :: l.map fun b => ((none, f), b)

/-- The transcript of the squeezes, from the transcript `tr` of the groups after the rounds
`pre`: round `i` gives its first `ws i` blocks, its message before the first of them, and in
every message the flag `halt` of the rounds before it. -/
def splitRounds (halt : List (M × (Fin k → B)) → Bool) :
    List ℕ → List (M × (Fin k → B)) → List (M × (Fin k → B)) → List ((Option M × Bool) × B)
  | w :: ws, pre, e :: tr =>
    headed e.1 (halt pre) ((List.ofFn e.2).take w) ++ splitRounds halt ws (pre ++ [e]) tr
  | _, _, _ => []

/-- The view of the squeezes, from a view of the groups. -/
def splitView (halt : List (M × (Fin k → B)) → Bool) (ws : List ℕ)
    (v : View M (Fin k → B) Z) : View (Option M × Bool) B Z :=
  (splitRounds halt ws [] v.1, v.2)

/-- A round of the squeezes with its flag cleared. -/
def unflag (e : (Option M × Bool) × B) : (Option M × Bool) × B := ((e.1.1, false), e.2)

/-- Clearing the flags of the squeezes of one round gives the round with the flag `false`; the
step of `splitRounds_map_unflag`. -/
theorem headed_map_unflag (m : M) (f : Bool) (l : List B) :
    (headed m f l).map unflag = headed m false l := by
  cases l with
  | nil => rfl
  | cons b l => simp [headed, unflag]

/-- **The flags are the only place where the transcript of the squeezes reads the stop.** With
the flags cleared, `splitRounds` is `splitRounds` for the stop that never holds. -/
theorem splitRounds_map_unflag (halt : List (M × (Fin k → B)) → Bool) (ws : List ℕ)
    (pre pre' tr : List (M × (Fin k → B))) :
    (splitRounds halt ws pre tr).map unflag = splitRounds (fun _ => false) ws pre' tr := by
  induction ws generalizing pre pre' tr with
  | nil => rfl
  | cons w ws ih =>
    cases tr with
    | nil => rfl
    | cons e tr =>
      rw [splitRounds, splitRounds, List.map_append, headed_map_unflag, ih]

/-- The public stop of the game of the squeezes: the last message is flagged. -/
def flagStop (tr : List ((Option M × Bool) × B)) : Bool :=
  tr.getLast?.any fun e => e.1.2

namespace Prover

variable (G : Prover Ω (Fin k → B) M Z) (halt : List (M × (Fin k → B)) → Bool)

/-- The game of the squeezes for a given shadow `sh`. After the squeezes `bs` the prover sends
the message of `G` after the completed rounds if a round starts, and nothing if not, with the
flag `halt` of the transcript of the completed rounds. -/
def squeezeL (ws : List ℕ) (sh : List (Fin k → B)) : Prover Ω B (Option M × Bool) Z where
  msg ω bs :=
    (if atStart ws bs.length then some (G.msg ω (regroup ws sh bs)) else none,
      halt (G.rounds ω [] (regroup ws sh bs)))
  last ω bs := G.last ω (regroup ws sh bs)

/-- **The game of the squeezes.** The private state is the state of `G` and a shadow: one wide
challenge for each round, of which the game reads the blocks that the round does not squeeze. -/
def squeeze (ws : List ℕ) :
    Prover (Ω × (Fin ws.length → Fin k → B)) B (Option M × Bool) Z where
  msg ω bs := (G.squeezeL halt ws (List.ofFn ω.2)).msg ω.1 bs
  last ω bs := (G.squeezeL halt ws (List.ofFn ω.2)).last ω.1 bs

/-- A transcript reads the prover through its messages. -/
theorem rounds_congr {Ω' : Type*} (G₁ : Prover Ω B M Z) (G₂ : Prover Ω' B M Z) (ω₁ : Ω)
    (ω₂ : Ω') (h : ∀ cs, G₁.msg ω₁ cs = G₂.msg ω₂ cs) (pre tail : List B) :
    G₁.rounds ω₁ pre tail = G₂.rounds ω₂ pre tail := by
  induction tail generalizing pre with
  | nil => rfl
  | cons c t ih => rw [rounds, rounds, h, ih]

/-- The transcript of the game of the squeezes is that of `squeezeL` for its shadow. -/
theorem squeeze_rounds (ws : List ℕ) (ω : Ω × (Fin ws.length → Fin k → B))
    (pre tail : List B) :
    (G.squeeze halt ws).rounds ω pre tail =
      (G.squeezeL halt ws (List.ofFn ω.2)).rounds ω.1 pre tail :=
  rounds_congr (G.squeeze halt ws) (G.squeezeL halt ws (List.ofFn ω.2)) ω ω.1 (fun _ => rfl) pre
    tail

/-- The squeezes inside one round: after the squeezes `pre` of the first rounds and `l` more,
with fewer than `w` squeezes in all. -/
theorem squeezeL_rounds_mid (ws₀ ws : List ℕ) (sh₀ sh : List (Fin k → B)) (w : ℕ)
    (s : Fin k → B) (ω : Ω) (pre : List B) (h₁ : ws₀.sum = pre.length)
    (h₂ : sh₀.length = ws₀.length) (v l : List B) (hl : l.length + v.length ≤ w) :
    (G.squeezeL halt (ws₀ ++ w :: ws) (sh₀ ++ s :: sh)).rounds ω (pre ++ l) v =
      if l = [] then headed (G.msg ω (regroup ws₀ sh₀ pre))
          (halt (G.rounds ω [] (regroup ws₀ sh₀ pre))) v
        else v.map fun b => ((none, halt (G.rounds ω [] (regroup ws₀ sh₀ pre))), b) := by
  induction v generalizing l with
  | nil => cases l <;> rfl
  | cons b v ih =>
    have hlw : l.length < w := by simp only [List.length_cons] at hl; omega
    have hre : regroup (ws₀ ++ w :: ws) (sh₀ ++ s :: sh) (pre ++ l) = regroup ws₀ sh₀ pre := by
      rw [regroup_append _ _ _ _ _ _ h₁ h₂, regroup_of_lt _ _ _ _ hlw, List.append_nil]
    have hat : atStart (ws₀ ++ w :: ws) (pre ++ l).length = decide (l.length = 0) := by
      rw [List.length_append, ← h₁, atStart_append, atStart_cons_of_lt _ _ hlw]
    have hmsg : (G.squeezeL halt (ws₀ ++ w :: ws) (sh₀ ++ s :: sh)).msg ω (pre ++ l) =
        (if l = [] then some (G.msg ω (regroup ws₀ sh₀ pre)) else none,
          halt (G.rounds ω [] (regroup ws₀ sh₀ pre))) := by
      change (if atStart (ws₀ ++ w :: ws) (pre ++ l).length = true then _ else _, _) = _
      rw [hre, hat]
      cases l <;> simp
    rw [rounds, hmsg, List.append_assoc,
      ih (l ++ [b]) (by simp only [List.length_append, List.length_cons, List.length_nil] at hl ⊢
                        omega)]
    cases l with
    | nil => simp [headed]
    | cons a l => simp

/-- **The transcript of the squeezes is `splitRounds` of the transcript of the groups.** After
the squeezes `pre` of the first rounds `ws₀`, the squeezes `tail` of the rounds `ws` give the
transcript that `splitRounds` reads from the rounds of `G` on the completed wide challenges. -/
theorem squeezeL_rounds (ws₀ ws : List ℕ) (sh₀ sh : List (Fin k → B)) (ω : Ω)
    (pre tail : List B) (h₁ : ws₀.sum = pre.length) (h₂ : sh₀.length = ws₀.length)
    (h₃ : ws.sum = tail.length) (h₄ : sh.length = ws.length) (hk : ∀ w ∈ ws, w ≤ k) :
    (G.squeezeL halt (ws₀ ++ ws) (sh₀ ++ sh)).rounds ω pre tail =
      splitRounds halt ws (G.rounds ω [] (regroup ws₀ sh₀ pre))
        (G.rounds ω (regroup ws₀ sh₀ pre) (regroup ws sh tail)) := by
  induction ws generalizing ws₀ sh₀ sh pre tail with
  | nil =>
    obtain rfl : tail = [] := List.length_eq_zero_iff.mp h₃.symm
    cases sh <;> rfl
  | cons w ws ih =>
    obtain ⟨s, sh, rfl⟩ := List.exists_cons_of_length_eq_add_one h₄
    rw [List.sum_cons] at h₃
    have hv : (tail.take w).length = w := by rw [List.length_take]; omega
    have hwk : w ≤ k := hk w (List.mem_cons_self ..)
    have htail : tail = tail.take w ++ tail.drop w := (List.take_append_drop w tail).symm
    have hfirst := G.squeezeL_rounds_mid halt ws₀ ws sh₀ sh w s ω pre h₁ h₂ (tail.take w) []
      (by simp [hv])
    simp only [List.append_nil, ↓reduceIte] at hfirst
    have hrest := ih (ws₀ ++ [w]) (sh₀ ++ [s]) sh (pre ++ tail.take w) (tail.drop w)
      (by simp [h₁, hv]) (by simp [h₂]) (by rw [List.length_drop]; omega) (by simpa using h₄)
      fun w' hw' => hk w' (List.mem_cons_of_mem _ hw')
    have hsnoc : regroup (ws₀ ++ [w]) (sh₀ ++ [s]) (pre ++ tail.take w) =
        regroup ws₀ sh₀ pre ++ [fill (tail.take w) s] := by
      rw [regroup_append _ _ _ _ _ _ h₁ h₂]
      have := regroup_cons_append (k := k) w [] s [] (tail.take w) [] hv
      rw [List.append_nil] at this
      rw [this]
      rfl
    rw [List.append_assoc, List.append_assoc, List.singleton_append, List.singleton_append,
      hsnoc] at hrest
    conv_lhs => rw [htail, rounds_append, hfirst, hrest]
    conv_rhs => rw [htail, regroup_cons_append _ _ _ _ _ _ hv, rounds, splitRounds]
    have htk : (List.ofFn (fill (tail.take w) s)).take w = tail.take w := by
      have := take_ofFn_fill (tail.take w) s (by omega)
      rwa [hv] at this
    rw [htk, rounds_snoc]

end Prover

/-! ## The two games keep the same -/

/-- All the rounds are completed when all the squeezes are there. -/
theorem length_regroup (ws : List ℕ) (sh : List (Fin k → B)) (bs : List B)
    (h₁ : ws.sum = bs.length) (h₂ : sh.length = ws.length) :
    (regroup ws sh bs).length = ws.length := by
  induction ws generalizing sh bs with
  | nil => cases sh <;> rfl
  | cons w ws ih =>
    obtain ⟨s, sh, rfl⟩ := List.exists_cons_of_length_eq_add_one h₂
    rw [List.sum_cons] at h₁
    rw [regroup, ite_eq_left_of_eq_true _ _ (eq_true (by omega)), List.length_cons,
      ih sh (bs.drop w) (by rw [List.length_drop]; omega) (by simpa using h₂), List.length_cons]

/-- **What is kept of an attempt, for a test whose passing views of `n` rounds were not
stopped.** `Rounds.Prover.interleaved_passed` with its hypothesis asked of the views of `n`
rounds only. -/
theorem Prover.interleaved_passed_of_length {C : Type*} [Fintype C] [Nonempty C]
    (G : Prover Ω C M Z) (good : View M C Z → Bool) (halt : List (M × C) → Bool) (n : ℕ)
    (hgood : ∀ ω (cs : List C), cs.length = n → good (G.view ω cs) = true →
      ∀ i < cs.length, halt (G.rounds ω [] (cs.take i)) = false) (μ : PMF Ω) :
    (G.interleaved halt n μ).map (passed good) = (G.coinsFirst n μ).map (pass good) := by
  rw [G.interleaved_eq_coinsFirst, Prover.coinsFirst, PMF.map_bind, PMF.map_bind, PMF.map_bind]
  refine congrArg _ (funext fun ω => ?_)
  simp only [PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun cs => passed_truncate fun hg => ?_)
  refine cut_eq_none_iff.mpr fun i hi => ?_
  change i < (G.rounds ω [] (List.ofFn cs)).length at hi
  rw [Prover.length_rounds] at hi
  change halt ([] ++ (G.rounds ω [] (List.ofFn cs)).take i) = false
  rw [List.nil_append, Prover.take_rounds]
  exact hgood ω _ List.length_ofFn hg i hi

section Law

variable (G : Prover Ω (Fin k → B) M Z) (halt : List (M × (Fin k → B)) → Bool)

/-- **The view of the game of the squeezes is `splitView` of the view of the groups.** With all
the squeezes, on the completed wide challenges. -/
theorem Prover.squeeze_view (ws : List ℕ) (hk : ∀ w ∈ ws, w ≤ k) (ω : Ω)
    (sh : Fin ws.length → Fin k → B) (bs : List B) (hbs : ws.sum = bs.length) :
    (G.squeeze halt ws).view (ω, sh) bs =
      splitView halt ws (G.view ω (regroup ws (List.ofFn sh) bs)) := by
  refine Prod.ext ?_ rfl
  change (G.squeeze halt ws).rounds (ω, sh) [] bs = _
  rw [squeeze_rounds]
  exact G.squeezeL_rounds halt [] ws [] (List.ofFn sh) ω [] bs rfl rfl hbs
    (by rw [List.length_ofFn]) hk

/-- A run of the game of the squeezes has no flagged message if the stop `halt` holds of no
transcript of its completed rounds. -/
theorem Prover.squeeze_flagStop_eq_false (ws : List ℕ)
    (ω : Ω × (Fin ws.length → Fin k → B)) (bs : List B)
    (hno : ∀ i ≤ (regroup ws (List.ofFn ω.2) bs).length,
      halt (G.rounds ω.1 [] ((regroup ws (List.ofFn ω.2) bs).take i)) = false)
    (i : ℕ) (hi : i ≤ bs.length) :
    flagStop ((G.squeeze halt ws).rounds ω [] (bs.take i)) = false := by
  cases i with
  | zero => rfl
  | succ j =>
    have hj : j < bs.length := hi
    have htake : bs.take (j + 1) = bs.take j ++ [bs[j]] := by
      rw [List.take_succ_eq_append_getElem hj]
    rw [htake, rounds_snoc]
    simp only [flagStop, List.getLast?_append, List.getLast?_singleton, Option.some_or,
      Option.any_some]
    change halt (G.rounds ω.1 [] (regroup ws (List.ofFn ω.2) (bs.take j))) = false
    rw [List.prefix_iff_eq_take.mp (regroup_take_prefix ws (List.ofFn ω.2) bs j)]
    exact hno _ (regroup_take_prefix ws (List.ofFn ω.2) bs j).length_le

variable [Fintype B] [Nonempty B]

/-- **The game of the squeezes keeps what the game of the groups keeps.** Let `gS` test a view
of the squeezes and `gG` a view of the groups, with `gS` of `splitView` of a view being `gG` of
the view (`hsplit`). Let a view of `G` that passes `gG` belong to a run that `halt` did not
stop (`hgood`), and let no width exceed `k`. Then what is kept of an attempt of the game of the
squeezes, with a uniform shadow and the stop on a flagged message, has the law of `splitView`
of what is kept of an attempt of `G`. The completed wide challenges are uniform
(`regroup_uniform`), and the transcript of the squeezes is read from the transcript of the
groups (`Prover.squeezeL_rounds`). -/
theorem Prover.squeeze_passed_of_view (ws : List ℕ) (hk : ∀ w ∈ ws, w ≤ k)
    (gG : View M (Fin k → B) Z → Bool) (gS : View (Option M × Bool) B Z → Bool)
    (hsplit : ∀ ω (cs : List (Fin k → B)), cs.length = ws.length →
      gS (splitView halt ws (G.view ω cs)) = gG (G.view ω cs))
    (hgood : ∀ ω (cs : List (Fin k → B)), cs.length = ws.length → gG (G.view ω cs) = true →
      ∀ i ≤ cs.length, halt (G.rounds ω [] (cs.take i)) = false) (μ : PMF Ω) :
    ((G.squeeze halt ws).interleaved flagStop ws.sum
        (prodLaw μ (uniform (Fin ws.length → Fin k → B)))).map (passed gS) =
      ((G.interleaved halt ws.length μ).map (passed gG)).map
        (Option.map (splitView halt ws)) := by
  have hS : ∀ (ω : Ω × (Fin ws.length → Fin k → B)) (bs : List B), bs.length = ws.sum →
      gS ((G.squeeze halt ws).view ω bs) = true →
      ∀ i < bs.length, flagStop ((G.squeeze halt ws).rounds ω [] (bs.take i)) = false := by
    rintro ⟨ω, sh⟩ bs hlen hg i hi
    have hl := length_regroup ws (List.ofFn sh) bs hlen.symm List.length_ofFn
    rw [G.squeeze_view halt ws hk ω sh bs hlen.symm, hsplit _ _ hl] at hg
    exact G.squeeze_flagStop_eq_false halt ws (ω, sh) bs (hgood ω _ hl hg) i hi.le
  rw [(G.squeeze halt ws).interleaved_passed_of_length gS flagStop ws.sum hS,
    G.interleaved_passed_of_length gG halt ws.length
      (fun ω cs hlen hg i hi => hgood ω cs hlen hg i hi.le)]
  rw [coinsFirst, coinsFirst, prodLaw_bind, PMF.map_bind, PMF.map_bind, PMF.map_bind]
  refine congrArg _ (funext fun ω => ?_)
  -- On the same randomness the view of the squeezes is `splitView` of the view of the groups.
  have hview (sh : Fin ws.length → Fin k → B) (bs : Fin ws.sum → B) :
      pass gS ((G.squeeze halt ws).view (ω, sh) (List.ofFn bs)) =
        (pass gG (G.view ω (regroup ws (List.ofFn sh) (List.ofFn bs)))).map
          (splitView halt ws) := by
    have hl := length_regroup ws (List.ofFn sh) (List.ofFn bs) List.length_ofFn.symm
      List.length_ofFn
    rw [G.squeeze_view halt ws hk ω sh _ List.length_ofFn.symm]
    simp only [pass, hsplit ω _ hl]
    split_ifs <;> rfl
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, hview]
  have h := congrArg (PMF.map fun cs => (pass gG (G.view ω cs)).map
    (splitView halt ws)) (regroup_uniform (k := k) (B := B) ws)
  rw [PMF.map_bind] at h
  simpa only [PMF.map_comp, Function.comp_def] using h

/-- **A simulator of the game of the groups simulates the game of the squeezes.** If what is
kept of an attempt of `G` is within `ε` of `sim`, what is kept of an attempt of the game of the
squeezes is within `ε` of `sim` read by `splitView`. Conditional on `hsplit`, `hgood` and `hk`
as in `Prover.squeeze_passed_of_view`. The prover of the game of the squeezes has a uniform
shadow in its state (module docstring, `§ What the shadow is`). -/
theorem Prover.squeeze_successOnly_hvzk_error_bound (ws : List ℕ) (hk : ∀ w ∈ ws, w ≤ k)
    (gG : View M (Fin k → B) Z → Bool) (gS : View (Option M × Bool) B Z → Bool)
    (hsplit : ∀ ω (cs : List (Fin k → B)), cs.length = ws.length →
      gS (splitView halt ws (G.view ω cs)) = gG (G.view ω cs))
    (hgood : ∀ ω (cs : List (Fin k → B)), cs.length = ws.length → gG (G.view ω cs) = true →
      ∀ i ≤ cs.length, halt (G.rounds ω [] (cs.take i)) = false) (μ : PMF Ω)
    {sim : PMF (Option (View M (Fin k → B) Z))} {ε : ℝ≥0∞}
    (h : EventClose ((G.interleaved halt ws.length μ).map (passed gG)) sim ε) :
    EventClose
      (((G.squeeze halt ws).interleaved flagStop ws.sum
        (prodLaw μ (uniform (Fin ws.length → Fin k → B)))).map (passed gS))
      (sim.map (Option.map (splitView halt ws))) ε := by
  rw [G.squeeze_passed_of_view halt ws hk gG gS hsplit hgood μ]
  exact h.map _

end Law

end PQZcash.Hinoki.ZK.Rounds
