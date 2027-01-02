module

public import PQZcash.Hinoki.ZK.Blake2sOpenBridge
public import PQZcash.Hinoki.ZK.WorkSchedule

@[expose] public section

/-!
# A loop of squeezes at the end of a stage

The Rust draws the opened positions of a level by a loop: it squeezes a field element until the
squeezes hold `count` distinct positions (`pcs/beep/mod.rs:687-693`). The number of squeezes is
not fixed. The bridge of `Blake2sOpenBridge.lean` is for a game in rounds with a fixed number of
rounds in each stage: its stop rules end a chain only when the attempt fails, and its
comparison with the interleaved game is on whole tapes.

This file treats a stage whose last rounds are such a loop. The game in rounds `G` has `n₂`
rounds in the second stage and `n₃` in the third: the loop of each stage is given as many
rounds as its cap allows. The hashed prover of this file stops the chain of a stage as soon as
a public rule `d₂` (or `d₃`) holds of the blocks of the stage, and goes on. So on a passing run
its tapes are cut.

## The comparison

* The prover needs the messages of `G` after the stage, and they read `n₂` blocks. It has
  squeezed fewer. It completes the blocks of the stage from a shadow tape in its private state
  (`completeTape`). `loopProver₃` is `blake2sProver₃` with these messages, and `loopRules` are
  its stop rules.
* A tape that follows a uniform tape up to a stopping time and an independent uniform tape
  after it is uniform: the swap of the two tapes after the stopping time is a bijection
  (`mixAt_uniform`). So the completed tapes are uniform.
* `forget_openViewOf_loop`: on the same randomness, what `forgetView` keeps of the view of the
  prover with the loop is `compress` of what it keeps of the view of the prover of
  `Blake2sOpenBridge.lean` on the completed tapes. `compress` cuts the messages and the blocks of
  the second and third stage of a view at the stop. It is a public function of the view.
* `openView_loop_forget_eq`: the same for the laws.

## The cap

A chain has a tape of fixed length, so the loop has a cap: `n₂` minus the rounds before the
loop. If the cap is reached and `d₂` does not hold, the attempt goes on as the game `G` does on
the whole tape. Whether it then passes is decided by the public test `good` of `G`. The Rust
has no cap. `PositionsLoopLaw.lean` bounds the probability that the cap is reached.

## What is not covered

* A loop that is not at the end of a stage, as the rejection loops of `Fq2::sample`
  (`fp64_field.rs:124-132`) and of the fingerprint primes.
* That the messages of `G` after a stage do not read the shadow. It holds when `G` reads of the
  blocks of the loop only those before the stop. Nothing here assumes it.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp PQZcash.Fields CompPoly
open MeasureTheory
open scoped ENNReal

/-! ## The blocks that a chain consumes -/

section Cut

variable {B : Type}

/-- The stop rule holds of no proper prefix of the consumed blocks. -/
theorem cutTape_running (d : List B → Bool) (l : List B) {i : ℕ}
    (hi : i < (cutTape d l).length) : d (l.take i) = false := by
  rw [cutTape, List.length_take] at hi
  have hi' : i < haltLen d [] l := by omega
  have h := haltLen_running d [] l i hi'
  rwa [List.nil_append] at h

/-- The consumed blocks are first blocks of the tape. -/
theorem cutTape_prefix (d : List B → Bool) (l : List B) : cutTape d l <+: l := by
  rw [cutTape]
  exact List.take_prefix _ _

/-- First blocks of a tape, cut and put together again. -/
theorem take_append_drop_of_prefix {c l : List B} (hp : c <+: l) {i : ℕ} (hi : i ≤ c.length) :
    l.take i ++ c.drop i = c := by
  obtain ⟨t, rfl⟩ := hp
  rw [List.take_append_of_le_length hi, List.take_append_drop]

/-- The consumed blocks are the first prefix of which the stop rule holds, or the tape. -/
theorem cutTape_eq_take (d : List B → Bool) (l : List B) {t : ℕ} (ht : t ≤ l.length)
    (h₁ : ∀ i < t, d (l.take i) = false) (h₂ : d (l.take t) = true ∨ t = l.length) :
    cutTape d l = l.take t := by
  have hlen : (cutTape d l).length = haltLen d [] l := by
    rw [cutTape, List.length_take]
    exact Nat.min_eq_left (haltLen_le d [] l)
  have hle : haltLen d [] l ≤ l.length := haltLen_le d [] l
  rcases Nat.lt_trichotomy (haltLen d [] l) t with h | h | h
  · exfalso
    rcases cutTape_eq_or d l with e | e
    · have := congrArg List.length e
      omega
    · rw [cutTape, h₁ _ h] at e
      cases e
  · rw [cutTape, h]
  · exfalso
    have hrun := cutTape_running d l (i := t) (by omega)
    rcases h₂ with e | e
    · rw [hrun] at e
      cases e
    · omega

/-- One chain with a stop of the attempt `h` and a stop of the loop `d`: if `h` holds of no
prefix of the blocks that the chain with both stops consumes, these are the blocks that the
chain with the stop of the loop consumes. -/
theorem cutTape_or_of_left (h d : List B → Bool) (l : List B)
    (hh : ∀ i ≤ (cutTape (fun bs => h bs || d bs) l).length, h (l.take i) = false) :
    cutTape (fun bs => h bs || d bs) l = cutTape d l := by
  have hc := List.prefix_iff_eq_take.mp (cutTape_prefix (fun bs => h bs || d bs) l)
  rw [hc]
  refine (cutTape_eq_take d l (cutTape_length_le _ l) (fun i hi => ?_) ?_).symm
  · have := cutTape_running (fun bs => h bs || d bs) l hi
    exact (Bool.or_eq_false_iff.mp this).2
  · rcases cutTape_eq_or (fun bs => h bs || d bs) l with e | e
    · exact Or.inr (congrArg List.length e)
    · rw [hc, hh _ le_rfl, Bool.false_or] at e
      exact Or.inl e

/-- The other direction: if `h` holds of no prefix of the blocks that the chain with the stop
of the loop consumes, the chain with both stops consumes the same blocks. -/
theorem cutTape_or_of_right (h d : List B → Bool) (l : List B)
    (hh : ∀ i ≤ (cutTape d l).length, h (l.take i) = false) :
    cutTape (fun bs => h bs || d bs) l = cutTape d l := by
  have hc := List.prefix_iff_eq_take.mp (cutTape_prefix d l)
  rw [hc]
  refine cutTape_eq_take _ l (cutTape_length_le _ l) (fun i hi => ?_) ?_
  · rw [hh i hi.le, cutTape_running d l hi]
    rfl
  · rcases cutTape_eq_or d l with e | e
    · exact Or.inr (congrArg List.length e)
    · left
      rw [← hc, e, Bool.or_true]

/-- The tape `x` up to position `t` and the tape `y` after it. -/
def mixAt {n : ℕ} (t : ℕ) (x y : Fin n → B) : Fin n → B :=
  fun j => if (j : ℕ) < t then x j else y j

/-- The mixed tape as a list: the first `t` blocks of `x`, then `y` from position `t` on. This is
how `completeTape_cutTape` matches the list form of a completed tape. -/
theorem ofFn_mixAt {n : ℕ} (t : ℕ) (x y : Fin n → B) :
    List.ofFn (mixAt t x y) = (List.ofFn x).take t ++ (List.ofFn y).drop t := by
  refine List.ext_getElem? fun i => ?_
  by_cases hi : i < n
  · by_cases hit : i < t
    · rw [List.getElem?_append_left (by rw [List.length_take, List.length_ofFn]; omega),
        List.getElem?_take_of_lt hit]
      simp [hi, mixAt, hit]
    · rw [List.getElem?_append_right (by rw [List.length_take, List.length_ofFn]; omega),
        List.getElem?_drop, List.length_take, List.length_ofFn]
      have e : t + (i - min t n) = i := by omega
      simp [hi, mixAt, hit, e]
  · rw [List.getElem?_eq_none (by rw [List.length_ofFn]; omega),
      List.getElem?_eq_none (by
        rw [List.length_append, List.length_take, List.length_drop, List.length_ofFn,
          List.length_ofFn]
        omega)]

/-- The first blocks of two tapes that agree there. -/
theorem take_ofFn_congr {n : ℕ} {x y : Fin n → B} {t : ℕ}
    (h : ∀ j : Fin n, (j : ℕ) < t → x j = y j) {i : ℕ} (hi : i ≤ t) :
    (List.ofFn x).take i = (List.ofFn y).take i := by
  refine List.ext_getElem (by simp) fun j h₁ h₂ => ?_
  rw [List.length_take, List.length_ofFn] at h₁
  rw [List.getElem_take, List.getElem_take, List.getElem_ofFn, List.getElem_ofFn]
  exact h ⟨j, by omega⟩ (by change j < t; omega)

/-- The number of blocks that a chain with the stop rule `d` consumes from a tape. -/
def cutLen {n : ℕ} (d : List B → Bool) (b : Fin n → B) : ℕ := (cutTape d (List.ofFn b)).length

/-- A chain consumes at most the `n` blocks of its tape. -/
theorem cutLen_le {n : ℕ} (d : List B → Bool) (b : Fin n → B) : cutLen d b ≤ n := by
  have h := cutTape_length_le d (List.ofFn b)
  rwa [List.length_ofFn] at h

/-- The blocks that a chain consumes from a tape are its first `cutLen d b` blocks. Used to
rewrite consumed blocks as a prefix in `cutLen_congr` and `completeTape_cutTape`. -/
theorem cutTape_ofFn {n : ℕ} (d : List B → Bool) (b : Fin n → B) :
    cutTape d (List.ofFn b) = (List.ofFn b).take (cutLen d b) :=
  List.prefix_iff_eq_take.mp (cutTape_prefix d (List.ofFn b))

/-- **The number of consumed blocks is a stopping time.** A tape that agrees with `b` on the
blocks that the chain consumes from `b` has the same number of consumed blocks. -/
theorem cutLen_congr {n : ℕ} (d : List B → Bool) (b b' : Fin n → B)
    (h : ∀ j : Fin n, (j : ℕ) < cutLen d b → b j = b' j) : cutLen d b' = cutLen d b := by
  have hle := cutLen_le d b
  have hcut : cutTape d (List.ofFn b') = (List.ofFn b').take (cutLen d b) := by
    refine cutTape_eq_take d _ (by rw [List.length_ofFn]; exact hle) (fun i hi => ?_) ?_
    · rw [← take_ofFn_congr h hi.le]
      exact cutTape_running d _ hi
    · rw [← take_ofFn_congr h le_rfl, ← cutTape_ofFn, List.length_ofFn]
      rcases cutTape_eq_or d (List.ofFn b) with e | e
      · right
        have := congrArg List.length e
        rw [List.length_ofFn] at this
        exact this
      · exact Or.inl e
  rw [cutLen, hcut, List.length_take, List.length_ofFn]
  exact Nat.min_eq_left hle

/-- The blocks `b` of a stage, completed to the length of the tape by the shadow tape `s`. -/
def completeTape {n : ℕ} (s : Fin n → B) (b : List B) : List B :=
  b ++ (List.ofFn s).drop b.length

/-- The completed blocks, cut after the first `i` blocks of the tape, when the consumed blocks
`c` are first blocks of the tape `l`. -/
theorem completeTape_of_prefix {n : ℕ} (s : Fin n → B) {c l : List B} (hp : c <+: l)
    {i : ℕ} (hi : i ≤ c.length) :
    completeTape s c = l.take i ++ (c.drop i ++ (List.ofFn s).drop c.length) := by
  rw [← List.append_assoc, take_append_drop_of_prefix hp hi]
  rfl

/-- The blocks that the loop consumes from a tape, completed by the shadow tape, are the tape
that follows the first up to the stop and the shadow after it. -/
theorem completeTape_cutTape {n : ℕ} (d : List B → Bool) (b s : Fin n → B) :
    completeTape s (cutTape d (List.ofFn b)) = List.ofFn (mixAt (cutLen d b) b s) := by
  rw [ofFn_mixAt, completeTape, cutTape_ofFn]
  congr 2
  rw [List.length_take, List.length_ofFn]
  exact Nat.min_eq_left (cutLen_le d b)

/-- The loop consumes from the completed tape as many blocks as from the tape. -/
theorem cutTape_completeTape {n : ℕ} (d : List B → Bool) (b s : Fin n → B) :
    (cutTape d (completeTape s (cutTape d (List.ofFn b)))).length =
      (cutTape d (List.ofFn b)).length := by
  rw [completeTape_cutTape]
  exact cutLen_congr d b _ fun j hj => by simp [mixAt, hj]

/-- **Three chains with a loop at the end of the last two, against three chains on the
completed tapes.** `view` is a view on three lists of blocks, `halt` the stop of the attempt and
`trim` a cut of a view. Let a passing view belong to blocks of which no prefix stops the
attempt (`hgood`), and let `good` not read what `trim` cuts (`htrim`). Let `c₁`, `c₂`, `c₃` be
the blocks that the three chains consume, when the last two also stop on `d₂` and `d₃`. Then
`forgetView good` keeps of the cut view on the consumed blocks, completed by the shadow tapes,
the cut of what it keeps of the view on the first tape and the blocks that the loops consume
from the two others, completed by the shadow tapes. -/
theorem forget_cut_loop {V : Type} {n₂ n₃ : ℕ} (good : V → Bool)
    (view : List B → List B → List B → V) (trim : ℕ → ℕ → V → V) (halt : List B → Bool)
    (hgood : ∀ c₁ c₂ c₃, good (view c₁ c₂ c₃) = true →
      ∀ X Y : List B, X ++ Y = c₁ ++ c₂ ++ c₃ → halt X = false)
    (htrim : ∀ a c v, good (trim a c v) = good v) (d₂ d₃ : List B → Bool)
    (s₂ : Fin n₂ → B) (s₃ : Fin n₃ → B) (B₁ B₂ B₃ c₁ c₂ c₃ : List B)
    (hc₁ : cutTape halt B₁ = c₁)
    (hc₂ : cutTape (fun bs => halt (c₁ ++ bs) || d₂ bs) B₂ = c₂)
    (hc₃ : cutTape (fun bs => halt (c₁ ++ completeTape s₂ c₂ ++ bs) || d₃ bs) B₃ = c₃) :
    forgetView good
        (trim c₂.length c₃.length (view c₁ (completeTape s₂ c₂) (completeTape s₃ c₃))) =
      (forgetView good (view B₁ (completeTape s₂ (cutTape d₂ B₂))
        (completeTape s₃ (cutTape d₃ B₃)))).map
          (trim (cutTape d₂ B₂).length (cutTape d₃ B₃).length) := by
  have hp₂ : c₂ <+: B₂ := hc₂ ▸ cutTape_prefix _ B₂
  have hp₃ : c₃ <+: B₃ := hc₃ ▸ cutTape_prefix _ B₃
  -- If the view on the completed tapes passes, the chains consume what the loops consume.
  have hfull : good (view B₁ (completeTape s₂ (cutTape d₂ B₂))
        (completeTape s₃ (cutTape d₃ B₃))) = true →
      c₁ = B₁ ∧ c₂ = cutTape d₂ B₂ ∧ c₃ = cutTape d₃ B₃ := by
    intro hg
    have h := hgood _ _ _ hg
    have e₁ : c₁ = B₁ := by
      rw [← hc₁]
      refine cutTape_eq_self _ _ fun i _ => h (B₁.take i) (B₁.drop i ++
        completeTape s₂ (cutTape d₂ B₂) ++ completeTape s₃ (cutTape d₃ B₃)) ?_
      rw [← List.append_assoc, ← List.append_assoc, List.take_append_drop]
    have e₂ : c₂ = cutTape d₂ B₂ := by
      rw [← hc₂, e₁]
      refine cutTape_or_of_right (fun bs => halt (B₁ ++ bs)) d₂ B₂ fun i hi => ?_
      refine h (B₁ ++ B₂.take i) (((cutTape d₂ B₂).drop i ++
        (List.ofFn s₂).drop (cutTape d₂ B₂).length) ++ completeTape s₃ (cutTape d₃ B₃)) ?_
      rw [completeTape_of_prefix s₂ (cutTape_prefix d₂ B₂) hi]
      simp only [List.append_assoc]
    have e₃ : c₃ = cutTape d₃ B₃ := by
      rw [← hc₃, e₁, e₂]
      refine cutTape_or_of_right
        (fun bs => halt (B₁ ++ completeTape s₂ (cutTape d₂ B₂) ++ bs)) d₃ B₃ fun i hi => ?_
      refine h (B₁ ++ completeTape s₂ (cutTape d₂ B₂) ++ B₃.take i)
        ((cutTape d₃ B₃).drop i ++ (List.ofFn s₃).drop (cutTape d₃ B₃).length) ?_
      rw [completeTape_of_prefix s₃ (cutTape_prefix d₃ B₃) hi]
      simp only [List.append_assoc]
    exact ⟨e₁, e₂, e₃⟩
  -- If the view on the completed consumed blocks passes, the same.
  have hcut : good (view c₁ (completeTape s₂ c₂) (completeTape s₃ c₃)) = true →
      c₁ = B₁ ∧ c₂ = cutTape d₂ B₂ ∧ c₃ = cutTape d₃ B₃ := by
    intro hg
    have h := hgood _ _ _ hg
    have e₁ : c₁ = B₁ := by
      rcases cutTape_eq_or halt B₁ with e | e
      · rw [← hc₁, e]
      · rw [hc₁] at e
        have := h c₁ _ (List.append_assoc _ _ _).symm
        exact absurd (e.symm.trans this) (by simp)
    have e₂ : c₂ = cutTape d₂ B₂ := by
      rw [← hc₂]
      refine cutTape_or_of_left (fun bs => halt (c₁ ++ bs)) d₂ B₂ fun i hi => ?_
      have hi' : i ≤ c₂.length := by rw [← hc₂]; exact hi
      refine h (c₁ ++ B₂.take i) ((c₂.drop i ++ (List.ofFn s₂).drop c₂.length) ++
        completeTape s₃ c₃) ?_
      rw [completeTape_of_prefix s₂ hp₂ hi']
      simp only [List.append_assoc]
    have e₃ : c₃ = cutTape d₃ B₃ := by
      rw [← hc₃]
      refine cutTape_or_of_left (fun bs => halt (c₁ ++ completeTape s₂ c₂ ++ bs)) d₃ B₃
        fun i hi => ?_
      have hi' : i ≤ c₃.length := by rw [← hc₃]; exact hi
      refine h (c₁ ++ completeTape s₂ c₂ ++ B₃.take i)
        (c₃.drop i ++ (List.ofFn s₃).drop c₃.length) ?_
      rw [completeTape_of_prefix s₃ hp₃ hi']
      simp only [List.append_assoc]
    exact ⟨e₁, e₂, e₃⟩
  by_cases hg : good (view B₁ (completeTape s₂ (cutTape d₂ B₂))
      (completeTape s₃ (cutTape d₃ B₃))) = true
  · obtain ⟨e₁, e₂, e₃⟩ := hfull hg
    rw [e₁, e₂, e₃]
    simp only [forgetView, htrim, hg, ↓reduceIte, Option.map_some]
  · have hg' : ¬ good (view c₁ (completeTape s₂ c₂) (completeTape s₃ c₃)) = true := by
      intro hgc
      obtain ⟨e₁, e₂, e₃⟩ := hcut hgc
      rw [e₁, e₂, e₃] at hgc
      exact hg hgc
    simp only [forgetView, htrim, hg, hg', Bool.false_eq_true, ↓reduceIte, Option.map_none]

/-- Two functions that agree on a view agree on what is kept of it. -/
theorem forgetView_map_congr {V W : Type} (good : V → Bool) (v : V) {f g : V → W}
    (h : f v = g v) : (forgetView good v).map f = (forgetView good v).map g := by
  unfold forgetView
  split_ifs
  · rw [Option.map_some, Option.map_some, h]
  · rfl

section Uniform

variable [Fintype B] [Nonempty B] {n : ℕ}

/-- The swap of two tapes after the position `T` of the first. -/
def swapTail (T : (Fin n → B) → ℕ) (p : (Fin n → B) × (Fin n → B)) :
    (Fin n → B) × (Fin n → B) :=
  (mixAt (T p.1) p.1 p.2, mixAt (T p.1) p.2 p.1)

omit [Fintype B] [Nonempty B] in
/-- Swapping the tails twice is the identity when `T` is a stopping time (`hT`): the first mixed
tape agrees with the first tape before `T`, so it has the same `T`. This makes `swapTail` a
permutation of pairs of tapes in `mixAt_uniform`. -/
theorem swapTail_involutive (T : (Fin n → B) → ℕ)
    (hT : ∀ b b' : Fin n → B, (∀ j : Fin n, (j : ℕ) < T b → b j = b' j) → T b' = T b) :
    Function.Involutive (swapTail T) := by
  rintro ⟨b, s⟩
  have hTm : T (mixAt (T b) b s) = T b := hT b _ fun j hj => by simp [mixAt, hj]
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · by_cases h : (j : ℕ) < T b
    · simp [swapTail, mixAt, hTm, h]
    · simp [swapTail, mixAt, hTm, h]
  · by_cases h : (j : ℕ) < T b
    · simp [swapTail, mixAt, hTm, h]
    · simp [swapTail, mixAt, hTm, h]

/-- **A tape completed after a stopping time by a uniform tape is uniform.** Let `T` be a
stopping time: it reads of a tape only the blocks before `T`. For a uniform tape `b` and an
independent uniform tape `s`, the tape that is `b` before `T b` and `s` after it is uniform. -/
theorem mixAt_uniform (T : (Fin n → B) → ℕ)
    (hT : ∀ b b' : Fin n → B, (∀ j : Fin n, (j : ℕ) < T b → b j = b' j) → T b' = T b) :
    ((uniform (Fin n → B)).bind fun s =>
      (uniform (Fin n → B)).map fun b => mixAt (T b) b s) = uniform (Fin n → B) := by
  have h₁ : ((uniform (Fin n → B)).bind fun s =>
      (uniform (Fin n → B)).map fun b => mixAt (T b) b s) =
      ((uniform ((Fin n → B) × (Fin n → B))).map (swapTail T)).map Prod.fst := by
    rw [uniform_prod_swap, PMF.map_bind, PMF.map_bind]
    refine congrArg _ (funext fun s => ?_)
    rw [PMF.map_comp, PMF.map_comp]
    rfl
  have h₂ : (uniform ((Fin n → B) × (Fin n → B))).map (swapTail T) =
      uniform ((Fin n → B) × (Fin n → B)) :=
    map_uniform_equiv (swapTail_involutive T hT).toPerm
  have h₃ (a : Fin n → B) : (uniform (Fin n → B)).map (fun _ => a) = PMF.pure a :=
    PMF.map_const _ _
  rw [h₁, h₂, uniform_prod, PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def, h₃, PMF.bind_pure]

/-- `mixAt_uniform` under a continuation. -/
theorem bind_mixAt_uniform {γ : Type*} (T : (Fin n → B) → ℕ)
    (hT : ∀ b b' : Fin n → B, (∀ j : Fin n, (j : ℕ) < T b → b j = b' j) → T b' = T b)
    (f : (Fin n → B) → PMF γ) :
    ((uniform (Fin n → B)).bind fun s =>
      (uniform (Fin n → B)).bind fun b => f (mixAt (T b) b s)) = (uniform (Fin n → B)).bind f := by
  have h : (((uniform (Fin n → B)).bind fun s =>
      (uniform (Fin n → B)).map fun b => mixAt (T b) b s).bind f) = (uniform (Fin n → B)).bind f :=
    congrArg (PMF.bind · f) (mixAt_uniform T hT)
  simpa only [PMF.bind_bind, PMF.bind_map, Function.comp_def] using h

/-- `mixAt_uniform` under a function. -/
theorem map_mixAt_uniform {γ : Type*} (T : (Fin n → B) → ℕ)
    (hT : ∀ b b' : Fin n → B, (∀ j : Fin n, (j : ℕ) < T b → b j = b' j) → T b' = T b)
    (f : (Fin n → B) → γ) :
    ((uniform (Fin n → B)).bind fun s =>
      (uniform (Fin n → B)).map fun b => f (mixAt (T b) b s)) = (uniform (Fin n → B)).map f := by
  have h : (((uniform (Fin n → B)).bind fun s =>
      (uniform (Fin n → B)).map fun b => mixAt (T b) b s).map f) = (uniform (Fin n → B)).map f :=
    congrArg (PMF.map f) (mixAt_uniform T hT)
  simpa only [PMF.map_bind, PMF.map_comp, Function.comp_def] using h

/-- **Three uniform tapes of which two are completed after a stopping time are three uniform
tapes.** For stopping times `T₂` and `T₃` and independent uniform shadow tapes. -/
theorem loopTapes_map {γ : Type*} {n₁ n₂ n₃ : ℕ} (T₂ : (Fin n₂ → B) → ℕ)
    (T₃ : (Fin n₃ → B) → ℕ)
    (hT₂ : ∀ b b' : Fin n₂ → B, (∀ j : Fin n₂, (j : ℕ) < T₂ b → b j = b' j) → T₂ b' = T₂ b)
    (hT₃ : ∀ b b' : Fin n₃ → B, (∀ j : Fin n₃, (j : ℕ) < T₃ b → b j = b' j) → T₃ b' = T₃ b)
    (f : (Fin n₁ → B) → (Fin n₂ → B) → (Fin n₃ → B) → γ) :
    ((uniform (Fin n₂ → B)).bind fun s₂ => (uniform (Fin n₃ → B)).bind fun s₃ =>
      (openTapes B n₁ n₂ n₃).map fun b =>
        f b.1 (mixAt (T₂ b.2.1) b.2.1 s₂) (mixAt (T₃ b.2.2) b.2.2 s₃)) =
      (openTapes B n₁ n₂ n₃).map fun b => f b.1 b.2.1 b.2.2 := by
  simp only [openTapes, PMF.map_bind, PMF.map_comp, Function.comp_def]
  calc ((uniform (Fin n₂ → B)).bind fun s₂ => (uniform (Fin n₃ → B)).bind fun s₃ =>
        (uniform (Fin n₁ → B)).bind fun b₁ => (uniform (Fin n₂ → B)).bind fun b₂ =>
          (uniform (Fin n₃ → B)).map fun b₃ =>
            f b₁ (mixAt (T₂ b₂) b₂ s₂) (mixAt (T₃ b₃) b₃ s₃))
      = ((uniform (Fin n₂ → B)).bind fun s₂ => (uniform (Fin n₁ → B)).bind fun b₁ =>
          (uniform (Fin n₂ → B)).bind fun b₂ => (uniform (Fin n₃ → B)).bind fun s₃ =>
            (uniform (Fin n₃ → B)).map fun b₃ =>
              f b₁ (mixAt (T₂ b₂) b₂ s₂) (mixAt (T₃ b₃) b₃ s₃)) := by
        refine congrArg _ (funext fun s₂ => ?_)
        rw [PMF.bind_comm]
        refine congrArg _ (funext fun b₁ => ?_)
        rw [PMF.bind_comm]
    _ = ((uniform (Fin n₁ → B)).bind fun b₁ => (uniform (Fin n₂ → B)).bind fun s₂ =>
          (uniform (Fin n₂ → B)).bind fun b₂ => (uniform (Fin n₃ → B)).bind fun s₃ =>
            (uniform (Fin n₃ → B)).map fun b₃ =>
              f b₁ (mixAt (T₂ b₂) b₂ s₂) (mixAt (T₃ b₃) b₃ s₃)) := PMF.bind_comm _ _ _
    _ = _ := by
        refine congrArg _ (funext fun b₁ => ?_)
        have h₃ (x : Fin n₂ → B) : ((uniform (Fin n₃ → B)).bind fun s₃ =>
            (uniform (Fin n₃ → B)).map fun b₃ => f b₁ x (mixAt (T₃ b₃) b₃ s₃)) =
            (uniform (Fin n₃ → B)).map (f b₁ x) := map_mixAt_uniform T₃ hT₃ (f b₁ x)
        simp only [h₃]
        exact bind_mixAt_uniform T₂ hT₂ fun x => (uniform (Fin n₃ → B)).map (f b₁ x)

end Uniform

end Cut

/-! ## The prover with the loop -/

section Loop

variable {M Z Ω : Type} {h₁ h₂ : ℕ}

/-- A view with the messages and the blocks of the second stage cut after `a` rounds and those
of the third stage after `c` rounds. -/
def Blake2sView₃.trim (a c : ℕ) (v : Blake2sView₃ h₁ h₂) : Blake2sView₃ h₁ h₂ :=
  { msgs₁ := v.msgs₁
    coins₁ := v.coins₁
    msgs₂ := v.msgs₂.take a
    coins₂ := v.coins₂.take a
    opened := v.opened
    rows := v.rows
    opened₁ := v.opened₁
    rows₁ := v.rows₁
    msgs₃ := v.msgs₃.take c
    coins₃ := v.coins₃.take c }

/-- A view cut where the rules `d₂` and `d₃` stop the chains of the second and third stage. It
reads the blocks of the view only. -/
def compressView (d₂ d₃ : List Block → Bool) (v : Blake2sView₃ h₁ h₂) : Blake2sView₃ h₁ h₂ :=
  v.trim (cutTape d₂ v.coins₂).length (cutTape d₃ v.coins₃).length

/-- `compressView` is `trim` at the numbers of blocks that the two stop rules consume. Stated
with the two numbers abstracted, so that `forget_openViewOf_loop` can supply them from
`cutTape_completeTape`. -/
theorem compressView_eq_trim (d₂ d₃ : List Block → Bool) (v : Blake2sView₃ h₁ h₂) {a c : ℕ}
    (ha : (cutTape d₂ v.coins₂).length = a) (hc : (cutTape d₃ v.coins₃).length = c) :
    compressView d₂ d₃ v = v.trim a c := by
  subst ha hc
  rfl

/-- The messages of the first blocks of a chain. -/
theorem msgsFrom_append_take (msg : List Block → List UInt8) (pre l t : List Block) :
    (msgsFrom msg pre (l ++ t)).take l.length = msgsFrom msg pre l := by
  induction l generalizing pre with
  | nil => simp [msgsFrom]
  | cons b l ih => simp [msgsFrom, ih]

variable (ser serO : M → List UInt8)
  (opened₁R : List (M × Block) → List (M × Block) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)))
  (openedR : List (M × Block) → List (M × Block) → List (M × Block) → Z →
    Finset (Fin (2 ^ h₁ + 2 ^ h₂)))
  (rowR : List (M × Block) → List (M × Block) → List (M × Block) → Z →
    Fin (2 ^ h₁ + 2 ^ h₂) → List F128)
  (ctx : Context)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
  (G : Rounds.Prover Ω Block M Z) (rows₁ : Ω → Fin (2 ^ h₁) → List F128)
  (rows₂ : Ω → List Block → Fin (2 ^ h₂) → List F128) (n₁ n₂ n₃ : ℕ)

/-- **The hashed prover whose second and third stage end with a loop.** Its state is the state
of `G` and a shadow tape for each of the two stages. It is `blake2sProver₃` with the messages of
`G`. After the second stage it reads `G` on the blocks of that stage completed by the shadow
tape, and the positions of the last opening on the completed blocks of both stages. It opens
columns that it committed, in every run. -/
def loopProver₃ :
    FSProver₃ (blake2sFormat₃ ctx h₁ h₂ paths₁ paths₂)
      (Ω × (Fin n₂ → Block) × (Fin n₃ → Block)) :=
  blake2sProver₃ ctx h₁ h₂ paths₁ paths₂ (fun ω => rows₁ ω.1) (fun ω b₁ => rows₂ ω.1 b₁)
    (fun ω bs => ser (G.msg ω.1 bs))
    (fun ω (b₁ bs : List Block) => ser (G.msg ω.1 (b₁ ++ bs)))
    (fun ω (b₁ b₂ bs : List Block) => headMsg serO ser G ω.1 (b₁ ++ completeTape ω.2.1 b₂) bs)
    (fun ω (b₁ b₂ : List Block) =>
      opened₁R (G.rounds ω.1 [] b₁) (G.rounds ω.1 b₁ (completeTape ω.2.1 b₂)))
    (fun ω (b₁ b₂ b₃ : List Block) =>
      openedR (G.rounds ω.1 [] b₁) (G.rounds ω.1 b₁ (completeTape ω.2.1 b₂))
        (G.rounds ω.1 (b₁ ++ completeTape ω.2.1 b₂) (completeTape ω.2.2 b₃))
        (G.last ω.1 (b₁ ++ completeTape ω.2.1 b₂ ++ completeTape ω.2.2 b₃)))

/-- The stop rules of the prover with the loop. A chain stops when the public stop `halt` of
`G` holds of the transcript so far. The chains of the second and third stage also stop when
`d₂` and `d₃` hold of the blocks of the stage. The attempt goes on after a stage if `halt` does
not hold at its end. -/
def loopRules (halt : List (M × Block) → Bool) (d₂ d₃ : List Block → Bool) :
    OpenRules (Ω × (Fin n₂ → Block) × (Fin n₃ → Block)) Block where
  N₁ := n₁
  N₂ := n₂
  N₃ := n₃
  stop₁ ω b₁ := halt (G.rounds ω.1 [] b₁)
  go₁ ω b₁ := !halt (G.rounds ω.1 [] b₁)
  stop₂ ω b₁ b₂ := halt (G.rounds ω.1 [] (b₁ ++ b₂)) || d₂ b₂
  go₂ ω b₁ b₂ := !halt (G.rounds ω.1 [] (b₁ ++ b₂))
  stop₃ ω b₁ b₂ b₃ := halt (G.rounds ω.1 [] (b₁ ++ completeTape ω.2.1 b₂ ++ b₃)) || d₃ b₃

/-- **The view of the prover with the loop is a cut of the view on the completed blocks.** For
all blocks, the view of `loopProver₃` is the view of `blake2sRoundsProver₃` on the completed
blocks of the second and third stage, cut at the lengths of the blocks. -/
theorem loopProver₃_view (ω : Ω × (Fin n₂ → Block) × (Fin n₃ → Block))
    (b₁ b₂ b₃ : List Block) :
    (loopProver₃ ser serO opened₁R openedR ctx paths₁ paths₂ G rows₁ rows₂ n₂ n₃).view ω b₁ b₂
        b₃ =
      ((blake2sRoundsProver₃ ser serO opened₁R openedR ctx paths₁ paths₂ G rows₁ rows₂).view ω.1
        b₁ (completeTape ω.2.1 b₂) (completeTape ω.2.2 b₃)).trim b₂.length b₃.length :=
  Blake2sView₃.mk_congr rfl rfl (msgsFrom_append_take _ _ _ _).symm
    (List.take_left' rfl).symm (msgsFrom_append_take _ _ _ _).symm (List.take_left' rfl).symm
    rfl rfl

/-- **On the same randomness, the prover with the loop keeps the cut of what the prover without
it keeps on the completed tapes.** Let a view of `blake2sRoundsProver₃` that passes `good`
belong to a run that `halt` did not stop (`hgood`), and let `good` not read where a view is cut
(`htrim`). Then `forgetView good` of the view of an attempt of `loopProver₃` on three tapes is
`compressView` of `forgetView good` of the view of `blake2sRoundsProver₃` on the first tape and
the two others completed by the shadow tapes after their stops. -/
theorem forget_openViewOf_loop (good : Blake2sView₃ h₁ h₂ → Bool)
    (halt : List (M × Block) → Bool) (d₂ d₃ : List Block → Bool)
    (hgood : ∀ ω (b₁ b₂ b₃ : List Block),
      good ((blake2sRoundsProver₃ ser serO opened₁R openedR ctx paths₁ paths₂ G rows₁ rows₂).view
        ω b₁ b₂ b₃) = true →
      ∀ i ≤ (b₁ ++ b₂ ++ b₃).length, halt (G.rounds ω [] ((b₁ ++ b₂ ++ b₃).take i)) = false)
    (htrim : ∀ a c v, good (Blake2sView₃.trim a c v) = good v)
    (ω : Ω) (s₂ : Fin n₂ → Block) (s₃ : Fin n₃ → Block) (b : Tapes₃ Block n₁ n₂ n₃) :
    forgetView good (openViewOf
        (loopProver₃ ser serO opened₁R openedR ctx paths₁ paths₂ G rows₁ rows₂ n₂ n₃)
        (loopRules G n₁ n₂ n₃ halt d₂ d₃) (ω, s₂, s₃) b) =
      (forgetView good
        ((blake2sRoundsProver₃ ser serO opened₁R openedR ctx paths₁ paths₂ G rows₁ rows₂).view ω
          (List.ofFn b.1) (List.ofFn (mixAt (cutLen d₂ b.2.1) b.2.1 s₂))
          (List.ofFn (mixAt (cutLen d₃ b.2.2) b.2.2 s₃)))).map (compressView d₂ d₃) := by
  -- No prefix of the blocks of a passing view of the prover without the loop stops the run.
  have hpre : ∀ c₁ c₂ c₃ : List Block,
      good ((blake2sRoundsProver₃ ser serO opened₁R openedR ctx paths₁ paths₂ G rows₁
        rows₂).view ω c₁ c₂ c₃) = true →
      ∀ X Y : List Block, X ++ Y = c₁ ++ c₂ ++ c₃ → halt (G.rounds ω [] X) = false := by
    intro c₁ c₂ c₃ hg X Y e
    have h := hgood ω c₁ c₂ c₃ hg X.length (by rw [← e, List.length_append]; omega)
    rwa [← e, List.take_left' rfl] at h
  have key := forget_cut_loop good
    (fun c₁ c₂ c₃ : List Block => (blake2sRoundsProver₃ ser serO opened₁R openedR ctx paths₁
      paths₂ G rows₁ rows₂).view ω c₁ c₂ c₃)
    Blake2sView₃.trim (fun X : List Block => halt (G.rounds ω [] X)) hpre htrim d₂ d₃ s₂ s₃
    (List.ofFn b.1) (List.ofFn b.2.1) (List.ofFn b.2.2) _ _ _ rfl rfl rfl
  have hC := compressView_eq_trim d₂ d₃
    ((blake2sRoundsProver₃ ser serO opened₁R openedR ctx paths₁ paths₂ G rows₁ rows₂).view ω
      (List.ofFn b.1) (completeTape s₂ (cutTape d₂ (List.ofFn b.2.1)))
      (completeTape s₃ (cutTape d₃ (List.ofFn b.2.2))))
    (cutTape_completeTape d₂ b.2.1 s₂) (cutTape_completeTape d₃ b.2.2 s₃)
  have hM : (blake2sRoundsProver₃ ser serO opened₁R openedR ctx paths₁ paths₂ G rows₁ rows₂).view
      ω (List.ofFn b.1) (completeTape s₂ (cutTape d₂ (List.ofFn b.2.1)))
        (completeTape s₃ (cutTape d₃ (List.ofFn b.2.2))) =
      (blake2sRoundsProver₃ ser serO opened₁R openedR ctx paths₁ paths₂ G rows₁ rows₂).view ω
        (List.ofFn b.1) (List.ofFn (mixAt (cutLen d₂ b.2.1) b.2.1 s₂))
        (List.ofFn (mixAt (cutLen d₃ b.2.2) b.2.2 s₃)) :=
    congrArg₂ (fun x y : List Block => (blake2sRoundsProver₃ ser serO opened₁R openedR ctx paths₁
      paths₂ G rows₁ rows₂).view ω (List.ofFn b.1) x y)
      (completeTape_cutTape d₂ b.2.1 s₂) (completeTape_cutTape d₃ b.2.2 s₃)
  refine (congrArg (forgetView good) (loopProver₃_view ser serO opened₁R openedR ctx paths₁
    paths₂ G rows₁ rows₂ n₂ n₃ (ω, s₂, s₃) _ _ _)).trans (key.trans ?_)
  refine (forgetView_map_congr good _ hC.symm).trans ?_
  exact congrArg (fun v => (forgetView good v).map (compressView d₂ d₃)) hM

end Loop

/-! ## The laws -/

section Laws

variable {M Z Ω : Type} {h₁ h₂ : ℕ} (ctx : Context)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
  (ser serO : M → List UInt8)
  (opened₁R : List (M × Block) → List (M × Block) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)))
  (openedR : List (M × Block) → List (M × Block) → List (M × Block) → Z →
    Finset (Fin (2 ^ h₁ + 2 ^ h₂)))
  (rowR : List (M × Block) → List (M × Block) → List (M × Block) → Z →
    Fin (2 ^ h₁ + 2 ^ h₂) → List F128)
  (G : Rounds.Prover Ω Block M Z) (rows₁ : Ω → Fin (2 ^ h₁) → List F128)
  (rows₂ : Ω → List Block → Fin (2 ^ h₂) → List F128) {Aux β : Type}

/-- The law of the state of the prover with the loop: a state of `G` of law `μ` and two
independent uniform shadow tapes. -/
noncomputable def loopState (μ : PMF Ω) (n₂ n₃ : ℕ) :
    PMF (Ω × (Fin n₂ → Block) × (Fin n₃ → Block)) :=
  μ.bind fun ω => (uniform (Fin n₂ → Block)).bind fun s₂ =>
    (uniform (Fin n₃ → Block)).map fun s₃ => (ω, s₂, s₃)

/-- **The prover with the loop keeps the cut of what the prover without it keeps.** Under
`hgood` and `htrim` as in `forget_openViewOf_loop`, what `forgetView good` keeps of the view of
an attempt of `loopProver₃`, with uniform shadow tapes, has the law of `compressView` of what
it keeps of the view of an attempt of `blake2sRoundsProver₃` with the stop rules of
`Blake2sOpenBridge.lean`. -/
theorem openView_loop_forget_eq (n₁ n₂ n₃ : ℕ) (μ : PMF Ω) (good : Blake2sView₃ h₁ h₂ → Bool)
    (halt : List (M × Block) → Bool) (d₂ d₃ : List Block → Bool)
    (hgood : ∀ ω (b₁ b₂ b₃ : List Block),
      good ((blake2sRoundsProver₃ ser serO opened₁R openedR ctx paths₁ paths₂ G rows₁ rows₂).view
        ω b₁ b₂ b₃) = true →
      ∀ i ≤ (b₁ ++ b₂ ++ b₃).length, halt (G.rounds ω [] ((b₁ ++ b₂ ++ b₃).take i)) = false)
    (htrim : ∀ a c v, good (Blake2sView₃.trim a c v) = good v) :
    (openView (loopProver₃ ser serO opened₁R openedR ctx paths₁ paths₂ G rows₁ rows₂ n₂ n₃)
        (loopRules G n₁ n₂ n₃ halt d₂ d₃) (loopState μ n₂ n₃)).map (forgetView good) =
      ((openView (blake2sRoundsProver₃ ser serO opened₁R openedR ctx paths₁ paths₂ G rows₁ rows₂)
        (G.openRules halt n₁ n₂ n₃) μ).map (forgetView good)).map
          (Option.map (compressView d₂ d₃)) := by
  unfold openView openDraw loopState
  simp only [PMF.map_bind, PMF.map_comp, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  refine congrArg _ (funext fun ω => ?_)
  let F : (Fin n₁ → Block) → (Fin n₂ → Block) → (Fin n₃ → Block) →
      Option (Blake2sView₃ h₁ h₂) := fun b₁ b₂ b₃ =>
    (forgetView good ((blake2sRoundsProver₃ ser serO opened₁R openedR ctx paths₁ paths₂ G rows₁
      rows₂).view ω (List.ofFn b₁) (List.ofFn b₂) (List.ofFn b₃))).map (compressView d₂ d₃)
  have hL (s₂ : Fin n₂ → Block) (s₃ : Fin n₃ → Block) :
      (openTapes Block n₁ n₂ n₃).map (fun b => forgetView good (openViewOf
        (loopProver₃ ser serO opened₁R openedR ctx paths₁ paths₂ G rows₁ rows₂ n₂ n₃)
        (loopRules G n₁ n₂ n₃ halt d₂ d₃) (ω, s₂, s₃) b)) =
      (openTapes Block n₁ n₂ n₃).map fun b =>
        F b.1 (mixAt (cutLen d₂ b.2.1) b.2.1 s₂) (mixAt (cutLen d₃ b.2.2) b.2.2 s₃) :=
    congrArg (PMF.map · (openTapes Block n₁ n₂ n₃)) (funext fun b =>
      forget_openViewOf_loop ser serO opened₁R openedR ctx paths₁ paths₂ G rows₁ rows₂ n₁ n₂ n₃
        good halt d₂ d₃ hgood htrim ω s₂ s₃ b)
  have hR : (openTapes Block n₁ n₂ n₃).map (fun b => (forgetView good (openViewOf
        (blake2sRoundsProver₃ ser serO opened₁R openedR ctx paths₁ paths₂ G rows₁ rows₂)
        (G.openRules halt n₁ n₂ n₃) ω b)).map (compressView d₂ d₃)) =
      (openTapes Block n₁ n₂ n₃).map fun b => F b.1 b.2.1 b.2.2 :=
    congrArg (PMF.map · (openTapes Block n₁ n₂ n₃)) (funext fun b =>
      congrArg (Option.map (compressView d₂ d₃)) (forget_openViewOf_rounds
        (blake2sRoundsProver₃ ser serO opened₁R openedR ctx paths₁ paths₂ G rows₁ rows₂) G good
        halt n₁ n₂ n₃ hgood ω b))
  have hT := loopTapes_map (n₁ := n₁) (cutLen d₂) (cutLen d₃) (cutLen_congr d₂) (cutLen_congr d₃)
    F
  exact ((congrArg _ (funext fun s₂ => congrArg _ (funext fun s₃ => hL s₂ s₃))).trans hT).trans
    hR.symm

end Laws

end PQZcash.Hinoki.ZK
