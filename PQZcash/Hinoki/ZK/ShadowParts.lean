module

public import PQZcash.Hinoki.ZK.ShadowFree
public import PQZcash.Hinoki.ZK.RecoveryRomFull

@[expose] public section

/-!
# A hashed prover reads its challenges through the decoder

The hashed provers of the Recovery proof with one hash call for each squeeze,
`Recovery.sqProver₃` and `Recovery.fullProver₃`, have a state with uniform blocks that no hash
call answers (the shadow blocks). `ShadowFree.lean` shows that such blocks leave the real game
if the provers in two states that differ in them have the same runs (`SameRuns`). This file
reduces `SameRuns` for these provers to a statement about lists of wide challenges: the two
lists are read alike by the decoder (`Recovery.Decoder.SameRead`). It does not name a decoder.
`ShadowFreeRust.lean` proves that statement for the decoder of the Rust.

## Results

* `SameParts`: a prover of the format of BLAKE2s with an early opening is built from seven functions
  of the state. It says that these and the stop rules agree in two states, on the runs that reach
  them.
* `LoopParts`: the same for the provers with a loop at the end of the second and third stage, and
  their rules `loopRules`.
* `Schedule.decCoin_congr_rel`, `Schedule.decTape_congr_of_decCoin`,
  `Schedule.chunk_congr_of_decCoin`: the step list reads a list of challenges through the
  decoded coins of its steps.
* `CompactS.roundsProver_msg_congr`, `CompactS.roundsHalt_congr`, `CompactS.flagHalt_congr`,
  `CompactS.lastOpenedOf_stagedAttempt_congr`: the same for a message, the public stop and the
  opened positions of the response of the placement S in rounds.
* `Recovery.Decoder.SameRead`, with `SameRead.msg_eq`, `SameReads.halt_eq`,
  `SameRead.lastOpened_eq`, `SameRead.wideRows₂_eq`, `SameRead.wideOpened₁_eq` and
  `SameReads.squeezeL_msg_eq`: what the prover of `Recovery.romLayout` and the game of the
  squeezes read of a list of wide challenges.
* `Rounds.RelFrom`, `Rounds.relFrom_regroup`: two lists of wide challenges related round by
  round, and the completed rounds of the same squeezes with two lists of shadows.
* `Recovery.lastOpenedOf_squeeze_eq_empty_of_flag`: a run that a flag stopped opens nothing at
  its end.

## What is not equal

The response of the prover in rounds holds the wide challenges of the opening themselves. So
the responses of two states with other shadow blocks differ. The hashed prover reads the
response through its opened positions only (`lastOpenedOf`), and these are equal.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp PQZcash.Fields

/-! ## The parts of a prover of the format of BLAKE2s -/

section Parts

variable {Ω : Type} {h₁ h₂ : ℕ}

/-- The parts of a hashed prover and its stop rules `S` agree in the states `ω` and `ω'`. The
columns, the messages of the first two chains and the stop rules of these chains are the same
functions. On blocks `b₁`, `b₂` with which a run reaches the first opening (`S.Reach₂`), the
positions of that opening, the messages and the stop rule of the third chain are the same.
On blocks `b₃` that end the third chain of such a run (`S.End₃`), the positions of the last
opening are the same. -/
structure SameParts (S : OpenRules Ω Block) (rows₁ : Ω → Fin (2 ^ h₁) → List F128)
    (rows₂ : Ω → List Block → Fin (2 ^ h₂) → List F128) (msg₁ : Ω → List Block → List UInt8)
    (msg₂ : Ω → List Block → List Block → List UInt8)
    (msg₃ : Ω → List Block → List Block → List Block → List UInt8)
    (opened₁ : Ω → List Block → List Block → Finset (Fin (2 ^ h₁ + 2 ^ h₂)))
    (opened : Ω → List Block → List Block → List Block → Finset (Fin (2 ^ h₁ + 2 ^ h₂)))
    (ω ω' : Ω) : Prop where
  rows₁ : rows₁ ω = rows₁ ω'
  rows₂ : rows₂ ω = rows₂ ω'
  msg₁ : msg₁ ω = msg₁ ω'
  msg₂ : msg₂ ω = msg₂ ω'
  stop₁ : S.stop₁ ω = S.stop₁ ω'
  go₁ : S.go₁ ω = S.go₁ ω'
  stop₂ : S.stop₂ ω = S.stop₂ ω'
  go₂ : S.go₂ ω = S.go₂ ω'
  opened₁ : ∀ b₁ b₂, S.Reach₂ ω b₁ b₂ → opened₁ ω b₁ b₂ = opened₁ ω' b₁ b₂
  msg₃ : ∀ b₁ b₂, S.Reach₂ ω b₁ b₂ → msg₃ ω b₁ b₂ = msg₃ ω' b₁ b₂
  stop₃ : ∀ b₁ b₂, S.Reach₂ ω b₁ b₂ → S.stop₃ ω b₁ b₂ = S.stop₃ ω' b₁ b₂
  opened : ∀ b₁ b₂ b₃, S.Reach₂ ω b₁ b₂ → S.End₃ ω b₁ b₂ b₃ →
    opened ω b₁ b₂ b₃ = opened ω' b₁ b₂ b₃

end Parts

/-! ## The prover with the loop -/

section Loop

variable {Ω M Z : Type} {h₁ h₂ : ℕ} (ser serO : M → List UInt8)
  (opened₁R : List (M × Block) → List (M × Block) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)))
  (openedR : List (M × Block) → List (M × Block) → List (M × Block) → Z →
    Finset (Fin (2 ^ h₁ + 2 ^ h₂)))
  (G : Rounds.Prover Ω Block M Z) (rows₁ : Ω → Fin (2 ^ h₁) → List F128)
  (rows₂ : Ω → List Block → Fin (2 ^ h₂) → List F128) (n₁ n₂ n₃ : ℕ)
  (halt : List (M × Block) → Bool) (d₂ d₃ : List Block → Bool)

/-- The parts of the prover with the loop, `loopProver₃` or `rulesLoopProver₃`, and the rules
`loopRules` agree in the states `ω` and `ω'`: `SameParts` for the seven functions from which
both provers are built. -/
def LoopParts (ω ω' : Ω × (Fin n₂ → Block) × (Fin n₃ → Block)) : Prop :=
  SameParts (loopRules G n₁ n₂ n₃ halt d₂ d₃) (fun ω => rows₁ ω.1)
    (fun ω b₁ => rows₂ ω.1 b₁) (fun ω bs => ser (G.msg ω.1 bs))
    (fun ω (b₁ bs : List Block) => ser (G.msg ω.1 (b₁ ++ bs)))
    (fun ω (b₁ b₂ bs : List Block) => headMsg serO ser G ω.1 (b₁ ++ completeTape ω.2.1 b₂) bs)
    (fun ω (b₁ b₂ : List Block) =>
      opened₁R (G.rounds ω.1 [] b₁) (G.rounds ω.1 b₁ (completeTape ω.2.1 b₂)))
    (fun ω (b₁ b₂ b₃ : List Block) =>
      openedR (G.rounds ω.1 [] b₁) (G.rounds ω.1 b₁ (completeTape ω.2.1 b₂))
        (G.rounds ω.1 (b₁ ++ completeTape ω.2.1 b₂) (completeTape ω.2.2 b₃))
        (G.last ω.1 (b₁ ++ completeTape ω.2.1 b₂ ++ completeTape ω.2.2 b₃))) ω ω'

variable {ser serO opened₁R openedR G rows₁ rows₂ n₁ n₂ n₃ halt d₂ d₃}

/-- A run of the rules of the loop that reaches the first opening has all the blocks of the
first stage, and the blocks of its second stage end at a stop of `d₂` or at the cap. -/
theorem loopRules_reach₂ {ω : Ω × (Fin n₂ → Block) × (Fin n₃ → Block)} {b₁ b₂ : List Block}
    (hr : (loopRules G n₁ n₂ n₃ halt d₂ d₃).Reach₂ ω b₁ b₂) :
    b₁.length = n₁ ∧ (d₂ b₂ = true ∨ b₂.length = n₂) := by
  obtain ⟨⟨⟨_, h1⟩, hgo1⟩, ⟨_, h2⟩, hgo2⟩ := hr
  change halt (G.rounds ω.1 [] b₁) = true ∨ b₁.length = n₁ at h1
  change (!halt (G.rounds ω.1 [] b₁)) = true at hgo1
  change (halt (G.rounds ω.1 [] (b₁ ++ b₂)) || d₂ b₂) = true ∨ b₂.length = n₂ at h2
  change (!halt (G.rounds ω.1 [] (b₁ ++ b₂))) = true at hgo2
  rw [Bool.not_eq_true'] at hgo1 hgo2
  rw [hgo1] at h1
  rw [hgo2, Bool.false_or] at h2
  exact ⟨h1.resolve_left Bool.false_ne_true, h2⟩

end Loop

/-! ## The messages of a transcript -/

namespace Rounds.Prover

variable {Ω C M Z : Type*} (G : Prover Ω C M Z)

/-- The messages of a transcript are the messages after the first challenges. -/
theorem map_fst_rounds (ω : Ω) (cs : List C) :
    (G.rounds ω [] cs).map Prod.fst = (List.range cs.length).map fun i => G.msg ω (cs.take i) := by
  induction cs using List.reverseRecOn with
  | nil => rfl
  | append_singleton cs c ih =>
    rw [rounds_snoc, List.map_append, ih, List.length_append, List.length_singleton,
      List.range_succ, List.map_append]
    refine congrArg₂ _ (List.map_congr_left fun i hi => ?_) ?_
    · rw [List.take_append_of_le_length (List.mem_range.mp hi).le]
    · simp

end Rounds.Prover

namespace Rounds

/-! ## Two lists of challenges related round by round -/

section RelFrom

variable {α : Type*} {R : ℕ → α → α → Prop}

/-- Two lists have one length, and their entries of index `i` are related by `R (o + i)`. -/
def RelFrom (R : ℕ → α → α → Prop) : ℕ → List α → List α → Prop
  | _, [], [] => True
  | o, c :: cs, c' :: cs' => R o c c' ∧ RelFrom R (o + 1) cs cs'
  | _, _, _ => False

/-- Two empty lists are related from any offset. The end of the round-by-round relation built in
`ShadowFreeRust.lean`. -/
theorem relFrom_nil (o : ℕ) : RelFrom R o [] [] := trivial

/-- Two nonempty lists are related from `o` exactly when their heads are related by `R o` and their
tails from `o + 1`. Builds the round-by-round relation one challenge at a time in
`ShadowFreeRust.lean`. -/
theorem relFrom_cons {o : ℕ} {c c' : α} {cs cs' : List α} :
    RelFrom R o (c :: cs) (c' :: cs') ↔ R o c c' ∧ RelFrom R (o + 1) cs cs' := Iff.rfl

/-- Related lists have one length. -/
theorem RelFrom.length_eq : ∀ {o : ℕ} {cs cs' : List α}, RelFrom R o cs cs' →
    cs.length = cs'.length
  | _, [], [], _ => rfl
  | _, _ :: _, _ :: _, h => congrArg (· + 1) h.2.length_eq
  | _, [], _ :: _, h => h.elim
  | _, _ :: _, [], h => h.elim

/-- Two related lists followed by two lists that are related from the end of the first. -/
theorem RelFrom.append : ∀ {o : ℕ} {a a' b b' : List α}, RelFrom R o a a' →
    RelFrom R (o + a.length) b b' → RelFrom R o (a ++ b) (a' ++ b')
  | _, [], [], _, _, _, h => h
  | o, c :: a, c' :: a', b, b', h, hb =>
    ⟨h.1, h.2.append (by rwa [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm] at hb)⟩
  | _, [], _ :: _, _, _, h, _ => h.elim
  | _, _ :: _, [], _, _, h, _ => h.elim

/-- First parts of related lists are related. -/
theorem RelFrom.take : ∀ {o : ℕ} {cs cs' : List α} (j : ℕ), RelFrom R o cs cs' →
    RelFrom R o (cs.take j) (cs'.take j)
  | _, [], [], _, _ => by rw [List.take_nil]; trivial
  | _, _ :: _, _ :: _, 0, _ => trivial
  | _, _ :: _, _ :: _, j + 1, h => ⟨h.1, h.2.take j⟩
  | _, [], _ :: _, _, h => h.elim
  | _, _ :: _, [], _, h => h.elim

/-- The entries of related lists are related, with a default that is related to itself after
the end. -/
theorem RelFrom.getD (d : α) (hd : ∀ i, R i d d) : ∀ {o : ℕ} {cs cs' : List α},
    RelFrom R o cs cs' → ∀ i, R (o + i) (cs.getD i d) (cs'.getD i d)
  | _, [], [], _, _ => hd _
  | _, _ :: _, _ :: _, h, 0 => h.1
  | o, _ :: cs, _ :: cs', h, i + 1 => by
    have := h.2.getD d hd i
    rwa [Nat.add_assoc, Nat.add_comm 1] at this
  | _, [], _ :: _, h, _ => h.elim
  | _, _ :: _, [], h, _ => h.elim

variable {B : Type*} {k : ℕ} {Q : ℕ → (Fin k → B) → (Fin k → B) → Prop}

/-- **The completed rounds of the same squeezes with other shadows are related**, if `Q` at
round `i` holds of two wide challenges with the same blocks below the width of the round. -/
theorem relFrom_regroup (ws : List ℕ) : ∀ (o : ℕ) (sh sh' : List (Fin k → B)) (bs : List B),
    sh.length = sh'.length →
    (∀ i (hi : i < ws.length) (c c' : Fin k → B),
      (∀ j : Fin k, (j : ℕ) < ws[i] → c j = c' j) → Q (o + i) c c') →
    RelFrom Q o (regroup ws sh bs) (regroup ws sh' bs) := by
  induction ws with
  | nil =>
    intro o sh sh' bs _ _
    cases sh <;> cases sh' <;> trivial
  | cons w ws ih =>
    intro o sh sh' bs hl hQ
    cases sh with
    | nil =>
      obtain rfl : sh' = [] := List.length_eq_zero_iff.mp hl.symm
      trivial
    | cons s sh =>
      obtain ⟨s', sh', rfl⟩ := List.exists_cons_of_length_eq_add_one hl.symm
      rw [regroup, regroup]
      by_cases hw : w ≤ bs.length
      · rw [ite_eq_left hw, ite_eq_left hw]
        refine ⟨?_, ih (o + 1) sh sh' (bs.drop w) (by simpa using hl) fun i hi c c' h => ?_⟩
        · refine hQ 0 (Nat.zero_lt_succ _) _ _ fun j hj => ?_
          have hjw : (j : ℕ) < (bs.take w).length := by
            rw [List.length_take]
            have : (j : ℕ) < w := hj
            omega
          change (bs.take w).getD j (s j) = (bs.take w).getD j (s' j)
          rw [List.getD_eq_getElem _ _ hjw, List.getD_eq_getElem _ _ hjw]
        · have := hQ (i + 1) (Nat.succ_lt_succ hi) c c' h
          rwa [← Nat.add_assoc, Nat.add_right_comm] at this
      · rw [ite_eq_right hw, ite_eq_right hw]
        trivial

/-- The number of completed rounds is read from the numbers of shadows and of squeezes. -/
theorem length_regroup_eq (ws : List ℕ) : ∀ (sh sh' : List (Fin k → B)) (bs bs' : List B),
    sh.length = sh'.length → bs.length = bs'.length →
    (regroup ws sh bs).length = (regroup ws sh' bs').length := by
  induction ws with
  | nil =>
    intro sh sh' bs bs' _ _
    cases sh <;> cases sh' <;> rfl
  | cons w ws ih =>
    intro sh sh' bs bs' hl hb
    cases sh with
    | nil =>
      obtain rfl : sh' = [] := List.length_eq_zero_iff.mp hl.symm
      rfl
    | cons s sh =>
      obtain ⟨s', sh', rfl⟩ := List.exists_cons_of_length_eq_add_one hl.symm
      rw [regroup, regroup, ← hb]
      by_cases hw : w ≤ bs.length
      · rw [ite_eq_left hw, ite_eq_left hw, List.length_cons, List.length_cons,
          ih sh sh' (bs.drop w) (bs'.drop w) (by simpa using hl)
            (by rw [List.length_drop, List.length_drop, hb])]
      · rw [ite_eq_right hw, ite_eq_right hw]

/-- The completed rounds of the first squeezes of two lists are related, if those of the two
lists are. -/
theorem RelFrom.regroup_take {ws : List ℕ} {o : ℕ} {sh sh' : List (Fin k → B)}
    {bs bs' : List B} (h : RelFrom Q o (regroup ws sh bs) (regroup ws sh' bs'))
    (hl : sh.length = sh'.length) (hb : bs.length = bs'.length) (j : ℕ) :
    RelFrom Q o (regroup ws sh (bs.take j)) (regroup ws sh' (bs'.take j)) := by
  have e := length_regroup_eq ws sh sh' (bs.take j) (bs'.take j) hl
    (by rw [List.length_take, List.length_take, hb])
  rw [List.prefix_iff_eq_take.mp (regroup_take_prefix ws sh bs j),
    List.prefix_iff_eq_take.mp (regroup_take_prefix ws sh' bs' j), ← e]
  exact h.take _

end RelFrom

/-! ## The flags of a run of the squeezes -/

section Flag

variable {Ω Ω' B M Z : Type*}

/-- The stop on a flag reads the messages of a transcript. -/
theorem flagStop_eq_of_map_fst {tr tr' : List ((Option M × Bool) × B)}
    (h : tr.map Prod.fst = tr'.map Prod.fst) : flagStop tr = flagStop tr' := by
  have e : ∀ t : List ((Option M × Bool) × B),
      flagStop t = (t.map Prod.fst).getLast?.any Prod.snd := fun t => by
    rw [List.getLast?_map, Option.any_map]
    rfl
  rw [e, e, h]

/-- Two runs with the same messages after the first blocks of their lists of blocks stop on a
flag together. -/
theorem Prover.flagStop_rounds_congr (G₁ : Prover Ω B (Option M × Bool) Z)
    (G₂ : Prover Ω' B (Option M × Bool) Z) (ω₁ : Ω) (ω₂ : Ω') {L L' : List B}
    (hl : L.length = L'.length) (h : ∀ j, G₁.msg ω₁ (L.take j) = G₂.msg ω₂ (L'.take j)) :
    flagStop (G₁.rounds ω₁ [] L) = flagStop (G₂.rounds ω₂ [] L') := by
  refine flagStop_eq_of_map_fst ?_
  rw [Prover.map_fst_rounds, Prover.map_fst_rounds, hl]
  exact List.map_congr_left fun j _ => h j

end Flag

end Rounds

/-! ## The step list reads the decoded coins -/

namespace Schedule

section Rel

variable {Φ Γ : Type} {𝔖 : Sorts Φ Γ} {L : Type} {kind : L → Kind Φ Γ} {C : Type} [Inhabited C]
  {cnt : Γ → ℕ} {d : (c : Γ) → (Fin (cnt c) → C) → 𝔖.Coin c}

/-- The coins of a step are the same on two lists of challenges that a decoder reads alike. -/
theorem decCoin_congr_rel (r : C → C → Prop)
    (hd : ∀ c (f f' : Fin (cnt c) → C), (∀ i, r (f i) (f' i)) → d c f = d c f')
    (k : Kind Φ Γ) {cs cs' : List C} (h : ∀ j, r (cs.getD j default) (cs'.getD j default)) :
    decCoin cnt d k cs = decCoin cnt d k cs' := by
  cases k with
  | free _ _ => rfl
  | coins c => exact hd c _ _ fun j => h j
  | mask _ _ c => exact hd c _ _ fun j => h j
  | xor _ _ c => exact hd c _ _ fun j => h j
  | triple _ c => exact hd c _ _ fun j => h j
  | trace _ c₁ c₂ => exact Prod.ext (hd c₁ _ _ fun j => h j) (hd c₂ _ _ fun j => h _)

/-- The decoded tape reads a list of challenges through the coins of its steps. -/
theorem decTape_congr_of_decCoin : ∀ (sch : List L) {cs cs' : List C},
    (∀ (k : Kind Φ Γ) a, decCoin cnt d k (cs.drop a) = decCoin cnt d k (cs'.drop a)) →
      decTape (kind := kind) cnt d sch cs = decTape cnt d sch cs'
  | [], _, _, _ => rfl
  | l :: rest, cs, cs', h =>
    Prod.ext (h (kind l) 0) (decTape_congr_of_decCoin rest
      (cs := cs.drop ((kind l).rounds cnt)) (cs' := cs'.drop ((kind l).rounds cnt)) fun k a => by
        rw [List.drop_drop, List.drop_drop]
        exact h k _)

variable {Stmt Wit HC Hd Pins Why Data : Type} [AddCommGroup Data] [Module 𝔖.B Data]
  {M : ProverModel 𝔖 kind Stmt Wit Hd Pins Data} {R : Replay 𝔖 kind Stmt HC Hd Pins Why Data}

/-- A chunk of the prover reads a list of challenges through the coins of its steps. -/
theorem chunk_congr_of_decCoin : ∀ (sch : List L) (q : Pub 𝔖 kind Stmt Hd Pins)
    (t : Sec 𝔖 kind Wit) (s : ProverTape 𝔖 kind sch) {cs cs' : List C} (i : ℕ),
    (∀ (k : Kind Φ Γ) a, decCoin cnt d k (cs.drop a) = decCoin cnt d k (cs'.drop a)) →
      chunk M R cnt d sch q t s cs i = chunk M R cnt d sch q t s cs' i
  | [], _, _, _, _, _, _, _ => rfl
  | l :: rest, q, t, s, cs, cs', i, h => by
    have h0 : decCoin cnt d (kind l) cs = decCoin cnt d (kind l) cs' := h (kind l) 0
    rw [chunk, chunk, h0]
    cases M.clear l q t with
    | none => rfl
    | some v =>
      dsimp only
      by_cases ha : (kind l).Admissible 𝔖 v
      · simp only [ha, ↓reduceIte]
        by_cases hi : i < (kind l).rounds cnt
        · simp only [hi, ↓reduceIte]
        · simp only [hi, ↓reduceIte]
          cases step M R l q t (s.1, decCoin cnt d (kind l) cs') with
          | abort e => rfl
          | done y =>
            dsimp only
            rw [chunk_congr_of_decCoin rest y.1 y.2 s.2
              (cs := cs.drop ((kind l).rounds cnt)) (cs' := cs'.drop ((kind l).rounds cnt)) _
              fun k a => by
                rw [List.drop_drop, List.drop_drop]
                exact h k _]
      · simp only [ha, ↓reduceIte]

end Rel

end Schedule

/-! ## The placement S in rounds reads the decoded coins -/

namespace CompactS

open Fold Peel Level Disclosures LayoutS Interactive
open scoped ENNReal

section Layout

variable {B : Type} [Field B] [DecidableEq B] [Fintype B] {G : Geometry} {Hd C : Type*}
  [Fintype C] [Inhabited C] {S : Placement G} {ι Pub : Type*} [Fintype ι] [DecidableEq ι]
  {Stmt Wit HC TV CS Ab : Type*} {TP : Type} {Mp : Type*} [Inhabited Mp]
  (Γ : PrefixGame B Stmt Wit HC Hd (Fin G.pins → B) TP TV CS Ab Pub (ι → B))
  {τ : Tapes HC TP TV CS} {nh np : ℕ} {εh εv : ℝ≥0∞} (Pr : PrefixRounds Γ τ nh np C Mp εh εv)
  (D : DataLayout S ι) (piv : Fin G.pins → S.PadIdx) (u : ι)
  (F : Frame B G Hd (Fin G.groups → C))
  (good : Hd → (Fin G.pins → B) → Hd × Pub × (Fin G.groups → C) → Bool)
  {m₁ m₂ : ℕ} (K : ColumnCode B G Hd (Fin G.groups → C) m₁ m₂)

omit [Fintype B] [DecidableEq B] [Fintype C] [Inhabited C] in
/-- The positions of the last opening of a response read the coins of the opening through the
check and the positions of level 1. -/
theorem lastOpenedOf_doneView_congr (j₀ : Fin (m₁ + m₂)) (hd : Hd) (h : Fin G.pins → B)
    (r : Result Ab Pub) {oc oc' : Fin G.groups → C}
    (rest rest' : Hd × Pub × (Fin G.groups → C) → Fin G.laterCount → B)
    (hg : ∀ pub, good hd h (hd, pub, oc) = good hd h (hd, pub, oc'))
    (hp : K.pos₁ hd oc = K.pos₁ hd oc') :
    lastOpenedOf K j₀ (doneView (hd, some (h,
        ((r.map fun pub => (hd, pub, oc)).map fun pub' =>
          (⟨pub', lateCheck (Rest := fun _ => Fin G.laterCount → B) good hd h pub' (rest pub')⟩ :
            Σ _ : Hd × Pub × (Fin G.groups → C), Option (Fin G.laterCount → B)))))) =
      lastOpenedOf K j₀ (doneView (hd, some (h,
        ((r.map fun pub => (hd, pub, oc')).map fun pub' =>
          (⟨pub', lateCheck (Rest := fun _ => Fin G.laterCount → B) good hd h pub' (rest' pub')⟩ :
            Σ _ : Hd × Pub × (Fin G.groups → C), Option (Fin G.laterCount → B)))))) := by
  cases r with
  | abort e => rfl
  | done pub =>
    dsimp only [Result.map, lateCheck]
    rw [← hg pub]
    by_cases hgd : good hd h (hd, pub, oc) = true
    · rw [ite_eq_left hgd, ite_eq_left hgd]
      change (Finset.univ.image fun a => Fin.natAdd m₁ (K.pos₁ hd oc a)) =
        Finset.univ.image fun a => Fin.natAdd m₁ (K.pos₁ hd oc' a)
      rw [hp]
    · rw [ite_eq_right hgd, ite_eq_right hgd]
      rfl

omit [Fintype B] [Inhabited Mp] in
/-- **The positions of the last opening of the response of the prover in rounds are read from
the decoded coins.** Two lists of challenges with the same header coins and coins of the
prefix, the same check and the same positions of level 1 give the same positions. -/
theorem lastOpenedOf_stagedAttempt_congr (j₀ : Fin (m₁ + m₂)) (x : Stmt) (w : Wit)
    (ω : TP × (S.PadIdx → B)) {cs cs' : List C}
    (hh : Pr.headerCoins cs = Pr.headerCoins cs') (hc : Pr.prefixCoins cs = Pr.prefixCoins cs')
    (hg : ∀ hd h pub, good hd h (hd, pub, groupsOf G (nh + np) cs) =
      good hd h (hd, pub, groupsOf G (nh + np) cs'))
    (hp : ∀ hd, K.pos₁ hd (groupsOf G (nh + np) cs) = K.pos₁ hd (groupsOf G (nh + np) cs')) :
    lastOpenedOf K j₀ (stagedAttempt Γ Pr D piv u F good x w ω cs) =
      lastOpenedOf K j₀ (stagedAttempt Γ Pr D piv u F good x w ω cs') := by
  unfold stagedAttempt realRunChecked
  rw [← hh, ← hc]
  dsimp only
  split_ifs with hC
  · exact lastOpenedOf_doneView_congr good K j₀ _ _ _ _ _ (hg _ _) (hp _)
  · rfl

variable (stop : Hd → List C → Bool)

omit [Fintype B] in
/-- **A message of the prover in rounds is read from the decoded coins.** Two lists of
challenges of one length with the same header coins, the same message and coins of the prefix
and the same coins of the opening give the same message. -/
theorem roundsProver_msg_congr (x : Stmt) (w : Wit) (ω : TP × (S.PadIdx → B)) {cs cs' : List C}
    (hl : cs.length = cs'.length) (hh : Pr.headerCoins cs = Pr.headerCoins cs')
    (hm : ∀ hd h s, Pr.msg x w hd h s ((cs.drop nh).take np) =
      Pr.msg x w hd h s ((cs'.drop nh).take np))
    (hc : Pr.prefixCoins cs = Pr.prefixCoins cs')
    (hf : ∀ hd, F.coins hd (groupsOf G (nh + np) cs) = F.coins hd (groupsOf G (nh + np) cs')) :
    (roundsProver Γ Pr D piv u F good x w).msg ω cs =
      (roundsProver Γ Pr D piv u F good x w).msg ω cs' := by
  have hs : ∀ hd word s r, stageVals Γ D F hd word (groupsOf G (nh + np) cs) s r =
      stageVals Γ D F hd word (groupsOf G (nh + np) cs') s r := by
    intro hd word s r
    cases r with
    | abort e => rfl
    | done pub => simp only [stageVals, hf]
  unfold roundsProver
  dsimp only
  rw [hl, hh, hm, hc, hs]

omit [Fintype B] [Inhabited Mp] in
/-- The stop of the placement S in rounds reads a transcript through its length, its header
coins and the stop of the challenges of the opening. -/
theorem roundsHalt_congr (x : Stmt) {tr tr' : List (RoundMsg (Fin G.pins → B) Mp B × C)}
    (hl : tr.length = tr'.length)
    (hh : Pr.headerCoins (tr.map Prod.snd) = Pr.headerCoins (tr'.map Prod.snd))
    (hs : ∀ hd, stop hd ((tr.map Prod.snd).drop (nh + np)) =
      stop hd ((tr'.map Prod.snd).drop (nh + np))) :
    roundsHalt Γ Pr D piv u F stop x tr = roundsHalt Γ Pr D piv u F stop x tr' := by
  unfold roundsHalt
  rw [hl, hh, hs]

omit [Field B] [Fintype B] [DecidableEq B] [Fintype C] [Inhabited C] [Inhabited Mp] in
/-- The stop on a flagged message of the prefix reads the messages of a transcript. -/
theorem flagHalt_congr (flag : Mp → Bool) {tr tr' : List (RoundMsg (Fin G.pins → B) Mp B × C)}
    (h : tr.map Prod.fst = tr'.map Prod.fst) : flagHalt flag tr = flagHalt flag tr' := by
  have e : ∀ t : List (RoundMsg (Fin G.pins → B) Mp B × C),
      flagHalt flag t = (t.map Prod.fst).any fun m => flag m.pre := fun t => by
    rw [flagHalt, List.any_map]
    rfl
  rw [e, e, h]

end Layout

end CompactS

/-! ## Lists of challenges that a decoder reads alike -/

namespace Recovery

open Schedule LayoutS Disclosures Interactive CompactS Checks
open scoped ENNReal

section Read

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd : Type} {p : Profile} {G : Geometry} {S : Placement G}
  {header : Stmt → HC → Hd} {C : Type} [Fintype C] [Inhabited C]
  (E : Decoder p Fp Fq2 Stmt HC Hd header G C) {m₁ m₂ : ℕ}
  (Kc : ColumnCode F128 G Hd (Fin G.groups → C) m₁ m₂)

/-- Two lists of challenges that the decoder `E` and the code `Kc` read alike: they have one
length and give the same header coins, the same coins of every step of the step list, the same
coins of the opening, the same stop on a rejected challenge, the same rejected challenges and
the same opened positions of both levels. Nothing is asked of the challenges themselves. -/
structure Decoder.SameRead (cs cs' : List C) : Prop where
  length : cs.length = cs'.length
  header : (E.decH fun i : Fin E.nh => cs.getD i default) =
    E.decH fun i : Fin E.nh => cs'.getD i default
  pre : ∀ (k : Kind FieldCode CoinCode) (a : ℕ),
    decCoin E.cnt E.dec k (((cs.drop E.nh).take E.np).drop a) =
      decCoin E.cnt E.dec k (((cs'.drop E.nh).take E.np).drop a)
  tape : decTape (kind := kind p) E.cnt E.dec (schedule p)
      (List.ofFn fun i : Fin E.np => cs.getD (E.nh + i) default) =
    decTape E.cnt E.dec (schedule p) (List.ofFn fun i : Fin E.np => cs'.getD (E.nh + i) default)
  frame : ∀ hd, E.frame.coins hd (groupsOf G (E.nh + E.np) cs) =
    E.frame.coins hd (groupsOf G (E.nh + E.np) cs')
  stop : ∀ hd, stopOn G (zeroBad E.rd) hd (cs.drop (E.nh + E.np)) =
    stopOn G (zeroBad E.rd) hd (cs'.drop (E.nh + E.np))
  bad : ∀ hd, ((List.finRange G.groups).any fun i =>
      zeroBad E.rd hd i (groupsOf G (E.nh + E.np) cs i)) =
    (List.finRange G.groups).any fun i => zeroBad E.rd hd i (groupsOf G (E.nh + E.np) cs' i)
  pos₀ : ∀ hd, Kc.pos₀ hd (groupsOf G (E.nh + E.np) cs) =
    Kc.pos₀ hd (groupsOf G (E.nh + E.np) cs')
  pos₁ : ∀ hd, Kc.pos₁ hd (groupsOf G (E.nh + E.np) cs) =
    Kc.pos₁ hd (groupsOf G (E.nh + E.np) cs')

/-- Two lists of challenges of which the decoder reads all the first parts alike. -/
def Decoder.SameReads (cs cs' : List C) : Prop :=
  ∀ i, E.SameRead Kc (cs.take i) (cs'.take i)

variable {E Kc}

omit [Fintype Fp] [Fintype Fq2] [Fintype C] in
/-- The two lists themselves are read alike. -/
theorem Decoder.SameReads.self {cs cs' : List C} (h : E.SameReads Kc cs cs') :
    E.SameRead Kc cs cs' := by
  have := h (max cs.length cs'.length)
  rwa [List.take_of_length_le (le_max_left _ _), List.take_of_length_le (le_max_right _ _)]
    at this

variable {Why : Type} {P : Compiled p Fp Fq2 Stmt Hd (Fin G.pins → F128)}
  (D : LayoutS.DataLayout S (DataIdx p P.witnessWords))
  (M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin G.pins → F128)
    (Data p P.witnessWords))
  (piv : Fin G.pins → S.PadIdx) (Sat : Stmt → Wit → Prop)

variable [chk : PublicCheck S] in
/-- `Decoder.SameRead.msg_eq` for the check of a `PublicCheck`: the same statement with
`Decoder.goodChk` in place of `Decoder.good`. `Decoder.SameRead.msg_eq` is the case
`PublicCheck.pruned`. -/
theorem Decoder.SameRead.msg_eq_chk {cs cs' : List C} (h : E.SameRead Kc cs cs') (x : Stmt)
    (w : Wit) (ω : ProverTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128)) :
    ((romLayoutChk (Why := Why) E D M piv Sat).prover x w).msg ω cs =
      ((romLayoutChk (Why := Why) E D M piv Sat).prover x w).msg ω cs' := by
  refine roundsProver_msg_congr (game M (replay (Why := Why) P header) (schedule p))
    (E.rounds (Why := Why) M) D piv (blindSq p P.witnessWords) E.frame (E.goodChk (Why := Why) D)
    x w ω h.length h.header (fun hd hp s => ?_) h.tape h.frame
  have hlen : ((cs.drop E.nh).take E.np).length = ((cs'.drop E.nh).take E.np).length := by
    rw [List.length_take, List.length_take, List.length_drop, List.length_drop, h.length]
  have htape : decTape (kind := kind p) E.cnt E.dec (schedule p)
      (List.ofFn fun j : Fin E.np => ((cs.drop E.nh).take E.np).getD j default) =
      decTape E.cnt E.dec (schedule p)
        (List.ofFn fun j : Fin E.np => ((cs'.drop E.nh).take E.np).getD j default) := by
    have hfun : ∀ l : List C,
        (fun j : Fin E.np => ((l.drop E.nh).take E.np).getD j default) =
          fun i : Fin E.np => l.getD (E.nh + i) default := fun l => funext fun j => by
      rw [getD_take_of_lt _ _ j.isLt, getD_drop]
    rw [hfun cs, hfun cs']
    exact h.tape
  change E.sendMap _ (decTape E.cnt E.dec (schedule p) (List.ofFn _))
      (chunk M (replay (Why := Why) P header) E.cnt E.dec (schedule p) _ _ s _ _) =
    E.sendMap _ (decTape E.cnt E.dec (schedule p) (List.ofFn _))
      (chunk M (replay (Why := Why) P header) E.cnt E.dec (schedule p) _ _ s _ _)
  rw [hlen]
  exact congrArg₂ _ htape (chunk_congr_of_decCoin _ _ _ _ _ h.pre)

/-- **A message of the prover of the layout in rounds is read from the decoded coins.** -/
theorem Decoder.SameRead.msg_eq {cs cs' : List C} (h : E.SameRead Kc cs cs') (x : Stmt)
    (w : Wit) (ω : ProverTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128)) :
    ((romLayout (Why := Why) E D M piv Sat).prover x w).msg ω cs =
      ((romLayout (Why := Why) E D M piv Sat).prover x w).msg ω cs' :=
  Decoder.SameRead.msg_eq_chk (chk := PublicCheck.pruned S) D M piv Sat h x w ω

variable [chk : PublicCheck S] in
/-- `Decoder.SameReads.halt_eq` for the check of a `PublicCheck`: the same statement with
`Decoder.goodChk` in place of `Decoder.good`. `Decoder.SameReads.halt_eq` is the case
`PublicCheck.pruned`. -/
theorem Decoder.SameReads.halt_eq_chk {cs cs' : List C} (h : E.SameReads Kc cs cs') (x : Stmt)
    (w : Wit) (ω : ProverTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128)) :
    (romLayoutChk (Why := Why) E D M piv Sat).halt x
        (((romLayoutChk (Why := Why) E D M piv Sat).prover x w).rounds ω [] cs) =
      (romLayoutChk (Why := Why) E D M piv Sat).halt x
        (((romLayoutChk (Why := Why) E D M piv Sat).prover x w).rounds ω [] cs') := by
  have hl := h.self.length
  have hfst : (((romLayoutChk (Why := Why) E D M piv Sat).prover x w).rounds ω [] cs).map Prod.fst =
      (((romLayoutChk (Why := Why) E D M piv Sat).prover x w).rounds ω [] cs').map Prod.fst := by
    rw [Rounds.Prover.map_fst_rounds, Rounds.Prover.map_fst_rounds, hl]
    exact List.map_congr_left fun i _ => (h i).msg_eq_chk D M piv Sat x w ω
  change (roundsHalt _ _ _ _ _ _ _ _ _ || flagHalt _ _) = (roundsHalt _ _ _ _ _ _ _ _ _ ||
    flagHalt _ _)
  rw [flagHalt_congr _ hfst]
  refine congrArg (· || _) (roundsHalt_congr _ _ _ _ _ _ _ _ ?_ ?_ ?_)
  · rw [Rounds.Prover.length_rounds, Rounds.Prover.length_rounds, hl]
  · rw [Rounds.Prover.map_snd_rounds, Rounds.Prover.map_snd_rounds]
    exact h.self.header
  · intro hd
    rw [Rounds.Prover.map_snd_rounds, Rounds.Prover.map_snd_rounds]
    exact h.self.stop hd

/-- **The public stop of the layout in rounds holds of the transcripts of two lists of
challenges together, if the decoder reads all their first parts alike.** -/
theorem Decoder.SameReads.halt_eq {cs cs' : List C} (h : E.SameReads Kc cs cs') (x : Stmt)
    (w : Wit) (ω : ProverTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128)) :
    (romLayout (Why := Why) E D M piv Sat).halt x
        (((romLayout (Why := Why) E D M piv Sat).prover x w).rounds ω [] cs) =
      (romLayout (Why := Why) E D M piv Sat).halt x
        (((romLayout (Why := Why) E D M piv Sat).prover x w).rounds ω [] cs') :=
  Decoder.SameReads.halt_eq_chk (chk := PublicCheck.pruned S) D M piv Sat h x w ω

variable [chk : PublicCheck S] in
omit [Fintype Fp] [Fintype Fq2] [Fintype C] in
/-- `Decoder.SameRead.good_eq` for the check of a `PublicCheck`: the same statement with
`Decoder.goodChk` in place of `Decoder.good`. `Decoder.SameRead.good_eq` is the case
`PublicCheck.pruned`. -/
theorem Decoder.SameRead.good_eq_chk {cs cs' : List C} (h : E.SameRead Kc cs cs') (hd : Hd)
    (hp : Fin G.pins → F128) (pub : Pub (sorts Fp Fq2) (kind p) Stmt Hd (Fin G.pins → F128)) :
    E.goodChk (Why := Why) D hd hp (hd, pub, groupsOf G (E.nh + E.np) cs) =
      E.goodChk (Why := Why) D hd hp (hd, pub, groupsOf G (E.nh + E.np) cs') := by
  unfold Decoder.goodChk goodWith
  dsimp only
  rw [h.frame, h.bad]

omit [Fintype Fp] [Fintype Fq2] [Fintype C] in
/-- The check at the end of an attempt reads the challenges of the opening through the coins
of the frame and the rejected challenges. -/
theorem Decoder.SameRead.good_eq {cs cs' : List C} (h : E.SameRead Kc cs cs') (hd : Hd)
    (hp : Fin G.pins → F128) (pub : Pub (sorts Fp Fq2) (kind p) Stmt Hd (Fin G.pins → F128)) :
    E.good (Why := Why) D hd hp (hd, pub, groupsOf G (E.nh + E.np) cs) =
      E.good (Why := Why) D hd hp (hd, pub, groupsOf G (E.nh + E.np) cs') :=
  Decoder.SameRead.good_eq_chk (chk := PublicCheck.pruned S) D h hd hp pub

variable [chk : PublicCheck S] in
/-- `Decoder.SameRead.lastOpened_eq` for the check of a `PublicCheck`: the same statement with
`Decoder.goodChk` in place of `Decoder.good`. `Decoder.SameRead.lastOpened_eq` is the case
`PublicCheck.pruned`. -/
theorem Decoder.SameRead.lastOpened_eq_chk {cs cs' : List C} (h : E.SameRead Kc cs cs')
    (j₀ : Fin (m₁ + m₂)) (x : Stmt) (w : Wit)
    (ω : ProverTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128)) :
    lastOpenedOf Kc j₀ (((romLayoutChk (Why := Why) E D M piv Sat).prover x w).last ω cs) =
      lastOpenedOf Kc j₀ (((romLayoutChk (Why := Why) E D M piv Sat).prover x w).last ω cs') := by
  change lastOpenedOf Kc j₀ (if cs.length = E.nh + E.np + G.groups then
      stagedAttempt (game M (replay (Why := Why) P header) (schedule p))
        (E.rounds (Why := Why) M) D piv (blindSq p P.witnessWords) E.frame
        (E.goodChk (Why := Why) D) x w ω cs else none) =
    lastOpenedOf Kc j₀ (if cs'.length = E.nh + E.np + G.groups then
      stagedAttempt (game M (replay (Why := Why) P header) (schedule p))
        (E.rounds (Why := Why) M) D piv (blindSq p P.witnessWords) E.frame
        (E.goodChk (Why := Why) D) x w ω cs' else none)
  rw [h.length]
  split_ifs
  · exact lastOpenedOf_stagedAttempt_congr _ _ D piv _ _ _ Kc j₀ x w ω h.header h.tape
      (fun hd hp pub => h.good_eq_chk D hd hp pub) h.pos₁
  · rfl

/-- **The positions of the last opening of a response of the prover of the layout in rounds
are read from the decoded coins.** The response holds the challenges of the opening
themselves, so it is not the same for two lists that are read alike; its opened positions
are. -/
theorem Decoder.SameRead.lastOpened_eq {cs cs' : List C} (h : E.SameRead Kc cs cs')
    (j₀ : Fin (m₁ + m₂)) (x : Stmt) (w : Wit)
    (ω : ProverTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128)) :
    lastOpenedOf Kc j₀ (((romLayout (Why := Why) E D M piv Sat).prover x w).last ω cs) =
      lastOpenedOf Kc j₀ (((romLayout (Why := Why) E D M piv Sat).prover x w).last ω cs') :=
  Decoder.SameRead.lastOpened_eq_chk (chk := PublicCheck.pruned S) D M piv Sat h j₀ x w ω

end Read

section Wide

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd : Type} {p : Profile} {G : Geometry} {S : Placement G}
  {header : Stmt → HC → Hd} {k : ℕ}
  {E : Decoder p Fp Fq2 Stmt HC Hd header G (Fin k → Block)} {Why : Type}
  {P : Compiled p Fp Fq2 Stmt Hd (Fin G.pins → F128)}
  (D : LayoutS.DataLayout S (DataIdx p P.witnessWords)) (piv : Fin G.pins → S.PadIdx)
  (Src : Source p Fp Fq2 Stmt Hd (Fin G.pins → F128))
  (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
  (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin G.pins → F128)
    (Data p P.witnessWords))
  (Sat : Stmt → Wit → Prop) {h₁ h₂ : ℕ}
  {Kc : ColumnCode F128 G Hd (Fin G.groups → Fin k → Block) (2 ^ h₁) (2 ^ h₂)}

/-- The columns of the second tree are read from the decoded coins. -/
theorem Decoder.SameRead.wideRows₂_eq {cs cs' : List (Fin k → Block)}
    (h : E.SameRead Kc cs cs') (x : Stmt) (w : Wit)
    (ω : ProverTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128)) :
    wideRows₂ E Why D Src Cm M₀ Kc x w ω cs = wideRows₂ E Why D Src Cm M₀ Kc x w ω cs' := by
  funext j
  unfold wideRows₂ CompactS.rows₂
  rw [show (E.rounds (Why := Why) (tableModel P Cm Src M₀)).headerCoins cs =
    (E.rounds (Why := Why) (tableModel P Cm Src M₀)).headerCoins cs' from h.header, h.frame]

omit [Fintype Fp] [Fintype Fq2] in
/-- The positions of the first opening are read from the decoded coins. -/
theorem Decoder.SameRead.wideOpened₁_eq {cs cs' : List (Fin k → Block)}
    (h : E.SameRead Kc cs cs') (x : Stmt) : wideOpened₁ E Kc x cs = wideOpened₁ E Kc x cs' := by
  unfold wideOpened₁ ColumnCode.opened₀
  rw [h.header, h.pos₀]

variable [chk : PublicCheck S] in
/-- `Decoder.SameReads.squeezeL_msg_eq` for the check of a `PublicCheck`: the same statement with
`Decoder.goodChk` in place of `Decoder.good`. `Decoder.SameReads.squeezeL_msg_eq` is the case
`PublicCheck.pruned`. -/
theorem Decoder.SameReads.squeezeL_msg_eq_chk (ws : List ℕ) {sh sh' : List (Fin k → Block)}
    {bs bs' : List Block} (hl : bs.length = bs'.length)
    (h : E.SameReads Kc (Rounds.regroup ws sh bs) (Rounds.regroup ws sh' bs')) (x : Stmt)
    (w : Wit) (ω : ProverTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128)) :
    (((wideLayoutChk E Why D piv Src Cm M₀ Sat).prover x w).squeezeL
        ((wideLayoutChk E Why D piv Src Cm M₀ Sat).halt x) ws sh).msg ω bs =
      (((wideLayoutChk E Why D piv Src Cm M₀ Sat).prover x w).squeezeL
        ((wideLayoutChk E Why D piv Src Cm M₀ Sat).halt x) ws sh').msg ω bs' := by
  change ((if Rounds.atStart ws bs.length then some _ else none, _) : Option _ × Bool) =
    (if Rounds.atStart ws bs'.length then some _ else none, _)
  rw [hl, h.self.msg_eq_chk D _ piv Sat x w ω, h.halt_eq_chk D _ piv Sat x w ω]

/-- **A message of the game of the squeezes is read from the decoded coins of the completed
rounds.** Two lists of squeezes of one length, each with its shadows, give the same message
and the same flag if the decoder reads the first parts of their completed wide challenges
alike. -/
theorem Decoder.SameReads.squeezeL_msg_eq (ws : List ℕ) {sh sh' : List (Fin k → Block)}
    {bs bs' : List Block} (hl : bs.length = bs'.length)
    (h : E.SameReads Kc (Rounds.regroup ws sh bs) (Rounds.regroup ws sh' bs')) (x : Stmt)
    (w : Wit) (ω : ProverTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128)) :
    (((wideLayout E Why D piv Src Cm M₀ Sat).prover x w).squeezeL
        ((wideLayout E Why D piv Src Cm M₀ Sat).halt x) ws sh).msg ω bs =
      (((wideLayout E Why D piv Src Cm M₀ Sat).prover x w).squeezeL
        ((wideLayout E Why D piv Src Cm M₀ Sat).halt x) ws sh').msg ω bs' :=
  Decoder.SameReads.squeezeL_msg_eq_chk (chk := PublicCheck.pruned S) D piv Src Cm M₀ Sat ws hl h x
    w ω

variable [chk : PublicCheck S] in
/-- `lastOpenedOf_squeeze_eq_empty_of_flag` for the check of a `PublicCheck`: the same statement
with `Decoder.goodChk` in place of `Decoder.good`. `lastOpenedOf_squeeze_eq_empty_of_flag` is the
case `PublicCheck.pruned`. -/
theorem lastOpenedOf_squeeze_eq_empty_of_flag_chk (hq : 0 < G.queries₁)
    (j₀ : Fin (2 ^ h₁ + 2 ^ h₂)) (ws : List ℕ) (x : Stmt) (w : Wit)
    (ω : ProverTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128))
    (a : Fin ws.length → Fin k → Block) (bs ext : List Block)
    (hflag : Rounds.flagStop ((((wideLayoutChk E Why D piv Src Cm M₀ Sat).prover x w).squeeze
      ((wideLayoutChk E Why D piv Src Cm M₀ Sat).halt x) ws).rounds (ω, a) [] bs) = true) :
    lastOpenedOf Kc j₀ ((((wideLayoutChk E Why D piv Src Cm M₀ Sat).prover x w).squeeze
      ((wideLayoutChk E Why D piv Src Cm M₀ Sat).halt x) ws).last (ω, a) (bs ++ ext)) = ∅ := by
  by_contra hne
  have hsome := (nonempty_lastOpenedOf_iff Kc hq j₀ _).mp (Finset.nonempty_iff_ne_empty.mpr hne)
  have hno := fun i hi => romLayout_halt_eq_false_chk (Satisfies := Sat) E x w ω
    (Rounds.regroup ws (List.ofFn a) (bs ++ ext)) hsome i hi
  have hf := Rounds.Prover.squeeze_flagStop_eq_false _ _ ws (ω, a) (bs ++ ext) hno bs.length
    (by rw [List.length_append]; omega)
  rw [List.take_left' rfl, hflag] at hf
  cases hf

/-- **A run of the squeezes that a flag stopped opens nothing at the end.** If a message of
the run after the blocks `bs` is flagged, the response after any more blocks has no opened
position: a response with an opened position passes, and a run that passes has no flag
(`romLayout_halt_eq_false`). `hq`: an opening of level 1 has a position. -/
theorem lastOpenedOf_squeeze_eq_empty_of_flag (hq : 0 < G.queries₁)
    (j₀ : Fin (2 ^ h₁ + 2 ^ h₂)) (ws : List ℕ) (x : Stmt) (w : Wit)
    (ω : ProverTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128))
    (a : Fin ws.length → Fin k → Block) (bs ext : List Block)
    (hflag : Rounds.flagStop ((((wideLayout E Why D piv Src Cm M₀ Sat).prover x w).squeeze
      ((wideLayout E Why D piv Src Cm M₀ Sat).halt x) ws).rounds (ω, a) [] bs) = true) :
    lastOpenedOf Kc j₀ ((((wideLayout E Why D piv Src Cm M₀ Sat).prover x w).squeeze
      ((wideLayout E Why D piv Src Cm M₀ Sat).halt x) ws).last (ω, a) (bs ++ ext)) = ∅ :=
  lastOpenedOf_squeeze_eq_empty_of_flag_chk (chk := PublicCheck.pruned S) D piv Src Cm M₀ Sat hq j₀
    ws x w ω a bs ext hflag

end Wide

end Recovery

end PQZcash.Hinoki.ZK
