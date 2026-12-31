module

public import PQZcash.Hinoki.ZK.CompactSDecode
public import PQZcash.Hinoki.ZK.OpeningRounds
public import PQZcash.Hinoki.ZK.GoodS

@[expose] public section

/-!
# The placement S in rounds

`CompactSDecode.lean` proves the success-only statement and the random-oracle statement for a
prover in rounds from a `DecodedLayout`, whose fields identify the game in rounds with the
staged game of `CompactS.lean`. This file builds that layout for the placement S and proves its
fields. The theorems here have no hypothesis about the layout of the opening.

## The game in rounds

There are `nh + np + G.groups` rounds. A challenge is a value of one type `C`.

* Rounds `0, …, nh - 1` draw the header coins. The message before challenge `nh` is the pins.
* Rounds `nh, …, nh + np - 1` are the prefix. A `PrefixRounds` gives the message of the prover
  before each challenge and the decoding of the coins.
* Rounds `nh + np, …` are the opening. Challenge `nh + np + i` is group `i` of the coins of
  `OpeningRounds.lean`. The message before it is `Disclosures.stage` of the coins so far,
  evaluated at the committed word: the rows that `prove_or_verify` sends at that point. The
  last message, `openColumns₁C`, is in the final response.
* The final response is the passing view of the staged game, or `none`. The test `goodR` of a
  view in rounds asks that it is not `none`.
* `roundsHalt` stops the run when the pin solve fails, tested after the header challenges, or
  when `stop` holds of the header and the challenges of the opening so far. `stopOn bad` is the
  stop on a rejected challenge, tested when the challenge is drawn, and `goodWith bad good` is
  a check that fails on it (`goodWith_eq_false_of_stopOn`). `zeroBad` is the test of a zero
  fold challenge or batching scalar: every one of the opening, hypothesis H0 of
  `notes/coverage.md`.

A frame is `Frame B G Hd (Fin G.groups → C)`: the coins of the opening from one challenge for
each group. `groupFrame pinDir pinMid rd` reads group `i` with `rd hd (oc i)`, a whole coin
record of which the fields of group `i` are used. `rd` may be the constructor of
`NovelCoins.lean` on a decoding of the challenge.

## Results

* `placementSLayout`: the `DecodedLayout`. Its fields are proved: `placementS_hid` (the view
  in rounds of a passing attempt is `liftView` of its staged view, message by message, by
  `msg_take_eq_liftMsg`), `placementS_hrec`, `placementS_hgood`, `placementS_dec_close`.
* `rounds_split`: the rounds before and after the second commitment of `prove_or_verify`.

## Hypotheses that remain

* `Pr : PrefixRounds`: the prefix in rounds. `recH_header` and `recV_real` say that the header and
  the final public state record their coins. `msg_shown` says that the messages of a completed
  prefix are public values of its final state.
* `hF : F.InRounds`: the frame reads group `i` from challenge `i` only. Proved for
  `groupFrame` (`groupFrame_inRounds`).
* `hstop`: a stop of the opening is a failure of the check. Proved for `stopOn` and `goodWith`.
* `hsim`, `hunit`, `hcov`: the hypotheses of `placementS_staged_successOnly_hvzk_capstone`.

## What is not covered

* A public abort of the prefix is not a stop of the game in rounds. The prover plays such an
  attempt to its end and it fails. What is kept has the same law for a prover that stops there
  (`Rounds.Prover.interleaved_passed`), but the hashed prover of the theorems plays on.
* The simulator `simLaw` has no witness among its arguments. It reads `Γ` through `header`,
  `sim` and `query`, and `Pr` through `decH`, `decV`, `recH`, `recV` and `shown`.
* A group of coins is one challenge. The implementation draws each field element of a group
  with its own hash, and the positions by a loop whose number of draws is random
  (`RoundsDecode.lean`).
* The pins are sent after the header challenges and before the prefix, as in the staged game.
* No proof of work. The columns of the second tree are in `PlacementSColumns.lean`.
* No bound on the probability that an attempt fails.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle LinearMap Module
open scoped ENNReal

/-! ## Lists of challenges -/

section Lists

variable {α : Type*}

/-- Cutting a list after `j` entries does not change entry `i < j`. The coins read from a
prefix of the challenges agree with those of the whole list through it. -/
theorem getD_take_of_lt (l : List α) (d : α) {i j : ℕ} (h : i < j) :
    (l.take j).getD i d = l.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, h, ↓reduceIte]

/-- Entry `i` of a list without its first `a` entries is entry `a + i` of the list. -/
theorem getD_drop (l : List α) (d : α) (a i : ℕ) : (l.drop a).getD i d = l.getD (a + i) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- Entry `k < n` of `List.ofFn f` is `f k`. -/
theorem getD_ofFn {n : ℕ} (f : Fin n → α) (d : α) {k : ℕ} (hk : k < n) :
    (List.ofFn f).getD k d = f ⟨k, hk⟩ := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hk, ↓reduceDIte, Option.getD_some]

/-- The challenges `a, …, a + m - 1` among the first `j` of a list, as a prefix of the list of
these `m` challenges. -/
theorem drop_take_eq_ofFn_take [Inhabited α] (l : List α) (a m j : ℕ) (hl : a + m ≤ l.length) :
    ((l.take j).drop a).take m =
      (List.ofFn fun i : Fin m => l.getD (a + i) default).take (min (j - a) m) := by
  refine List.ext_getElem? fun k => ?_
  simp only [List.getElem?_take, List.getElem?_drop, List.getElem?_ofFn,
    List.getD_eq_getElem?_getD]
  by_cases hk : k < m
  · have hlt : a + k < l.length := by omega
    by_cases hkj : a + k < j
    · have h3 : k < min (j - a) m := by omega
      simp only [hk, hkj, h3, ↓reduceIte, ↓reduceDIte, List.getElem?_eq_getElem hlt,
        Option.getD_some]
    · have h3 : ¬k < min (j - a) m := by omega
      simp only [hk, hkj, h3, ↓reduceIte]
  · have h3 : ¬k < min (j - a) m := by omega
    simp only [hk, h3, ↓reduceIte]

end Lists

namespace Rounds

variable {Ω C M Z : Type*}

/-- Entry `j` of a transcript: the message that reads the challenges before `j`, and challenge
`j`. -/
theorem Prover.getElem?_rounds (G : Prover Ω C M Z) (ω : Ω) (pre tail : List C) (j : ℕ) :
    (G.rounds ω pre tail)[j]? = tail[j]?.map fun c => (G.msg ω (pre ++ tail.take j), c) := by
  induction tail generalizing pre j with
  | nil => simp [Prover.rounds]
  | cons c t ih =>
    cases j with
    | zero => simp [Prover.rounds]
    | succ j => simp [Prover.rounds, ih]

/-- The transcript on given challenges, from its messages. -/
theorem Prover.rounds_ofFn (G : Prover Ω C M Z) (ω : Ω) {n : ℕ} (f : Fin n → C) (m : Fin n → M)
    (h : ∀ j : Fin n, G.msg ω ((List.ofFn f).take j) = m j) :
    G.rounds ω [] (List.ofFn f) = List.ofFn fun j => (m j, f j) := by
  refine List.ext_getElem? fun j => ?_
  rw [Prover.getElem?_rounds, List.nil_append]
  by_cases hj : j < n
  · simp only [List.getElem?_ofFn, hj, ↓reduceDIte, Option.map_some, h ⟨j, hj⟩]
  · simp only [List.getElem?_ofFn, hj, ↓reduceDIte, Option.map_none]

end Rounds

/-- An independent pair, mapped in each coordinate. -/
theorem prodLaw_map_prodMap {α β α' β' : Type*} (p : PMF α) (q : PMF β) (f : α → α')
    (g : β → β') :
    (prodLaw p q).map (fun ab => (f ab.1, g ab.2)) = prodLaw (p.map f) (q.map g) := by
  simp only [prodLaw, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]

/-- Three blocks of independent uniform challenges, each decoded by itself. -/
theorem map_uniform_three_blocks {C K₁ K₂ : Type*} [Fintype C] [Nonempty C] (a b c : ℕ)
    (f₁ : (Fin a → C) → K₁) (f₂ : (Fin b → C) → K₂) :
    (uniform (Fin (a + b + c) → C)).map (fun f =>
      (f₁ fun i => f (Fin.castAdd c (Fin.castAdd b i)),
        (f₂ fun i => f (Fin.castAdd c (Fin.natAdd a i)), fun i => f (Fin.natAdd (a + b) i)))) =
      prodLaw ((uniform (Fin a → C)).map f₁)
        (prodLaw ((uniform (Fin b → C)).map f₂) (uniform (Fin c → C))) := by
  let e : (Fin (a + b + c) → C) ≃ (Fin a → C) × ((Fin b → C) × (Fin c → C)) :=
    ((Fin.appendEquiv (a + b) c).symm.trans
      (Equiv.prodCongr (Fin.appendEquiv a b).symm (Equiv.refl _))).trans (Equiv.prodAssoc _ _ _)
  have h1 : (fun f : Fin (a + b + c) → C =>
      (f₁ fun i => f (Fin.castAdd c (Fin.castAdd b i)),
        (f₂ fun i => f (Fin.castAdd c (Fin.natAdd a i)), fun i => f (Fin.natAdd (a + b) i)))) =
      (fun t : (Fin a → C) × ((Fin b → C) × (Fin c → C)) =>
        (f₁ t.1, (fun u : (Fin b → C) × (Fin c → C) => (f₂ u.1, id u.2)) t.2)) ∘ e := rfl
  rw [h1, ← PMF.map_comp, map_uniform_equiv e, ← prodLaw_uniform, ← prodLaw_uniform,
    prodLaw_map_prodMap _ _ f₁ (fun u : (Fin b → C) × (Fin c → C) => (f₂ u.1, id u.2)),
    prodLaw_map_prodMap _ _ f₂ id, PMF.map_id]

namespace Interactive

/-- A message of the compact game in rounds: the pins, when they are sent, the message of the
prefix, and the later rows of the opening that are sent with it. -/
structure RoundMsg (Pins Mp B : Type*) where
  /-- The pins. They are sent once, after the header coins. -/
  pins : Option Pins
  /-- The message of the prefix. -/
  pre : Mp
  /-- The later rows of the opening, as values. -/
  rows : List B

section PrefixRounds

variable {B Stmt Wit HC Hd Pins TP TV CS Ab Pub Data : Type*} [CommRing B] [AddCommGroup Data]
  [Module B Data]

/-- A prefix game in rounds. The header coins are decoded from `nh` challenges and the
verifier's coins of the prefix from `np` challenges. `msg` is the message of the prover before
each challenge of the prefix, and one more after the last, as a function of the challenges of
the prefix that it has seen.

* `decH_close`, `decV_close`: the decoded coins are close to the coins of the game.
* `recH_header`, `recV_real`: the header and the final public state of a completed prefix
  record their coins.
* `msg_shown`: the messages of a completed prefix are the public values `shown` of its final
  public state. -/
structure PrefixRounds (Γ : PrefixGame B Stmt Wit HC Hd Pins TP TV CS Ab Pub Data)
    (τ : Tapes HC TP TV CS) (nh np : ℕ) (C Mp : Type*) [Fintype C] [Inhabited C]
    (εh εv : ℝ≥0∞) where
  /-- The header coins, from their challenges. -/
  decH : (Fin nh → C) → HC
  decH_close : EventClose ((uniform (Fin nh → C)).map decH) τ.header εh
  /-- The header coins, from the header. -/
  recH : Stmt → Hd → HC
  recH_header : ∀ x hc, recH x (Γ.header x hc) = hc
  /-- The verifier's coins of the prefix, from their challenges. -/
  decV : (Fin np → C) → TV
  decV_close : EventClose ((uniform (Fin np → C)).map decV) τ.verifier εv
  /-- The verifier's coins of the prefix, from the final public state. -/
  recV : Stmt → Hd → Pins → Pub → TV
  recV_real : ∀ x w hd h s v pub, Γ.real x w hd h s v = .done pub → recV x hd h pub = v
  /-- The message of the prover after the given challenges of the prefix. -/
  msg : Stmt → Wit → Hd → Pins → TP → List C → Mp
  /-- Message `i` of a completed prefix, from its final public state. -/
  shown : Stmt → Hd → Pins → Pub → ℕ → Mp
  msg_shown : ∀ x w hd h s (cs : Fin np → C) pub, Γ.real x w hd h s (decV cs) = .done pub →
    ∀ i ≤ np, msg x w hd h s ((List.ofFn cs).take i) = shown x hd h pub i

variable {Γ : PrefixGame B Stmt Wit HC Hd Pins TP TV CS Ab Pub Data} {τ : Tapes HC TP TV CS}
  {nh np : ℕ} {C Mp : Type*} [Fintype C] [Inhabited C] {εh εv : ℝ≥0∞}

/-- The header coins that a list of challenges gives. Missing challenges read as `default`. -/
def PrefixRounds.headerCoins (Pr : PrefixRounds Γ τ nh np C Mp εh εv) (cs : List C) : HC :=
  Pr.decH fun i : Fin nh => cs.getD i default

/-- The verifier's coins of the prefix that a list of challenges gives. -/
def PrefixRounds.prefixCoins (Pr : PrefixRounds Γ τ nh np C Mp εh εv) (cs : List C) : TV :=
  Pr.decV fun i : Fin np => cs.getD (nh + i) default

/-- The header coins read only the first `nh` challenges, so any prefix that holds them gives
the same coins. -/
theorem PrefixRounds.headerCoins_take (Pr : PrefixRounds Γ τ nh np C Mp εh εv) (cs : List C)
    {j : ℕ} (hj : nh ≤ j) : Pr.headerCoins (cs.take j) = Pr.headerCoins cs := by
  unfold PrefixRounds.headerCoins
  refine congrArg Pr.decH (funext fun i => getD_take_of_lt _ _ (by omega))

/-- The verifier's coins of the prefix read only the first `nh + np` challenges, so any prefix
that holds them gives the same coins. -/
theorem PrefixRounds.prefixCoins_take (Pr : PrefixRounds Γ τ nh np C Mp εh εv) (cs : List C)
    {j : ℕ} (hj : nh + np ≤ j) : Pr.prefixCoins (cs.take j) = Pr.prefixCoins cs := by
  unfold PrefixRounds.prefixCoins
  refine congrArg Pr.decV (funext fun i => getD_take_of_lt _ _ (by omega))

end PrefixRounds

end Interactive

namespace CompactS

open Fold Peel Level Disclosures LayoutS Interactive

section Frame

variable {B : Type*} [Field B] {G : Geometry} {Hd C : Type*} [Inhabited C]

/-- The frame that reads the coins of the opening group by group: group `i` of
`Disclosures.assemble` is read from challenge `i` by `rd`. The binding points are a function of
the header. -/
def groupFrame (pinDir : Hd → Fin G.pins → Fin G.lanes₀ → B)
    (pinMid : Hd → Fin G.pins → Point B (Final B G) G.lanes₁) (rd : Hd → C → Coins B G) :
    Frame B G Hd (Fin G.groups → C) where
  pinDir := pinDir
  pinMid := pinMid
  coins hd oc := assemble (pinDir hd) (pinMid hd) fun i =>
    rd hd (if h : i < G.groups then oc ⟨i, h⟩ else default)
  pinDir_coins _ _ := rfl
  pinMid_coins _ _ := rfl

/-- The challenges of the groups of the opening, from position `a` of a list of challenges.
Missing challenges read as `default`. -/
def groupsOf (G : Geometry) (a : ℕ) (cs : List C) : Fin G.groups → C :=
  fun i => cs.getD (a + i) default

/-- The coins read from the first `j` challenges agree with the coins read from all of them on
the groups before `j - a`. -/
theorem groupFrame_agreeBefore (pinDir : Hd → Fin G.pins → Fin G.lanes₀ → B)
    (pinMid : Hd → Fin G.pins → Point B (Final B G) G.lanes₁) (rd : Hd → C → Coins B G)
    (hd : Hd) (a : ℕ) (cs : List C) (j : ℕ) :
    ((groupFrame pinDir pinMid rd).coins hd (groupsOf G a (cs.take j))).AgreeBefore
      ((groupFrame pinDir pinMid rd).coins hd (groupsOf G a cs)) (j - a) := by
  change (assemble (pinDir hd) (pinMid hd) fun i =>
      rd hd (if h : i < G.groups then groupsOf G a (cs.take j) ⟨i, h⟩ else default)).AgreeBefore
    (assemble (pinDir hd) (pinMid hd) fun i =>
      rd hd (if h : i < G.groups then groupsOf G a cs ⟨i, h⟩ else default)) (j - a)
  refine assemble_agreeBefore (pinDir hd) (pinMid hd) fun i hi => ?_
  by_cases h : i < G.groups
  · simp only [h, ↓reduceDIte, groupsOf]
    rw [getD_take_of_lt _ _ (by omega)]
  · simp only [h, ↓reduceDIte]

variable [DecidableEq B]

/-- The values of the later rows, as a list. -/
theorem ofFn_LmapC (κ : Coins B G) (ℓ' : Dual B (Words B G)) (word : Words B G) :
    List.ofFn (LmapC κ ℓ' word) = (laterRowsC κ ℓ').map fun φ => φ word := by
  refine List.ext_getElem (by simp [length_laterRowsC]) fun i h₁ h₂ => ?_
  simp [LmapC]

end Frame

/-! ## The prover in rounds -/

section Layout

variable {B : Type} [Field B] [DecidableEq B] [Fintype B] {G : Geometry} {Hd C : Type*}
  [Fintype C] [Inhabited C] {S : Placement G} {ι Pub : Type*} [Fintype ι] [DecidableEq ι]
  {Stmt Wit HC TV CS Ab : Type*} {TP : Type} {Mp : Type*} [Inhabited Mp]
  (Γ : PrefixGame B Stmt Wit HC Hd (Fin G.pins → B) TP TV CS Ab Pub (ι → B))
  {τ : Tapes HC TP TV CS} {nh np : ℕ} {εh εv : ℝ≥0∞} (Pr : PrefixRounds Γ τ nh np C Mp εh εv)
  (D : DataLayout S ι) (piv : Fin G.pins → S.PadIdx) (u : ι)
  (F : Frame B G Hd (Fin G.groups → C))
  (good : Hd → (Fin G.pins → B) → Hd × Pub × (Fin G.groups → C) → Bool)
  (stop : Hd → List C → Bool)

/-- The view of the late-checked game of the placement S with the challenges of the opening as
its coins. -/
abbrev StagedView (B : Type) (G : Geometry) (Hd Ab Pub C : Type*) :=
  View Hd (Fin G.pins → B) Ab
    fun _ : Hd × Pub × (Fin G.groups → C) => Option (Fin G.laterCount → B)

/-- The values of message `s` of the opening on the word, after a completed prefix. After an
aborted prefix the prover sends nothing. -/
def stageVals (hd : Hd) (word : Words B G) (oc : Fin G.groups → C) (s : ℕ) :
    Result Ab Pub → List B
  | .done pub => (stage (F.coins hd oc) (D.extend (Γ.query pub)) s).map fun φ => φ word
  | .abort _ => []

/-- What is kept of the staged attempt on the coins that a list of challenges gives. -/
def stagedAttempt (x : Stmt) (w : Wit) (ω : TP × (S.PadIdx → B)) (cs : List C) :
    Option (StagedView B G Hd Ab Pub C) :=
  doneView (realRunChecked (Γ.withCoins (Fin G.groups → C)) (layout D F piv u Γ.query)
    (lateCheck good) x w
    (Pr.headerCoins cs, ω.1, ω.2, (Pr.prefixCoins cs, groupsOf G (nh + np) cs)))

/-- The prover of the placement S in rounds. Its private state is the tape of the prefix and
the pads. It has `nh + np + G.groups` rounds: the header coins, the coins of the prefix, and the
groups of coins of the opening. After `j` challenges it sends:

* the pins, if `j = nh`;
* the message of the prefix after `j - nh` of its challenges, if `nh ≤ j`;
* message `j - (nh + np)` of the opening (`Disclosures.stage`), if `nh + np ≤ j`.

Every message reads the challenges through `cs`, the list of those drawn so far. The final
response is the view of the staged game, if the attempt passes. -/
def roundsProver (x : Stmt) (w : Wit) :
    Rounds.Prover (TP × (S.PadIdx → B)) C (RoundMsg (Fin G.pins → B) Mp B)
      (Option (StagedView B G Hd Ab Pub C)) where
  msg ω cs :=
    { pins := if cs.length = nh then
          some (F.J (Γ.header x (Pr.headerCoins cs)) (D.E (Γ.data x w ω.1) + P S ω.2))
        else none
      pre := if nh ≤ cs.length then
          Pr.msg x w (Γ.header x (Pr.headerCoins cs))
            (F.J (Γ.header x (Pr.headerCoins cs)) (D.E (Γ.data x w ω.1) + P S ω.2)) ω.1
            ((cs.drop nh).take np)
        else default
      rows := if nh + np ≤ cs.length then
          stageVals Γ D F (Γ.header x (Pr.headerCoins cs)) (D.E (Γ.data x w ω.1) + P S ω.2)
            (groupsOf G (nh + np) cs) (cs.length - (nh + np))
            (Γ.real x w (Γ.header x (Pr.headerCoins cs))
              (F.J (Γ.header x (Pr.headerCoins cs)) (D.E (Γ.data x w ω.1) + P S ω.2)) ω.1
              (Pr.prefixCoins cs))
        else [] }
  last ω cs :=
    if cs.length = nh + np + G.groups then stagedAttempt Γ Pr D piv u F good x w ω cs else none

/-- The parts of a passing view of the staged game: header, pins, final public state of the
prefix, challenges of the opening, later rows. -/
def viewParts (v : StagedView B G Hd Ab Pub C) :
    Option (Hd × (Fin G.pins → B) × Pub × (Fin G.groups → C) × (Fin G.laterCount → B)) :=
  match v with
  | (hd, some (h, .done ⟨(_, pub, oc), some rest⟩)) => some (hd, h, pub, oc, rest)
  | _ => none

/-- Message `j` of a passing attempt, from the parts of its staged view. The later rows of the
opening are the slice of the list of all later rows at the offset of message `j - (nh + np)`. -/
def liftMsg (x : Stmt) (hd : Hd) (h : Fin G.pins → B) (pub : Pub) (oc : Fin G.groups → C)
    (rest : Fin G.laterCount → B) (j : ℕ) : RoundMsg (Fin G.pins → B) Mp B :=
  { pins := if j = nh then some h else none
    pre := if nh ≤ j then Pr.shown x hd h pub (min (j - nh) np) else default
    rows := if nh + np ≤ j then
        ((List.ofFn rest).drop ((List.range (j - (nh + np))).flatMap
          (stage (F.coins hd oc) (D.extend (Γ.query pub)))).length).take
            (stage (F.coins hd oc) (D.extend (Γ.query pub)) (j - (nh + np))).length
      else [] }

/-- The view in rounds of a passing attempt, from its staged view and the challenges. -/
def liftView (x : Stmt) (v : StagedView B G Hd Ab Pub C) (f : Fin (nh + np + G.groups) → C) :
    Rounds.View (RoundMsg (Fin G.pins → B) Mp B) C (Option (StagedView B G Hd Ab Pub C)) :=
  match viewParts v with
  | some (hd, h, pub, oc, rest) =>
      (List.ofFn fun j : Fin (nh + np + G.groups) => (liftMsg Γ Pr D F x hd h pub oc rest j, f j),
        some v)
  | none => ([], none)

/-- The coins of a passing view of the staged game. -/
def coinsOfView (x : Stmt) (v : StagedView B G Hd Ab Pub C) :
    HC × (TV × (Fin G.groups → C)) :=
  match viewParts v with
  | some (hd, h, pub, oc, _) => (Pr.recH x hd, (Pr.recV x hd h pub, oc))
  | none => (Pr.decH fun _ => default, (Pr.decV fun _ => default, fun _ => default))

/-- The public stop of the placement S in rounds. Once the header coins are drawn, the run
stops if the pin solve fails, or if `stop` holds of the header and the challenges of the opening
drawn so far. -/
def roundsHalt (x : Stmt) (tr : List (RoundMsg (Fin G.pins → B) Mp B × C)) : Bool :=
  decide (nh ≤ tr.length) &&
    (((layout D F piv u Γ.query).C (Γ.header x (Pr.headerCoins (tr.map Prod.snd)))).isNone ||
      stop (Γ.header x (Pr.headerCoins (tr.map Prod.snd))) ((tr.map Prod.snd).drop (nh + np)))

variable {Γ D piv u F good}

omit [Fintype B] [Fintype C] [Inhabited C] in
/-- A passing attempt of the staged game of the placement S, in full. -/
theorem doneView_placementS_eq_some {x : Stmt} {w : Wit}
    {c : HC × TP × (S.PadIdx → B) × (TV × (Fin G.groups → C))}
    {v : StagedView B G Hd Ab Pub C}
    (hv : doneView (realRunChecked (Γ.withCoins (Fin G.groups → C)) (layout D F piv u Γ.query)
      (lateCheck good) x w c) = some v) :
    ∃ pub, ((layout D F piv u Γ.query).C (Γ.header x c.1)).isSome = true ∧
      Γ.real x w (Γ.header x c.1)
        (F.J (Γ.header x c.1) (D.E (Γ.data x w c.2.1) + P S c.2.2.1)) c.2.1 c.2.2.2.1 =
          .done pub ∧
      good (Γ.header x c.1) (F.J (Γ.header x c.1) (D.E (Γ.data x w c.2.1) + P S c.2.2.1))
        (Γ.header x c.1, pub, c.2.2.2.2) = true ∧
      v = (Γ.header x c.1,
        some (F.J (Γ.header x c.1) (D.E (Γ.data x w c.2.1) + P S c.2.2.1),
          .done ⟨(Γ.header x c.1, pub, c.2.2.2.2),
            some (LmapC (F.coins (Γ.header x c.1) c.2.2.2.2) (D.extend (Γ.query pub))
              (D.E (Γ.data x w c.2.1) + P S c.2.2.1))⟩)) := by
  obtain ⟨pub₁, hC, hreal, hg, rfl⟩ := doneView_realRunChecked_eq_some _ _ hv
  change (Γ.real x w (Γ.header x c.1)
    (F.J (Γ.header x c.1) (D.E (Γ.data x w c.2.1) + P S c.2.2.1)) c.2.1 c.2.2.2.1).map
      (fun pub => (Γ.header x c.1, pub, c.2.2.2.2)) = .done pub₁ at hreal
  cases hr : Γ.real x w (Γ.header x c.1)
      (F.J (Γ.header x c.1) (D.E (Γ.data x w c.2.1) + P S c.2.2.1)) c.2.1 c.2.2.2.1 with
  | abort e =>
    rw [hr] at hreal
    cases hreal
  | done pub =>
    rw [hr] at hreal
    cases hreal
    exact ⟨pub, hC, rfl, hg, rfl⟩

/-- The frame is read in rounds: the coins read from the first `j` challenges of a list agree
with the coins read from the whole list on the groups before `j - a`, where `a` is the position
of the first challenge of the opening. `groupFrame` has this property. -/
def Frame.InRounds (F : Frame B G Hd (Fin G.groups → C)) : Prop :=
  ∀ (hd : Hd) (a : ℕ) (cs : List C) (j : ℕ),
    (F.coins hd (groupsOf G a (cs.take j))).AgreeBefore (F.coins hd (groupsOf G a cs)) (j - a)

omit [DecidableEq B] [Fintype B] [Fintype C] in
/-- `groupFrame` is read in rounds (`Frame.InRounds`), from `groupFrame_agreeBefore`. This
discharges the hypothesis `hF` of `msg_take_eq_liftMsg` for the frame of the game. -/
theorem groupFrame_inRounds (pinDir : Hd → Fin G.pins → Fin G.lanes₀ → B)
    (pinMid : Hd → Fin G.pins → Point B (Final B G) G.lanes₁) (rd : Hd → C → Coins B G) :
    (groupFrame pinDir pinMid rd).InRounds :=
  groupFrame_agreeBefore pinDir pinMid rd

omit [Fintype B] in
/-- **Each message of the prover in rounds is the public message of the passing view.** Let the
prefix complete with the final public state `pub` on the coins that the challenges `cs` give.
Then the message after the first `j` challenges is `liftMsg` of the header, the pins, `pub`, the
challenges of the opening and the later rows of the word. The rows of the opening that are sent
before a challenge do not read it: this is `stage_congr` for a frame that is read in rounds. -/
theorem msg_take_eq_liftMsg (hF : F.InRounds) {x : Stmt} {w : Wit} (s : TP)
    (p : S.PadIdx → B) (cs : List C) (hlen : cs.length = nh + np + G.groups) {pub : Pub}
    (hreal : Γ.real x w (Γ.header x (Pr.headerCoins cs))
      (F.J (Γ.header x (Pr.headerCoins cs)) (D.E (Γ.data x w s) + P S p)) s
      (Pr.prefixCoins cs) = .done pub) {j : ℕ} (hj : j < nh + np + G.groups) :
    (roundsProver Γ Pr D piv u F good x w).msg (s, p) (cs.take j) =
      liftMsg Γ Pr D F x (Γ.header x (Pr.headerCoins cs))
        (F.J (Γ.header x (Pr.headerCoins cs)) (D.E (Γ.data x w s) + P S p)) pub
        (groupsOf G (nh + np) cs)
        (LmapC (F.coins (Γ.header x (Pr.headerCoins cs)) (groupsOf G (nh + np) cs))
          (D.extend (Γ.query pub)) (D.E (Γ.data x w s) + P S p)) j := by
  have hl : (cs.take j).length = j := by rw [List.length_take]; omega
  simp only [roundsProver, liftMsg, hl]
  congr 1
  · split_ifs with e
    · rw [Pr.headerCoins_take cs (by omega)]
    · rfl
  · split_ifs with e
    · rw [Pr.headerCoins_take cs e, drop_take_eq_ofFn_take cs nh np j (by omega)]
      exact Pr.msg_shown x w _ _ s _ pub hreal _ (min_le_right _ _)
    · rfl
  · split_ifs with e
    · rw [Pr.headerCoins_take cs (by omega), Pr.prefixCoins_take cs e, hreal]
      have hlt : j - (nh + np) < G.lanes₀ + G.lanes₁ + 6 := by
        unfold Geometry.groups at hj
        omega
      rw [ofFn_LmapC, laterRowsC_eq_flatMap, slice_flatMap _ _ hlt]
      exact congrArg (List.map _) (stage_congr (hF _ (nh + np) cs j) _)
    · rfl

omit [Fintype B] in
/-- **The identification.** On the same tape, pads and challenges, what is kept of the view in
rounds is `liftView` of what is kept of the staged attempt, and both fail together. -/
theorem placementS_hid (hF : F.InRounds) (x : Stmt) (w : Wit) (s : TP) (p : S.PadIdx → B)
    (f : Fin (nh + np + G.groups) → C) :
    Rounds.pass (fun v => v.2.isSome)
        ((roundsProver Γ Pr D piv u F good x w).view (s, p) (List.ofFn f)) =
      (stagedAttempt Γ Pr D piv u F good x w (s, p) (List.ofFn f)).map
        fun v => liftView Γ Pr D F x v f := by
  have hlast : (roundsProver Γ Pr D piv u F good x w).last (s, p) (List.ofFn f) =
      stagedAttempt Γ Pr D piv u F good x w (s, p) (List.ofFn f) := by
    simp only [roundsProver, List.length_ofFn, ↓reduceIte]
  cases hA : stagedAttempt Γ Pr D piv u F good x w (s, p) (List.ofFn f) with
  | none =>
    simp only [Rounds.pass, Rounds.Prover.view, hlast, hA, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte, Option.map_none]
  | some v =>
    obtain ⟨pub, -, hreal, -, rfl⟩ := doneView_placementS_eq_some hA
    have hrounds := (roundsProver Γ Pr D piv u F good x w).rounds_ofFn (s, p) f _
      (fun j => msg_take_eq_liftMsg Pr hF s p (List.ofFn f) List.length_ofFn hreal j.isLt)
    simp only [Rounds.pass, Rounds.Prover.view, hlast, hA, Option.isSome_some, ↓reduceIte,
      Option.map_some, hrounds]
    rfl

omit [Fintype B] [Inhabited Mp] in
/-- A passing view of the staged game records its coins. -/
theorem placementS_hrec {x : Stmt} {w : Wit} {s : TP} {p : S.PadIdx → B}
    {k : HC × (TV × (Fin G.groups → C))} {v : StagedView B G Hd Ab Pub C}
    (hv : doneView (realRunChecked (Γ.withCoins (Fin G.groups → C)) (layout D F piv u Γ.query)
      (lateCheck good) x w (k.1, s, p, k.2)) = some v) : coinsOfView Γ Pr x v = k := by
  obtain ⟨pub, -, hreal, -, rfl⟩ := doneView_placementS_eq_some hv
  change (Pr.recH x (Γ.header x k.1), (Pr.recV x _ _ pub, k.2.2)) = k
  rw [Pr.recH_header, Pr.recV_real _ _ _ _ _ _ _ hreal]

omit [Fintype B] in
/-- A view in rounds that passes belongs to a run that did not stop, at any round and after
the last one. `hstop` says that the stop of the opening is a failure of the public check. -/
theorem placementS_hgood
    (hstop : ∀ hd h pub (oc : Fin G.groups → C) (l : List C),
      (∀ i : Fin G.groups, (i : ℕ) < l.length → l.getD i default = oc i) →
        stop hd l = true → good hd h (hd, pub, oc) = false)
    (x : Stmt) (w : Wit) (ω : TP × (S.PadIdx → B)) (cs : List C)
    (hg : ((roundsProver Γ Pr D piv u F good x w).view ω cs).2.isSome = true) (i : ℕ)
    (hi : i ≤ cs.length) :
    roundsHalt Γ Pr D piv u F stop x
      ((roundsProver Γ Pr D piv u F good x w).rounds ω [] (cs.take i)) = false := by
  have hlen : cs.length = nh + np + G.groups := by
    by_contra hne
    simp [Rounds.Prover.view, roundsProver, hne] at hg
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hg
  have hv' : stagedAttempt Γ Pr D piv u F good x w ω cs = some v := by
    simpa only [Rounds.Prover.view, roundsProver, hlen, ↓reduceIte] using hv
  obtain ⟨pub, hC, hreal, hgd, -⟩ := doneView_placementS_eq_some hv'
  unfold roundsHalt
  rw [Rounds.Prover.map_snd_rounds, Rounds.Prover.length_rounds, List.length_take,
    min_eq_left hi]
  by_cases hin : nh ≤ i
  · rw [Pr.headerCoins_take cs hin]
    have h1 : ((layout D F piv u Γ.query).C (Γ.header x (Pr.headerCoins cs))).isNone = false := by
      cases hc : (layout D F piv u Γ.query).C (Γ.header x (Pr.headerCoins cs)) with
      | none =>
        rw [hc] at hC
        cases hC
      | some _ => rfl
    have h2 : stop (Γ.header x (Pr.headerCoins cs)) ((cs.take i).drop (nh + np)) = false := by
      by_contra hne
      rw [Bool.not_eq_false] at hne
      have hfalse := hstop (Γ.header x (Pr.headerCoins cs))
        (F.J (Γ.header x (Pr.headerCoins cs)) (D.E (Γ.data x w ω.1) + P S ω.2)) pub
        (groupsOf G (nh + np) cs) ((cs.take i).drop (nh + np)) (fun k hk => ?_) hne
      · exact Bool.noConfusion (hgd.symm.trans hfalse)
      · rw [List.length_drop, List.length_take] at hk
        rw [getD_drop, getD_take_of_lt _ _ (by omega)]
        rfl
    simp only [hin, decide_true, h1, h2, Bool.or_self, Bool.and_false]
  · simp only [hin, decide_false, Bool.false_and]

omit [DecidableEq B] [Fintype B] [Fintype ι] [DecidableEq ι] [Inhabited Mp] in
/-- The decoded challenges are within `εh + εv` of the coins of the staged game: the header
coins, the coins of the prefix, and the challenges of the opening, which are their own coins. -/
theorem placementS_dec_close :
    EventClose
      ((uniform (Fin (nh + np + G.groups) → C)).map fun f =>
        (Pr.headerCoins (List.ofFn f),
          (Pr.prefixCoins (List.ofFn f), groupsOf G (nh + np) (List.ofFn f))))
      (prodLaw τ.header (prodLaw τ.verifier (uniform (Fin G.groups → C)))) (εh + εv) := by
  have h : (fun f : Fin (nh + np + G.groups) → C =>
      (Pr.headerCoins (List.ofFn f),
        (Pr.prefixCoins (List.ofFn f), groupsOf G (nh + np) (List.ofFn f)))) =
      fun f => (Pr.decH fun i => f (Fin.castAdd G.groups (Fin.castAdd np i)),
        (Pr.decV fun i => f (Fin.castAdd G.groups (Fin.natAdd nh i)),
          fun i => f (Fin.natAdd (nh + np) i))) := by
    funext f
    refine Prod.ext (congrArg Pr.decH (funext fun i => ?_))
      (Prod.ext (congrArg Pr.decV (funext fun i => ?_)) (funext fun i => ?_))
    · exact getD_ofFn f default (by have := i.isLt; omega)
    · exact getD_ofFn f default (by have := i.isLt; omega)
    · exact getD_ofFn f default (by have := i.isLt; omega)
  rw [h, map_uniform_three_blocks]
  exact (Retry.eventClose_prodLaw Pr.decH_close
    (Retry.eventClose_prodLaw Pr.decV_close (EventClose.refl _))).mono (by rw [add_zero])

variable (Γ D piv u F good)

/-- **The layout of the placement S in rounds.** For a prefix in rounds `Pr`, a frame that is
read in rounds (`hF`), and a stop of the opening that is a failure of the public check
(`hstop`), the staged game of the placement S has a layout with decoded challenges. Its fields
`hid`, `hrec`, `hgood` and `dec_close` are proved above. -/
def placementSLayout (hF : F.InRounds) (Satisfies : Stmt → Wit → Prop)
    (hstop : ∀ hd h pub (oc : Fin G.groups → C) (l : List C),
      (∀ i : Fin G.groups, (i : ℕ) < l.length → l.getD i default = oc i) →
        stop hd l = true → good hd h (hd, pub, oc) = false) :
    DecodedLayout (Γ.withCoins (Fin G.groups → C)) (layout D F piv u Γ.query)
      (τ.withCoins (uniform (Fin G.groups → C))) Satisfies good (nh + np + G.groups) C
      (RoundMsg (Fin G.pins → B) Mp B) (Option (StagedView B G Hd Ab Pub C)) (εh + εv) where
  prover := roundsProver Γ Pr D piv u F good
  dec _ f :=
    (Pr.headerCoins (List.ofFn f),
      (Pr.prefixCoins (List.ofFn f), groupsOf G (nh + np) (List.ofFn f)))
  dec_close _ := placementS_dec_close Pr
  goodR _ v := v.2.isSome
  halt := roundsHalt Γ Pr D piv u F stop
  coinsOf := coinsOfView Γ Pr
  lift := liftView Γ Pr D F
  hgood x w ω cs hg i hi := placementS_hgood Pr stop hstop x w ω cs hg i hi.le
  hrec _ _ _ _ _ _ _ _ hv := placementS_hrec Pr hv
  hid x w _ s _ p f := placementS_hid Pr hF x w s p f

end Layout

/-! ## A stop on rejected challenges -/

section Stop

/-- The rounds of the opening split at the second commitment of `prove_or_verify`
(`pcs/beep/mod.rs:882`): the groups `0, …, lanes₀` are drawn before it, and the `lanes₁ + 4`
others after it. -/
theorem rounds_split (G : Geometry) (nh np : ℕ) :
    nh + np + G.groups = (nh + np + (G.lanes₀ + 1)) + (G.lanes₁ + 4) := by
  unfold Geometry.groups
  omega

variable {B : Type*} {G : Geometry} {Hd C Pub : Type*} [Inhabited C]

/-- The stop that fires when a challenge of the opening drawn so far is rejected by the public
test `bad`. It is tested on challenge `i` as soon as that challenge is drawn. -/
def stopOn (G : Geometry) (bad : Hd → ℕ → C → Bool) (hd : Hd) (l : List C) : Bool :=
  (List.finRange G.groups).any fun i => decide ((i : ℕ) < l.length) && bad hd i (l.getD i default)

/-- A public check that also rejects every challenge that `bad` rejects. -/
def goodWith (bad : Hd → ℕ → C → Bool)
    (good : Hd → (Fin G.pins → B) → Hd × Pub × (Fin G.groups → C) → Bool) (hd : Hd)
    (h : Fin G.pins → B) (pub : Hd × Pub × (Fin G.groups → C)) : Bool :=
  good hd h pub && !(List.finRange G.groups).any fun i => bad hd i (pub.2.2 i)

/-- A stop on a rejected challenge is a failure of the check `goodWith bad good`. -/
theorem goodWith_eq_false_of_stopOn (bad : Hd → ℕ → C → Bool)
    (good : Hd → (Fin G.pins → B) → Hd × Pub × (Fin G.groups → C) → Bool) (hd : Hd)
    (h : Fin G.pins → B) (pub : Pub) (oc : Fin G.groups → C) (l : List C)
    (hl : ∀ i : Fin G.groups, (i : ℕ) < l.length → l.getD i default = oc i)
    (hs : stopOn G bad hd l = true) : goodWith bad good hd h (hd, pub, oc) = false := by
  obtain ⟨i, -, hi⟩ := List.any_eq_true.mp hs
  rw [Bool.and_eq_true, decide_eq_true_eq] at hi
  have hany : ((List.finRange G.groups).any fun i => bad hd i (oc i)) = true :=
    List.any_eq_true.mpr ⟨i, List.mem_finRange i, by rw [← hl i hi.1]; exact hi.2⟩
  simp only [goodWith, hany, Bool.not_true, Bool.and_false]

/-- The test of hypothesis H0 of `notes/coverage.md` on one group of the opening, for coins read
by `rd`: a fold challenge or a batching scalar that the group draws is zero. Group `0` draws the
scalars of the first batch, group `k + 1` the fold challenge and the scalars of round `k` of level
0, group `lanes₀ + 3` the scalars of the batch at the switch, and group `lanes₀ + 4 + k` the fold
challenge and the scalars of round `k` of level 1. The other three groups draw points and
positions only, which are not tested. No group is rejected exactly when the coins satisfy
`LayoutS.H0` (`zeroBad_any_eq_false_iff`).

The Rust tests fewer coins: at `aebabca8` the challenge of the first fold only
(`pcs/beep/mod.rs:839-841`), and at common `a71b2fe4` the four fold challenges of level 0
(`:1446`). -/
def zeroBad [Field B] [DecidableEq B] (rd : Hd → C → Coins B G) (hd : Hd) (i : ℕ) (c : C) :
    Bool :=
  (decide (i = 0) &&
      (decide ((rd hd c).pinScale = 0) ||
        (List.finRange G.pins).any fun j => decide ((rd hd c).pinCoeff j = 0))) ||
    ((List.finRange G.lanes₀).any fun k =>
      decide ((k : ℕ) + 1 = i) &&
        (decide ((rd hd c).x₀ k = 0) || decide ((rd hd c).scale₀ k = 0) ||
          (List.finRange (G.deep₀ k)).any fun m => decide ((rd hd c).coeff₀ k m = 0))) ||
    (decide (i = G.lanes₀ + 3) &&
      (decide ((rd hd c).switchScale = 0) ||
        ((List.finRange G.switchPins).any fun j => decide ((rd hd c).switchCoeff j = 0)) ||
        (List.finRange G.queries₀).any fun a => decide ((rd hd c).columnCoeff a = 0))) ||
    ((List.finRange G.lanes₁).any fun k =>
      decide (G.lanes₀ + 4 + (k : ℕ) = i) &&
        (decide ((rd hd c).level₁.x k = 0) || decide ((rd hd c).level₁.scale k = 0) ||
          (List.finRange (G.deep₁ k)).any fun m => decide ((rd hd c).level₁.coeff k m = 0)))

omit [Inhabited C] in
/-- `zeroBad` accepts a group exactly when the coins that the group draws are nonzero. -/
theorem zeroBad_eq_false_iff [Field B] [DecidableEq B] (rd : Hd → C → Coins B G) (hd : Hd)
    (i : ℕ) (c : C) :
    zeroBad rd hd i c = false ↔
      (i = 0 → (rd hd c).pinScale ≠ 0 ∧ ∀ j, (rd hd c).pinCoeff j ≠ 0) ∧
      (∀ k : Fin G.lanes₀, (k : ℕ) + 1 = i →
        (rd hd c).x₀ k ≠ 0 ∧ (rd hd c).scale₀ k ≠ 0 ∧ ∀ m, (rd hd c).coeff₀ k m ≠ 0) ∧
      (i = G.lanes₀ + 3 → (rd hd c).switchScale ≠ 0 ∧
        (∀ j, (rd hd c).switchCoeff j ≠ 0) ∧ ∀ a, (rd hd c).columnCoeff a ≠ 0) ∧
      ∀ k : Fin G.lanes₁, G.lanes₀ + 4 + (k : ℕ) = i →
        (rd hd c).level₁.x k ≠ 0 ∧ (rd hd c).level₁.scale k ≠ 0 ∧
          ∀ m, (rd hd c).level₁.coeff k m ≠ 0 := by
  simp only [zeroBad, Bool.or_eq_false_iff, Bool.and_eq_false_imp, decide_eq_true_eq,
    decide_eq_false_iff_not, List.any_eq_false, List.mem_finRange, forall_const, ne_eq,
    and_assoc, Bool.not_eq_true]

/-- **No group of the opening is rejected by `zeroBad` exactly when the coins of the frame
satisfy `H0`.** The frame is `groupFrame`, which reads the coins of group `i` from challenge
`i`, so the test of each group is the part of `H0` on the coins of that group. -/
theorem zeroBad_any_eq_false_iff [Field B] [DecidableEq B]
    (pinDir : Hd → Fin G.pins → Fin G.lanes₀ → B)
    (pinMid : Hd → Fin G.pins → Point B (Final B G) G.lanes₁) (rd : Hd → C → Coins B G)
    (hd : Hd) (oc : Fin G.groups → C) :
    ((List.finRange G.groups).any fun i => zeroBad rd hd i (oc i)) = false ↔
      H0 ((groupFrame pinDir pinMid rd).coins hd oc) := by
  -- The frame reads group `i` through `rd hd (oc i)`.
  have hκ : ∀ (i : ℕ) (h : i < G.groups),
      rd hd (if h' : i < G.groups then oc ⟨i, h'⟩ else default) = rd hd (oc ⟨i, h⟩) :=
    fun i h => by rw [dite_eq_left h]
  have h0 : 0 < G.groups := Nat.succ_pos _
  have hf₀ : ∀ k : Fin G.lanes₀, (k : ℕ) + 1 < G.groups := fun k => by
    have := k.isLt
    change _ < G.lanes₀ + G.lanes₁ + 5
    omega
  have hs : G.lanes₀ + 3 < G.groups := by
    change _ < G.lanes₀ + G.lanes₁ + 5
    omega
  have hf₁ : ∀ k : Fin G.lanes₁, G.lanes₀ + 4 + (k : ℕ) < G.groups := fun k => by
    have := k.isLt
    change _ < G.lanes₀ + G.lanes₁ + 5
    omega
  rw [List.any_eq_false]
  simp only [List.mem_finRange, forall_const, Bool.not_eq_true, zeroBad_eq_false_iff]
  constructor
  · -- Each field of `H0` is the test of the group that draws its coins.
    intro h
    refine ⟨?_, fun k => ?_, ?_, fun k => ?_⟩
    · have := (h ⟨0, h0⟩).1 rfl
      change (rd hd (if h' : 0 < G.groups then oc ⟨0, h'⟩ else default)).pinScale ≠ 0 ∧
        ∀ j, (rd hd (if h' : 0 < G.groups then oc ⟨0, h'⟩ else default)).pinCoeff j ≠ 0
      rwa [hκ 0 h0]
    · have := (h ⟨k + 1, hf₀ k⟩).2.1 k rfl
      change (rd hd (if h' : (k : ℕ) + 1 < G.groups then oc ⟨k + 1, h'⟩ else default)).x₀ k ≠ 0 ∧
        (rd hd (if h' : (k : ℕ) + 1 < G.groups then oc ⟨k + 1, h'⟩ else default)).scale₀ k ≠ 0 ∧
        ∀ m, (rd hd (if h' : (k : ℕ) + 1 < G.groups then oc ⟨k + 1, h'⟩
          else default)).coeff₀ k m ≠ 0
      rwa [hκ _ (hf₀ k)]
    · have := (h ⟨G.lanes₀ + 3, hs⟩).2.2.1 rfl
      change (rd hd (if h' : G.lanes₀ + 3 < G.groups then oc ⟨G.lanes₀ + 3, h'⟩
          else default)).switchScale ≠ 0 ∧
        (∀ j, (rd hd (if h' : G.lanes₀ + 3 < G.groups then oc ⟨G.lanes₀ + 3, h'⟩
          else default)).switchCoeff j ≠ 0) ∧
        ∀ a, (rd hd (if h' : G.lanes₀ + 3 < G.groups then oc ⟨G.lanes₀ + 3, h'⟩
          else default)).columnCoeff a ≠ 0
      rwa [hκ _ hs]
    · have := (h ⟨G.lanes₀ + 4 + k, hf₁ k⟩).2.2.2 k rfl
      change (rd hd (if h' : G.lanes₀ + 4 + (k : ℕ) < G.groups then oc ⟨G.lanes₀ + 4 + k, h'⟩
          else default)).level₁.x k ≠ 0 ∧
        (rd hd (if h' : G.lanes₀ + 4 + (k : ℕ) < G.groups then oc ⟨G.lanes₀ + 4 + k, h'⟩
          else default)).level₁.scale k ≠ 0 ∧
        ∀ m, (rd hd (if h' : G.lanes₀ + 4 + (k : ℕ) < G.groups then oc ⟨G.lanes₀ + 4 + k, h'⟩
          else default)).level₁.coeff k m ≠ 0
      rwa [hκ _ (hf₁ k)]
  · -- A group that tests a coin is the group of that coin in the frame.
    intro H i
    refine ⟨fun hi => ?_, fun k hk => ?_, fun hi => ?_, fun k hk => ?_⟩
    · have e : i = ⟨0, h0⟩ := Fin.ext hi
      rw [e, ← hκ 0 h0]
      exact H.pin
    · have e : i = ⟨k + 1, hf₀ k⟩ := Fin.ext hk.symm
      rw [e, ← hκ _ (hf₀ k)]
      exact H.fold₀ k
    · have e : i = ⟨G.lanes₀ + 3, hs⟩ := Fin.ext hi
      rw [e, ← hκ _ hs]
      exact H.switch
    · have e : i = ⟨G.lanes₀ + 4 + k, hf₁ k⟩ := Fin.ext hk.symm
      rw [e, ← hκ _ (hf₁ k)]
      exact H.fold₁ k

end Stop

end CompactS

end PQZcash.Hinoki.ZK
