module

public import PQZcash.Hinoki.ZK.LeafRankNovel
public import PQZcash.Hinoki.ZK.PlacementSColumns

@[expose] public section

/-!
# What an attempt shows of the pads: the staged view, and a closed column of level 0

`LeafRankNovel.lean` bounds a guess of a closed column of level 0 from the view
`stagedView J₀ (fun h => LmapC (novelCoins β (raw h)) (ℓ' h)) (P S) w₀ p`: the pins, then the
later rows for weights that the pins choose. This file shows that the view of the prover in
rounds is a function of this staged view. For a fixed statement, witness, prover's tape and
challenges, every message and the final response of an attempt of the prover in rounds of the
placement S or S′ (`CompactS.roundsProver`, the prover of `Recovery.romLayout`, which the endpoints'
hashed prover `workProver₃` squeezes) are a function of that staged view of the pads, and the
columns of its first tree are `columnAt β x (w₀ + P S p)`. The leaf bound then holds for that
prover.

The hashed prover publishes more than this view. It also publishes the columns of the two trees,
which it reads from `wideRows₁` and `sqRows₂` rather than from the messages, the roots, the
salts of level 1 and the nonces. The opened columns equal values of the view on a passing run
(`wideLayout_open_rows`, `placementS_rows`); the columns that a failed attempt opened are not tied
to the view of the prover in rounds by any lemma. The theorems here are generic; their
instances at the endpoints' arguments are in `LeafViewEndpoints.lean`.

## When each coin is drawn, and why one stage is enough

The challenges are an argument of the prover in rounds: a run on the list `cs` reads them, and
the prover's state is the tape and the pads (`Rounds.Prover`, `roundsProver`). In the hashed game
they are answers of the transcript oracle; the random-oracle layer replaces them by uniform
tapes drawn independently of the prover's state (`FiatShamirOpen.openDraw`, after
`programQueries_error_bound`). So for fixed challenges the coins of the opening
`F.coins hd oc` are fixed, the header `hd` is fixed, and the binding points with it. The pads
enter the messages in two ways only:

* through the pins `h = F.J hd word`, which the prefix reads (`PrefixGame.real … h …`), and
  which choose the final public state and with it the weights `D.extend (query pub)`;
* through the later rows `LmapC (F.coins hd oc) (D.extend (query pub)) word`, of which each
  message of the opening is a slice (`stage_congr`, `laterRowsC_eq_flatMap`).

The DEEP values, the coefficients and the opened columns that a message shows do not choose any
later coin here, because the coins do not read the messages. In the protocol the fold
challenges are hashes of a transcript that holds these values. That dependence is what the
programming step of the random-oracle proof removes, at its cost `εB`; the leaf bound below is
for the game after that step. The game whose first tree has no salts takes the steps in this
order: its programmed attempt (`fsPlainHybrid`, `FiatShamirPlain.lean`) programs the transcript
and the plain leaf queries together, and its forget step bounds the guess of a closed column of
level 0 given the view (`PlainColumnGuess`), which `PlainColumnKey.lean` proves at a key from this
bound. The chain with two salted trees, `fsOpenRealGame_views_error_bound`, does the leaf step
(`honestLoop₃_twoPhase_error_bound`) before the programming step (`programQueries_error_bound`).

## Results

* `resultWeights`: the extended weights of a final public state, `0` after an abort; they
  vanish on the cube (`resultWeights_cube`).
* `realRunChecked_congr`: the compact interactive game, for any disclosure. Two pad vectors with
  the same staged view give the same view.
* `roundsProver_msg_congr`, `roundsProver_view_congr`, `roundsProver_view_staged_capstone`: the same
  for every message and the final response of the prover in rounds, for a frame that is read in
  rounds (`F.InRounds`); hence the view is a function of the staged view.
* `column₀_eq_map_columnAt`: column `j` of the first tree is `columnAt β (pt j)` of the word, lane
  by lane, for a code whose symbol `j` is the evaluation at the field element `pt j`. `rustCode` is
  such a code with `pt = bitsPoint β` (`rustCode_ev₀`).
* `roundsProver_leaf_guess_prob_le`: **the leaf bound for the prover in rounds.** For fixed
  statement, witness, prover's tape and challenges, uniform pads, an event `E` of the view and a
  guess `g` of the column from the view: if the coins are `novelCoins β raw`, the position `pt j`
  is not opened and at most `t` field coins fall on it,
  `Pr[E ∧ row j = g] ≤ |B| ^ -(2 ^ (lanes₀ - 1) - t) · Pr[E]`.

## What is not shown

* The squeeze, loop and hash layers above the prover in rounds (`SqueezeRounds.lean`,
  `RecoveryRomFull.lean`) are not unfolded here. Their messages are messages of the prover in
  rounds on regrouped challenges; that these are the messages of one run of `roundsProver` is
  what those files state for the views, and it is not restated for the pads. The tree columns,
  roots, salts and nonces that the hashed prover adds are not part of the view here.
* "Failed attempts included" holds for `roundsProver`. In the hashed game, an attempt whose
  prefix is stuck (`Stop.stuck`, no public stop) still opens columns of the first tree, while its
  messages of the opening are empty; for a pair of the relation this has probability zero.
* No game is defined here. The bound is for fixed challenges; the average over the challenges and
  the sum over positions are in `CoinHits.lean`.
-/

namespace PQZcash.Hinoki.ZK.LeafView

open PQZcash.Oracle LinearMap Module Fold Peel Level Disclosures LayoutS Interactive CompactS
  Fibre LeafRank NovelCoins
open scoped ENNReal

/-! ## The weights after a prefix -/

section Weights

variable {B : Type*} [Field B] {G : Geometry} {S : Placement G} {ι Ab Pub : Type*} [Fintype ι]
  [DecidableEq ι]

/-- The extended weights after a prefix: `D.extend (query pub)` for a final public state `pub`,
and `0` after an abort, when no later row is shown. -/
def resultWeights (D : DataLayout S ι) (query : Pub → Module.Dual B (ι → B)) :
    Result Ab Pub → Module.Dual B (Words B G)
  | .done pub => D.extend (query pub)
  | .abort _ => 0

/-- The weights after a prefix vanish on the cube. -/
theorem resultWeights_cube (D : DataLayout S ι) (query : Pub → Module.Dual B (ι → B))
    (r : Result Ab Pub) : ∀ v ∈ cubeWords S, resultWeights D query r v = 0 := by
  cases r with
  | done pub => exact fun v hv => D.extend_apply_of_mem_cubeWords _ hv
  | abort _ => exact fun _ _ => rfl

end Weights

/-! ## A factorization through a view -/

/-- A function that is constant on the fibres of a view is a function of the view. -/
theorem exists_factor_of_congr {α Ω β : Type*} [Nonempty α] (W : α → Ω) (V : α → β)
    (h : ∀ p q, W p = W q → V p = V q) : ∃ φ : Ω → β, ∀ p, V p = φ (W p) :=
  ⟨V ∘ Function.invFun W, fun p => h _ _ (Function.invFun_eq ⟨p, rfl⟩).symm⟩

/-- Two words with the same later rows have the same value at every later row. -/
theorem apply_eq_of_LmapC_eq {B : Type*} [Field B] [DecidableEq B] {G : Geometry}
    {κ : Coins B G} {ℓ' : Module.Dual B (Words B G)} {w w' : Words B G}
    (h : LmapC κ ℓ' w = LmapC κ ℓ' w') {φ : Module.Dual B (Words B G)}
    (hφ : φ ∈ laterRowsC κ ℓ') : φ w = φ w' := by
  obtain ⟨i, rfl⟩ := List.get_of_mem hφ
  have e : (i.cast (length_laterRowsC κ ℓ')).cast (length_laterRowsC κ ℓ').symm = i :=
    Fin.ext rfl
  have h0 := congrFun h (i.cast (length_laterRowsC κ ℓ'))
  change (laterRowsC κ ℓ').get ((i.cast (length_laterRowsC κ ℓ')).cast
    (length_laterRowsC κ ℓ').symm) w = (laterRowsC κ ℓ').get ((i.cast
      (length_laterRowsC κ ℓ')).cast (length_laterRowsC κ ℓ').symm) w' at h0
  rwa [e] at h0

/-! ## The compact interactive game -/

section Compact

variable {B : Type*} [Field B] [DecidableEq B] {G : Geometry} {S : Placement G} {ι Ab Pub : Type*}
  [Fintype ι] [DecidableEq ι] {Hd OC Stmt Wit HC TP TV CS : Type*}
  (Γ : PrefixGame B Stmt Wit HC Hd (Fin G.pins → B) TP TV CS Ab Pub (ι → B))
  (D : DataLayout S ι) (F : Frame B G Hd OC)

/-- **The staged view of the pads in the compact game.** For a statement, a witness, a header,
a prover's tape `s` and the verifier's coins `v` and `oc`: the pins of the word, then its later
rows at the coins of `oc` for the weights that the prefix on these pins gives. The word is
`D.E (data) + P S p`. -/
def compactStaged (x : Stmt) (w : Wit) (hd : Hd) (s : TP) (v : TV) (oc : OC)
    (p : S.PadIdx → B) : (Fin G.pins → B) × (Fin G.laterCount → B) :=
  stagedView (F.J hd)
    (fun h => LmapC (F.coins hd oc) (resultWeights D Γ.query (Γ.real x w hd h s v)))
    (P S) (D.E (Γ.data x w s)) p

variable {Γ D F}

/-- The two parts of equal staged views: the same pins, and the same later rows for the
weights of the prefix on these pins. -/
theorem compactStaged_eq_iff {x : Stmt} {w : Wit} {hd : Hd} {s : TP} {v : TV} {oc : OC}
    {p q : S.PadIdx → B} :
    compactStaged Γ D F x w hd s v oc p = compactStaged Γ D F x w hd s v oc q ↔
      F.J hd (D.E (Γ.data x w s) + P S p) = F.J hd (D.E (Γ.data x w s) + P S q) ∧
        LmapC (F.coins hd oc) (resultWeights D Γ.query
          (Γ.real x w hd (F.J hd (D.E (Γ.data x w s) + P S q)) s v))
            (D.E (Γ.data x w s) + P S p) =
        LmapC (F.coins hd oc) (resultWeights D Γ.query
          (Γ.real x w hd (F.J hd (D.E (Γ.data x w s) + P S q)) s v))
            (D.E (Γ.data x w s) + P S q) := by
  unfold compactStaged stagedView
  rw [Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    rw [h1] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    rw [h1]
    exact ⟨rfl, h2⟩

variable (Γ D F) {Out : Hd × Pub × OC → Type*} (piv : Fin G.pins → S.PadIdx) (u : ι)

/-- **The view of the compact game is a function of the staged view of the pads.** For any
disclosure `disc`, fixed header coins `hc`, prover's tape `s` and verifier's coins `(v, oc)`,
two pad vectors with the same `compactStaged` view give the same view of `realRunChecked`. -/
theorem realRunChecked_congr
    (disc : Disclose Hd (Fin G.pins → B) (fun _ : Hd × Pub × OC => Fin G.laterCount → B) Out)
    (x : Stmt) (w : Wit) (hc : HC) (s : TP) (v : TV) (oc : OC) {p q : S.PadIdx → B}
    (hpq : compactStaged Γ D F x w (Γ.header x hc) s v oc p =
      compactStaged Γ D F x w (Γ.header x hc) s v oc q) :
    realRunChecked (Γ.withCoins OC) (layout D F piv u Γ.query) disc x w (hc, s, p, (v, oc)) =
      realRunChecked (Γ.withCoins OC) (layout D F piv u Γ.query) disc x w (hc, s, q, (v, oc)) := by
  obtain ⟨h1, h2⟩ := compactStaged_eq_iff.mp hpq
  unfold realRunChecked
  split_ifs with hC
  · dsimp only [realRun, layout, PrefixGame.withCoins]
    rw [h1]
    cases hr : Γ.real x w (Γ.header x hc) (F.J (Γ.header x hc) (D.E (Γ.data x w s) + P S q)) s
      v with
    | abort e => rfl
    | done pub =>
      rw [hr] at h2
      change LmapC (F.coins (Γ.header x hc) oc) (D.extend (Γ.query pub)) _ =
        LmapC (F.coins (Γ.header x hc) oc) (D.extend (Γ.query pub)) _ at h2
      simp only [Result.map_done]
      rw [h2]
  · rfl

end Compact

/-! ## The prover in rounds -/

section Rounds

variable {B : Type} [Field B] [DecidableEq B] [Fintype B] {G : Geometry} {Hd C : Type*}
  [Fintype C] [Inhabited C] {S : Placement G} {ι Pub : Type*} [Fintype ι] [DecidableEq ι]
  {Stmt Wit HC TV CS Ab : Type*} {TP : Type} {Mp : Type*} [Inhabited Mp]
  (Γ : PrefixGame B Stmt Wit HC Hd (Fin G.pins → B) TP TV CS Ab Pub (ι → B))
  {τ : Tapes HC TP TV CS} {nh np : ℕ} {εh εv : ℝ≥0∞} (Pr : PrefixRounds Γ τ nh np C Mp εh εv)
  (D : DataLayout S ι) (piv : Fin G.pins → S.PadIdx) (u : ι)
  (F : Frame B G Hd (Fin G.groups → C))
  (good : Hd → (Fin G.pins → B) → Hd × Pub × (Fin G.groups → C) → Bool)

/-- **The staged view of the pads in an attempt in rounds on the challenges `cs`**: the
`compactStaged` view at the header, the prefix coins and the coins of the opening that `cs`
gives. -/
def roundsStaged (x : Stmt) (w : Wit) (s : TP) (cs : List C) (p : S.PadIdx → B) :
    (Fin G.pins → B) × (Fin G.laterCount → B) :=
  compactStaged Γ D F x w (Γ.header x (Pr.headerCoins cs)) s (Pr.prefixCoins cs)
    (groupsOf G (nh + np) cs) p

variable {Γ Pr D F}

omit [Fintype B] in
/-- **Each message of an attempt in rounds is a function of the staged view.** Let the frame be
read in rounds and `cs` hold all challenges. Two pad vectors with the same `roundsStaged` view
give the same message after the first `j` challenges, for every round `j`. -/
theorem roundsProver_msg_congr (hF : F.InRounds) (x : Stmt) (w : Wit) (s : TP) (cs : List C)
    (hlen : cs.length = nh + np + G.groups) {p q : S.PadIdx → B}
    (hpq : roundsStaged Γ Pr D F x w s cs p = roundsStaged Γ Pr D F x w s cs q) {j : ℕ}
    (hj : j < nh + np + G.groups) :
    (roundsProver Γ Pr D piv u F good x w).msg (s, p) (cs.take j) =
      (roundsProver Γ Pr D piv u F good x w).msg (s, q) (cs.take j) := by
  obtain ⟨h1, h2⟩ := compactStaged_eq_iff.mp hpq
  have hl : (cs.take j).length = j := by rw [List.length_take]; omega
  simp only [roundsProver, hl]
  congr 1
  · split_ifs with e
    · rw [Pr.headerCoins_take cs (by omega), h1]
    · rfl
  · split_ifs with e
    · rw [Pr.headerCoins_take cs e, h1]
    · rfl
  · split_ifs with e
    · rw [Pr.headerCoins_take cs (by omega), Pr.prefixCoins_take cs e, h1]
      cases hr : Γ.real x w (Γ.header x (Pr.headerCoins cs))
          (F.J (Γ.header x (Pr.headerCoins cs)) (D.E (Γ.data x w s) + P S q)) s
          (Pr.prefixCoins cs) with
      | abort e => rfl
      | done pub =>
        rw [hr] at h2
        change LmapC _ (D.extend (Γ.query pub)) _ = LmapC _ (D.extend (Γ.query pub)) _ at h2
        simp only [stageVals]
        have hst := stage_congr (hF (Γ.header x (Pr.headerCoins cs)) (nh + np) cs j)
          (D.extend (Γ.query pub))
        rw [hst]
        refine List.map_congr_left fun φ hφ => apply_eq_of_LmapC_eq h2 ?_
        rw [laterRowsC_eq_flatMap]
        refine List.mem_flatMap.mpr ⟨j - (nh + np), List.mem_range.mpr ?_, hφ⟩
        unfold Geometry.groups at hj
        omega
    · rfl

omit [Fintype B] in
/-- **The final response of an attempt in rounds is a function of the staged view.** -/
theorem roundsProver_last_congr (x : Stmt) (w : Wit) (s : TP) (cs : List C)
    {p q : S.PadIdx → B}
    (hpq : roundsStaged Γ Pr D F x w s cs p = roundsStaged Γ Pr D F x w s cs q) :
    (roundsProver Γ Pr D piv u F good x w).last (s, p) cs =
      (roundsProver Γ Pr D piv u F good x w).last (s, q) cs := by
  simp only [roundsProver, stagedAttempt]
  split_ifs
  · rw [realRunChecked_congr Γ D F piv u (lateCheck good) x w (Pr.headerCoins cs) s
      (Pr.prefixCoins cs) (groupsOf G (nh + np) cs) hpq]
  · rfl

omit [Fintype B] in
/-- **The view of an attempt in rounds is a function of the staged view of the pads.** Let the
frame be read in rounds. For a fixed statement, witness, prover's tape and list `cs` of all
challenges, two pad vectors with the same `roundsStaged` view give the same view: every message
with its challenge, and the final response. -/
theorem roundsProver_view_congr (hF : F.InRounds) (x : Stmt) (w : Wit) (s : TP) (cs : List C)
    (hlen : cs.length = nh + np + G.groups) {p q : S.PadIdx → B}
    (hpq : roundsStaged Γ Pr D F x w s cs p = roundsStaged Γ Pr D F x w s cs q) :
    (roundsProver Γ Pr D piv u F good x w).view (s, p) cs =
      (roundsProver Γ Pr D piv u F good x w).view (s, q) cs := by
  have hr : (roundsProver Γ Pr D piv u F good x w).rounds (s, p) [] cs =
      (roundsProver Γ Pr D piv u F good x w).rounds (s, q) [] cs := by
    refine List.ext_getElem? fun j => ?_
    rw [Rounds.Prover.getElem?_rounds, Rounds.Prover.getElem?_rounds, List.nil_append]
    by_cases hj : j < cs.length
    · rw [roundsProver_msg_congr piv u good hF x w s cs hlen hpq (hlen ▸ hj)]
    · rw [List.getElem?_eq_none (by omega)]
      rfl
  simp only [Rounds.Prover.view, hr, roundsProver_last_congr piv u good x w s cs hpq]

omit [Fintype B] in
/-- **The view of an attempt in rounds factors through the staged view of the pads**: for a
fixed statement, witness, prover's tape and list of all challenges there is a function `φ`
with `view (s, p) cs = φ (roundsStaged … p)` for every pad vector `p`. -/
theorem roundsProver_view_staged_capstone (hF : F.InRounds) (x : Stmt) (w : Wit) (s : TP)
    (cs : List C)
    (hlen : cs.length = nh + np + G.groups) :
    ∃ φ : (Fin G.pins → B) × (Fin G.laterCount → B) →
        Rounds.View (RoundMsg (Fin G.pins → B) Mp B) C (Option (StagedView B G Hd Ab Pub C)),
      ∀ p, (roundsProver Γ Pr D piv u F good x w).view (s, p) cs =
        φ (roundsStaged Γ Pr D F x w s cs p) :=
  exists_factor_of_congr _ _ fun _ _ hpq =>
    roundsProver_view_congr piv u good hF x w s cs hlen hpq

end Rounds

/-! ## The columns of the first tree -/

section Rows

variable {B : Type} [Field B] [DecidableEq B] {G : Geometry} {Hd OC : Type*} {m₁ m₂ : ℕ}

omit [DecidableEq B] in
/-- **Column `j` of the first tree is the column at the field element `pt j`.** For a code whose
symbol `j` of the encoding of a message of level 1 is the evaluation at `pt j` in the novel
basis, column `j` of the encoded table of a word lists `columnAt β (pt j)` of the word over the
lanes of level 0, in the order of the flat index. -/
theorem column₀_eq_map_columnAt (β : ℕ → B) (K : ColumnCode B G Hd OC m₁ m₂) (pt : Fin m₁ → B)
    (hev : ∀ j, K.ev₀ j = evalPt (shiftPoint β 0 G.lanes₁ G.finalWords (pt j)))
    (word : Words B G) (j : Fin m₁) :
    K.column₀ word j = (lanesC G.lanes₀).map (columnAt β (pt j) word) := by
  simp only [ColumnCode.column₀, hev]
  rfl

omit [Field B] [DecidableEq B] in
/-- A table of level 0 is determined by its list over the lanes in the order of the flat
index. -/
theorem map_lanesC_injective (L : ℕ) :
    Function.Injective fun t : (Fin L → Fin 2) → B => (lanesC L).map t :=
  fun _ _ h => funext fun lam => List.map_inj_left.mp h lam (mem_lanesC lam)

end Rows

/-! ## The leaf bound for the prover in rounds -/

section Leaf

variable {B : Type} [Field B] [DecidableEq B] [Fintype B] [CharP B 2] [Module (ZMod 2) B]
  {G : Geometry} {Hd C : Type*} [Fintype C] [Inhabited C] {S : Placement G} {ι Pub : Type*}
  [Fintype ι] [DecidableEq ι] {Stmt Wit HC TV CS Ab : Type*} {TP : Type} {Mp : Type*}
  [Inhabited Mp]
  {Γ : PrefixGame B Stmt Wit HC Hd (Fin G.pins → B) TP TV CS Ab Pub (ι → B)}
  {τ : Tapes HC TP TV CS} {nh np : ℕ} {εh εv : ℝ≥0∞} {Pr : PrefixRounds Γ τ nh np C Mp εh εv}
  {D : DataLayout S ι} (piv : Fin G.pins → S.PadIdx) (u : ι)
  {F : Frame B G Hd (Fin G.groups → C)}
  (good : Hd → (Fin G.pins → B) → Hd × Pub × (Fin G.groups → C) → Bool) {n : ℕ}

/-- **A guess of a closed column of the first tree from the view of an attempt in rounds.** Fix
the statement, the witness, the prover's tape `s` and all challenges `f`; the pads are uniform. Let
the frame be read in rounds, its coins at `f` be `novelCoins β raw` (`hκ`), and symbol `j` of the
code be the evaluation at `pt j` (`hev`). Under the hypotheses of `leaf_rank_novel_capstone`, if
`pt j` is not an opened position of level 0 (`hx`) and at most `t` field coins fall on it (`ht`),
then for every event `E` of the view and every guess `g` of the column from the view,
`Pr[E ∧ row j = g] ≤ |B| ^ -(2 ^ (lanes₀ - 1) - t) · Pr[E]`. The column is the list of `rows₁`
that the first tree commits. -/
theorem roundsProver_leaf_guess_prob_le (β : ℕ → B)
    (hβ : LinearIndependent (ZMod 2) (fun i : Fin n => β i))
    (hS : ∀ s, S.cubeBlocks ≤ (S.blk (.inr s) : ℕ)) (k₀ : Fin G.lanes₀) (hk₀ : (k₀ : ℕ) = 0)
    (hroom : G.queries₀ + G.pins + G.deep₀ k₀ + 1 ≤ 2 ^ G.lanes₁ * S.cubeBlocks)
    (hn : 2 ^ G.lanes₁ * S.cubeBlocks ≤ 2 ^ n) (hF : F.InRounds) {m₁ m₂ : ℕ}
    (K : ColumnCode B G Hd (Fin G.groups → C) m₁ m₂) (pt : Fin m₁ → B)
    (hev : ∀ j, K.ev₀ j = evalPt (shiftPoint β 0 G.lanes₁ G.finalWords (pt j)))
    (x : Stmt) (w : Wit) (s : TP) (f : Fin (nh + np + G.groups) → C) (raw : Raw B G)
    (hκ : F.coins (Γ.header x (Pr.headerCoins (List.ofFn f)))
      (groupsOf G (nh + np) (List.ofFn f)) = novelCoins β raw)
    (j : Fin m₁) (hx : ∀ a, raw.pos₀ a ≠ pt j) (t : ℕ) (ht : coinHits raw k₀ (pt j) ≤ t)
    (E : Rounds.View (RoundMsg (Fin G.pins → B) Mp B) C (Option (StagedView B G Hd Ab Pub C)) →
      Prop)
    (g : Rounds.View (RoundMsg (Fin G.pins → B) Mp B) C (Option (StagedView B G Hd Ab Pub C)) →
      List B) :
    (uniform (S.PadIdx → B)).toOuterMeasure
        {p | E ((roundsProver Γ Pr D piv u F good x w).view (s, p) (List.ofFn f)) ∧
          rows₁ Γ D K x w (s, p) j =
            g ((roundsProver Γ Pr D piv u F good x w).view (s, p) (List.ofFn f))} ≤
      ((Fintype.card B : ℝ≥0∞)⁻¹) ^ (2 ^ (G.lanes₀ - 1) - t) *
        (uniform (S.PadIdx → B)).toOuterMeasure
          {p | E ((roundsProver Γ Pr D piv u F good x w).view (s, p) (List.ofFn f))} := by
  classical
  obtain ⟨φ, hφ⟩ := roundsProver_view_staged_capstone (Γ := Γ) (Pr := Pr) (D := D) piv u good hF x w
    s (List.ofFn f) List.length_ofFn
  set hd := Γ.header x (Pr.headerCoins (List.ofFn f))
  set oc := groupsOf G (nh + np) (List.ofFn f)
  have hJ : J (novelCoins β raw) = F.J hd := by
    rw [← hκ]
    exact F.J_coins hd oc
  -- The staged view of the attempt, in the form of `leaf_staged_guess_prob_le`.
  have hsv : ∀ p, roundsStaged Γ Pr D F x w s (List.ofFn f) p =
      stagedView (F.J hd) (fun h => LmapC (novelCoins β raw)
        (resultWeights D Γ.query (Γ.real x w hd h s (Pr.prefixCoins (List.ofFn f)))))
        (P S) (D.E (Γ.data x w s)) p := by
    intro p
    rw [← hκ]
    rfl
  -- The guess of the table from the guess of the list.
  let gT : (Fin G.pins → B) × (Fin G.laterCount → B) → Tab G.lanes₀ B :=
    fun ω => Function.invFun (fun t : Tab G.lanes₀ B => (lanesC G.lanes₀).map t) (g (φ ω))
  have hsub : {p : S.PadIdx → B |
      E ((roundsProver Γ Pr D piv u F good x w).view (s, p) (List.ofFn f)) ∧
        rows₁ Γ D K x w (s, p) j =
          g ((roundsProver Γ Pr D piv u F good x w).view (s, p) (List.ofFn f))} ⊆
      {p | (E ∘ φ) (stagedView (F.J hd) (fun h => LmapC (novelCoins β raw)
          (resultWeights D Γ.query (Γ.real x w hd h s (Pr.prefixCoins (List.ofFn f)))))
          (P S) (D.E (Γ.data x w s)) p) ∧
        columnAt β (pt j) (D.E (Γ.data x w s) + P S p) =
          gT (stagedView (F.J hd) (fun h => LmapC (novelCoins β raw)
            (resultWeights D Γ.query (Γ.real x w hd h s (Pr.prefixCoins (List.ofFn f)))))
            (P S) (D.E (Γ.data x w s)) p)} := by
    rintro p ⟨hE, hrow⟩
    rw [hφ p, hsv p] at hE hrow
    refine ⟨hE, ?_⟩
    change K.column₀ (D.E (Γ.data x w s) + P S p) j = _ at hrow
    rw [column₀_eq_map_columnAt β K pt hev] at hrow
    change _ = Function.invFun _ (g _)
    rw [← hrow, Function.leftInverse_invFun (map_lanesC_injective G.lanes₀)]
  have hE : {p : S.PadIdx → B |
      E ((roundsProver Γ Pr D piv u F good x w).view (s, p) (List.ofFn f))} =
      {p | (E ∘ φ) (stagedView (F.J hd) (fun h => LmapC (novelCoins β raw)
          (resultWeights D Γ.query (Γ.real x w hd h s (Pr.prefixCoins (List.ofFn f)))))
          (P S) (D.E (Γ.data x w s)) p)} := by
    ext p
    simp only [Set.mem_ofPred_eq, Function.comp_apply, hφ p, hsv p]
  rw [hE]
  exact (MeasureTheory.OuterMeasure.mono _ hsub).trans
    (leaf_staged_guess_prob_le β hβ S hS (F.J hd) (fun _ => raw) (fun _ => hJ) _
      (fun h => resultWeights_cube D Γ.query _) k₀ hk₀ hroom hn (pt j) t (E ∘ φ)
      (fun _ _ => ⟨hx, ht⟩) (D.E (Γ.data x w s)) gT)

end Leaf

end PQZcash.Hinoki.ZK.LeafView
