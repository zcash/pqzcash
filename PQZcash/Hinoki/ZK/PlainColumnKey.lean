module

public import PQZcash.Hinoki.ZK.PlainColumnCoins

@[expose] public section

/-!
# A closed plain column of the first tree, at the hashed prover of a key

`PlainColumnGuess` (`FiatShamirPlainForget.lean`) is the input of the forget step of the game
without salts at level 0: a cache drawn from a law that reads only the published view, within a
budget `qK`, holds the leaf input of a plain column that the view leaves closed with probability at
most `ε`.
This file proves it for the hashed prover with searches `Recovery.workProver₃` at the arguments
of the endpoints of `KeyOpeningRomPlain.lean` (the decoder `rustDecoder R₀.withPoints`, the code
`rustCode`, the basis `Novel.beta128`, the widths `stage₁`, `stage₂`, `stage₃`, the stops
`stop₂`, `stop₃`, the law of the state of `keyPlainRealGame`), with

`ε = qK ℓ · 2 ^ h₁ · 2 ^ (pins + deep₀ 0) · |F128| ^ -(2 ^ (lanes₀ - 1))`.

## How

`plainColumnGuess_of_view` (`PlainGuessView.lean`) reduces it to four facts, proved here.

* The law: the state of an attempt is the prover's tape `s` and the pads; the tapes of the
  oracle are the merge of tapes `t` for the `coin` rounds and `u` for the searches
  (`expect_openTapes_mergeTapes₃`). The pads are drawn last.
* The view: what the public test keeps of the view is a function of `θ = (s, t, u)` and of the
  view of the prover in rounds at the challenges `keyChallenges t`
  (`workProver₃_forget_view`).
* The closed columns: a column that a passing view leaves closed is not drawn by the loop of the
  positions of level 0 at these challenges (`workProver₃_opened₁`).
* For such a column and fixed `θ`, the column given the view in rounds is spread:
  `LeafView.roundsProver_leaf_guess_prob_le`, at most `|F128| ^ -(2 ^ (lanes₀ - 1) - hits)`
  where `hits` counts the binding points and the DEEP points of the first round on the point of
  the column. These are uniform under the law of `t` (`hitCoins_regroup_uniform`), which averages
  the bound to `2 ^ (pins + deep₀ 0) · |F128| ^ -(2 ^ (lanes₀ - 1))`
  (`LeafView.expect_coinHits_le`).

## The format is a parameter

The prover of the game without salts at level 0 is `P'` in any format `F'` whose views are
`Blake2sView₃` and whose columns are lists of field elements, with the view and the columns of the
first tree of `workProver₃` (`hview`, `hrows`). Two facts of the format are hypotheses:

* `hC`: a column that the format leaves closed is not a position of the first opening of the view.
* `hleaf`: the leaf input of a plain column determines the column (`plainLeafBytes_injective`
  for the encoding of the Rust).

## Results

* `key_plainColumnGuess`: the bound at every geometry, placement, data layout and step list,
  under `LeafRank.LeafRoom`, `h₁ ≤ 128`, no group wider than `k`, and `0 < queries₁`.

The widths of the stages are free lists `ws₁`, `ws₂`, `ws₃` with hypotheses `hA₁`, `hA₂`, `hA₃`
that they are `stage₁`, `stage₂`, `stage₃`. With free lists and equations, elaboration does not
unfold the definitions of the stages; with the stages in place of the lists, Lean exceeds its
heartbeat limit here.
`PlainColumnKeys.lean` has the bound at the five openings of `KeyOpeningRomPlain.lean`.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp PQZcash.Fields
open scoped ENNReal

/-- The expectation of a finite sum is the sum of the expectations. `key_plainColumnGuess` uses it
to average the bound of each closed column separately. -/
theorem expect_finset_sum {α ι : Type*} (p : PMF α) (s : Finset ι) (f : ι → α → ℝ≥0∞) :
    expect p (fun a => ∑ j ∈ s, f j a) = ∑ j ∈ s, expect p (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact expect_const p 0
  | insert j s hj ih => simp only [Finset.sum_insert hj]; rw [expect_add, ih]

namespace Recovery

open Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder GoodProb LeafView
  LeafRank Novel BlockField Fold Peel Level NovelCoins

attribute [local instance] zmodModule128

section KeyAt

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd : Type} {p : Profile} {G : Geometry} {S : Placement G}
  {header : Stmt → HC → Hd} (R₀ : HeaderReading Stmt HC Hd header G) (fq2 : Block → Fq2)
  (k : ℕ) [NeZero k] (h₁ h₂ K₀ K₁ : ℕ) (hq₀ : G.queries₀ ≤ 2 ^ h₁)
  (hq₁ : G.queries₁ ≤ 2 ^ h₂) (Why : Type)
  {P : Compiled p Fp Fq2 Stmt (Hd × (Fin G.pins → F128)) (Fin G.pins → F128)}
  (D : LayoutS.DataLayout S (DataIdx p P.witnessWords)) (piv : Fin G.pins → S.PadIdx)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
  (ser serO : RoundMsg (Fin G.pins → F128) (Chunk (sorts Fp Fq2)) F128 → List UInt8)
  (Src : Source p Fp Fq2 Stmt (Hd × (Fin G.pins → F128)) (Fin G.pins → F128))
  (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
  (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin G.pins → F128))
    (Fin G.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
  (R : Rules₃) (st₁ st₂ st₃ : List (WStep Block)) (J₁ J₂ J₃ : ℕ) (x : Stmt) (w : Wit)
  (ws₁ ws₂ ws₃ : List ℕ) (cnt : CoinCode → ℕ)
  (dec : (c : CoinCode) → (Fin (cnt c) → Block) → (sorts Fp Fq2).Coin c)
  (due₁ due₂ due₃ : List Block → Bool)

/-- The decoder, for any codes. -/
local notation "ℰ" =>
  codedDecoder (Fp := Fp) R₀.withPoints Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ cnt dec p

/-- The code of the endpoints. -/
local notation "𝒦" => rustCode (Hd := (Hd × (Fin G.pins → F128))) (G := G) Novel.beta128 k h₁
  h₂ K₀ K₁ hq₀ hq₁

/-- The challenges of the prover in rounds of the endpoints on the tapes `t` of the `coin`
rounds: `workChallenges` with the stops `stop₂`, `stop₃` and the default shadows of
`keyPlainRealGame`. -/
noncomputable def keyChallenges (t : Tapes₃ Block ws₁.sum ws₂.sum ws₃.sum) :
    List (Fin k → Block) :=
  workChallenges ws₁ ws₂ ws₃ (stop₂ G h₁) (stop₃ G K₀ K₁ h₂) default default default t

/-- `keyRaw` for `codedDecoder` at any codes: the field elements that the decoder reads at the
challenges `keyChallenges t`. The codes enter through the number of rounds of the step list,
which says where the groups of the opening begin. `keyRaw` is the case of `rustDecoder`
(`keyRaw_eq_coded`). -/
noncomputable def keyRawCoded (t : Tapes₃ Block ws₁.sum ws₂.sum ws₃.sum) : Raw F128 G :=
  rustRawAt Novel.beta128 h₁ h₂ K₀ K₁ hq₀ hq₁
    (R₀.withPoints.z (withPointsHeader header G.pins x
      (R₀.withPoints.decH fun i => blk ((keyChallenges (G := G) k h₁ h₂ K₀ K₁ ws₁ ws₂ ws₃ t).getD i
        default) 0)))
    (groupsOf G (R₀.withPoints.nh + (ℰ).np) (keyChallenges (G := G) k h₁ h₂ K₀ K₁ ws₁ ws₂ ws₃ t))

set_option quotPrecheck false in
/-- The challenges of the endpoints at the tapes of the stages. -/
local notation "𝔨" => keyChallenges (G := G) k h₁ h₂ K₀ K₁ ws₁ ws₂ ws₃

set_option quotPrecheck false in
/-- The field elements that the decoder reads at the tapes of the stages. -/
local notation "𝔯" => keyRawCoded (Fp := Fp) (p := p) R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ x ws₁ ws₂ ws₃ cnt
  dec

omit [Fintype Fp] [Fintype Fq2] in
/-- The challenges of the endpoints are one wide challenge for each round of the three
stages, for the widths `stage₁`, `stage₂`, `stage₃` at the number of rounds of any codes. -/
theorem length_keyChallenges_coded (hA₁ : ws₁ = stage₁ G K₀ K₁ (R₀.withPoints.nh + (ℰ).np))
    (hA₂ : ws₂ = stage₂ G K₀) (hA₃ : ws₃ = stage₃ G K₀ K₁)
    (t : Tapes₃ Block ws₁.sum ws₂.sum ws₃.sum) :
    (𝔨 t).length =
      R₀.withPoints.nh + (ℰ).np + G.groups := by
  subst hA₁ hA₂ hA₃
  unfold keyChallenges workChallenges
  rw [Rounds.length_regroup _ _ _ (by simp only [List.sum_append, List.length_append,
    List.length_ofFn]) List.length_ofFn, List.length_append, List.length_append,
    length_stage₁, length_stage₃]
  change _ + (G.lanes₀ + 1) + 2 + (G.lanes₁ + 2) = _ + (G.lanes₀ + G.lanes₁ + 5)
  omega

omit [Fintype Fp] [Fintype Fq2] in
/-- The challenges of the endpoints are one wide challenge for each round of the three
stages, for the widths `stage₁`, `stage₂`, `stage₃` at the number of rounds of any codes.

Here the first stage is `stage₁Of G K₀ K₁ ws₀` for any widths `ws₀` of the rounds of the header
and of the step list, each with a squeeze and none with more than `k` (`hS`).
`length_keyChallenges_coded` is the case of rounds of one squeeze. -/
theorem length_keyChallenges_coded_of {ws₀ : List ℕ}
    (hS : Singles ws₀ (R₀.withPoints.nh + (ℰ).np) k) (hA₁ : ws₁ = stage₁Of G K₀ K₁ ws₀)
    (hA₂ : ws₂ = stage₂ G K₀) (hA₃ : ws₃ = stage₃ G K₀ K₁)
    (t : Tapes₃ Block ws₁.sum ws₂.sum ws₃.sum) :
    (𝔨 t).length =
      R₀.withPoints.nh + (ℰ).np + G.groups := by
  subst hA₁ hA₂ hA₃
  unfold keyChallenges workChallenges
  rw [Rounds.length_regroup _ _ _ (by simp only [List.sum_append, List.length_append,
    List.length_ofFn]) List.length_ofFn, List.length_append, List.length_append,
    length_stage₁Of, hS.length, length_stage₃]
  change _ + (G.lanes₀ + 1) + 2 + (G.lanes₁ + 2) = _ + (G.lanes₀ + G.lanes₁ + 5)
  omega

omit [Fintype Fp] [Fintype Fq2] in
/-- **The wide challenges of the first two stages are the first of the challenges of the
endpoints**, for the widths at the number of rounds of any codes: the positions of level 0
read at the challenges of the first two stages with default shadows are those read at
`keyChallenges t`. -/
theorem keyChallenges_grpAt_coded (hA₁ : ws₁ = stage₁ G K₀ K₁ (R₀.withPoints.nh + (ℰ).np))
    (hA₂ : ws₂ = stage₂ G K₀)
    (t : Tapes₃ Block ws₁.sum ws₂.sum ws₃.sum) :
    grpAt (groupsOf G (R₀.withPoints.nh + (ℰ).np) (Rounds.regroup (ws₁ ++ ws₂)
      (List.replicate (ws₁ ++ ws₂).length default)
      (List.ofFn t.1 ++ List.ofFn (mixAt (cutLen (stop₂ G h₁) t.2.1) t.2.1 default))))
      (G.lanes₀ + 2) =
    grpAt (groupsOf G (R₀.withPoints.nh + (ℰ).np) (𝔨 t))
      (G.lanes₀ + 2) := by
  have hlt : G.lanes₀ + 2 < G.groups := by
    change G.lanes₀ + 2 < G.lanes₀ + G.lanes₁ + 5
    omega
  have hsum : (ws₁ ++ ws₂).sum = (List.ofFn t.1 ++
      List.ofFn (mixAt (cutLen (stop₂ G h₁) t.2.1) t.2.1 default)).length := by
    simp only [List.sum_append, List.length_append, List.length_ofFn]
  have hsh : List.ofFn (default : Fin (ws₁ ++ ws₂ ++ ws₃).length → Fin k → Block) =
      List.replicate (ws₁ ++ ws₂).length default ++
        List.replicate ws₃.length default := by
    rw [List.replicate_append_replicate, ← List.length_append]
    exact List.ofFn_const _ _
  have hsplit : 𝔨 t =
      Rounds.regroup (ws₁ ++ ws₂) (List.replicate (ws₁ ++ ws₂).length default)
        (List.ofFn t.1 ++ List.ofFn (mixAt (cutLen (stop₂ G h₁) t.2.1) t.2.1 default)) ++
      Rounds.regroup ws₃ (List.replicate ws₃.length default)
        (List.ofFn (mixAt (cutLen (stop₃ G K₀ K₁ h₂) t.2.2) t.2.2 default)) := by
    unfold keyChallenges workChallenges
    rw [hsh]
    exact Rounds.regroup_append _ _ _ _ _ _ hsum List.length_replicate
  have hlen : (Rounds.regroup (ws₁ ++ ws₂)
      (List.replicate (ws₁ ++ ws₂).length (default : Fin k → Block))
      (List.ofFn t.1 ++ List.ofFn (mixAt (cutLen (stop₂ G h₁) t.2.1) t.2.1 default))).length =
      R₀.withPoints.nh + (ℰ).np + (G.lanes₀ + 3) := by
    rw [Rounds.length_regroup _ _ _ hsum List.length_replicate, List.length_append, hA₁, hA₂,
      length_stage₁]
    rfl
  rw [grpAt_of_lt _ hlt, grpAt_of_lt _ hlt, hsplit]
  change List.getD _ _ default = List.getD _ _ default
  rw [List.getD_append _ _ _ _ (by rw [hlen]; simp only; omega)]

omit [Fintype Fp] [Fintype Fq2] in
/-- **The wide challenges of the first two stages are the first of the challenges of the
endpoints**, for the widths at the number of rounds of any codes: the positions of level 0
read at the challenges of the first two stages with default shadows are those read at
`keyChallenges t`.

Here the first stage is `stage₁Of G K₀ K₁ ws₀` for any widths `ws₀` of the rounds of the header
and of the step list, each with a squeeze and none with more than `k` (`hS`).
`keyChallenges_grpAt_coded` is the case of rounds of one squeeze. -/
theorem keyChallenges_grpAt_coded_of {ws₀ : List ℕ}
    (hS : Singles ws₀ (R₀.withPoints.nh + (ℰ).np) k) (hA₁ : ws₁ = stage₁Of G K₀ K₁ ws₀)
    (hA₂ : ws₂ = stage₂ G K₀)
    (t : Tapes₃ Block ws₁.sum ws₂.sum ws₃.sum) :
    grpAt (groupsOf G (R₀.withPoints.nh + (ℰ).np) (Rounds.regroup (ws₁ ++ ws₂)
      (List.replicate (ws₁ ++ ws₂).length default)
      (List.ofFn t.1 ++ List.ofFn (mixAt (cutLen (stop₂ G h₁) t.2.1) t.2.1 default))))
      (G.lanes₀ + 2) =
    grpAt (groupsOf G (R₀.withPoints.nh + (ℰ).np) (𝔨 t))
      (G.lanes₀ + 2) := by
  have hlt : G.lanes₀ + 2 < G.groups := by
    change G.lanes₀ + 2 < G.lanes₀ + G.lanes₁ + 5
    omega
  have hsum : (ws₁ ++ ws₂).sum = (List.ofFn t.1 ++
      List.ofFn (mixAt (cutLen (stop₂ G h₁) t.2.1) t.2.1 default)).length := by
    simp only [List.sum_append, List.length_append, List.length_ofFn]
  have hsh : List.ofFn (default : Fin (ws₁ ++ ws₂ ++ ws₃).length → Fin k → Block) =
      List.replicate (ws₁ ++ ws₂).length default ++
        List.replicate ws₃.length default := by
    rw [List.replicate_append_replicate, ← List.length_append]
    exact List.ofFn_const _ _
  have hsplit : 𝔨 t =
      Rounds.regroup (ws₁ ++ ws₂) (List.replicate (ws₁ ++ ws₂).length default)
        (List.ofFn t.1 ++ List.ofFn (mixAt (cutLen (stop₂ G h₁) t.2.1) t.2.1 default)) ++
      Rounds.regroup ws₃ (List.replicate ws₃.length default)
        (List.ofFn (mixAt (cutLen (stop₃ G K₀ K₁ h₂) t.2.2) t.2.2 default)) := by
    unfold keyChallenges workChallenges
    rw [hsh]
    exact Rounds.regroup_append _ _ _ _ _ _ hsum List.length_replicate
  have hlen : (Rounds.regroup (ws₁ ++ ws₂)
      (List.replicate (ws₁ ++ ws₂).length (default : Fin k → Block))
      (List.ofFn t.1 ++ List.ofFn (mixAt (cutLen (stop₂ G h₁) t.2.1) t.2.1 default))).length =
      R₀.withPoints.nh + (ℰ).np + (G.lanes₀ + 3) := by
    rw [Rounds.length_regroup _ _ _ hsum List.length_replicate, List.length_append, hA₁, hA₂,
      length_stage₁Of, hS.length]
    rfl
  rw [grpAt_of_lt _ hlt, grpAt_of_lt _ hlt, hsplit]
  change List.getD _ _ default = List.getD _ _ default
  rw [List.getD_append _ _ _ _ (by rw [hlen]; simp only; omega)]

/-- The prover with searches of the endpoints, for the check of a `PublicCheck`. -/
local notation "𝔓ₖ" => workProverChkAt₃ (P := P) ℰ Why D piv Src Cm M₀ Sat R paths₁ paths₂ ser
  serO 𝒦 ws₁ ws₂ ws₃ st₁ st₂ st₃ due₁ due₂ due₃ x w

/-- The rules of an attempt of the endpoints, for the check of a `PublicCheck`. -/
local notation "𝔖ₖ" => weaveRulesAt due₁ due₂ due₃ st₁ st₂ st₃ (sqRulesChk₃ (P := P) ℰ Why D piv
    Src Cm M₀ Sat ws₁
  ws₂ ws₃ x w (stop₂ G h₁) (stop₃ G K₀ K₁ h₂)) J₁ J₂ J₃

set_option quotPrecheck false in
/-- The public test of an attempt of the endpoints. -/
local notation "𝔤" => workGoodAt due₁ due₂ due₃ st₁ st₂ st₃ ws₁.sum ws₂.sum ws₃.sum J₁ J₂ J₃
  (romGood₃ h₁ h₂)

set_option quotPrecheck false in
/-- The law of the state of an attempt of the endpoints. -/
local notation "𝔪" => (prodLaw (tapes (ℰ).laws (schedule p)).prover
  (uniform (S.PadIdx → F128))).map fun ω => ((ω, default), default, default)

variable [chk : PublicCheck S] in
/-- **A closed plain column of the first tree is hard to guess from the view of the hashed
prover at a key opening, for any codes of the decoder and any due rounds.** The statement of
`key_plainColumnGuess_chk` for the decoder `codedDecoder cnt dec`, the prover
`workProverChkAt₃` that sends at rounds with the laws `DueLaws`, the rules `weaveRulesAt` and
the test `workGoodAt`: a cache drawn from a law that reads only the view, with at most `qK ℓ`
leaf entries on the views that pass, holds the leaf input of a plain column that the view
leaves closed with probability at most
`qK ℓ · 2 ^ h₁ · 2 ^ (pins + deep₀ 0) · |F128| ^ -(2 ^ (lanes₀ - 1))`. The bound does not
depend on the codes or on the rounds. `key_plainColumnGuess_chk` is the case `rustCnt`,
`rustDec`, `gateAt`. The hypotheses are those of `key_plainColumnGuess`, at this decoder. -/
theorem key_plainColumnGuessAt_chk (hD₁ : DueLaws st₁ due₁) (hD₂ : DueLaws st₂ due₂)
    (hD₃ : DueLaws st₃ due₃) {ℓ : Blake2sOracle} {Salt Tr₁ Tr₂ R₁ R₂ Out : Type}
    {F' : FSFormat₃ blake2s .transcript ℓ Salt (List F128) (Blake2sView₃ h₁ h₂) Tr₁ Tr₂ R₁ R₂ Out
      (2 ^ h₁) (2 ^ h₂)}
    (P' : FSProver₃ F' (((ProverTape (sorts Fp Fq2) (kind p) (schedule p) ×
      (S.PadIdx → F128)) × (Fin (ws₁ ++ ws₂ ++ ws₃).length → Fin k → Block)) ×
        (Fin ws₂.sum → Block) × (Fin ws₃.sum → Block)))
    (hview : P'.view = (𝔓ₖ).view) (hrows : P'.rows₁ = (𝔓ₖ).rows₁)
    (hC : ∀ v j, j ∉ plainOpened F' v → Fin.castAdd (2 ^ h₂) j ∉ v.opened₁)
    (leaf₀ : List F128 → blake2s.domain ℓ) (hleaf : Function.Injective leaf₀)
    (L : LeafRoom G S) (hh₁ : h₁ ≤ 128) (k₀ : Fin G.lanes₀) (hk₀ : (k₀ : ℕ) = 0)
    (hkw : ∀ g, groupWidth G K₀ K₁ g ≤ k) (hq : 0 < G.queries₁)
    (hA₁ : ws₁ = stage₁ G K₀ K₁ (R₀.withPoints.nh + (ℰ).np)) (hA₂ : ws₂ = stage₂ G K₀)
    (hA₃ : ws₃ = stage₃ G K₀ K₁) (qK : Blake2sOracle → ℕ) :
    PlainColumnGuess leaf₀ P' 𝔖ₖ 𝔤 𝔪 qK (qK ℓ * ((2 ^ h₁ : ℕ) * (2 ^ (G.pins + G.deep₀ k₀) *
      ((Fintype.card F128 : ℝ≥0∞)⁻¹) ^ 2 ^ (G.lanes₀ - 1)))) := by
  classical
  have hK₀ : K₀ ≤ k := by
    have h := hkw (G.lanes₀ + 2)
    simpa [groupWidth] using h
  have hK := codedCode_reads (Hd := Hd × (Fin G.pins → F128)) (Fp := Fp) R₀.withPoints
    Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ cnt dec p
  have hpos := rustCode_earlyPos (Hd := Hd × (Fin G.pins → F128)) (G := G) Novel.beta128 k h₁
    h₂ K₀ K₁ hq₀ hq₁
  have hsq : SqueezePos ℰ 𝒦 ws₁ ws₂ := by
    rw [hA₁, hA₂]
    exact codedCode_squeezePos (Hd := Hd × (Fin G.pins → F128)) (Fp := Fp) R₀.withPoints
      Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ cnt dec p hK₀
  have hk : ∀ w ∈ ws₁ ++ ws₂ ++ ws₃, w ≤ k := by
    rw [hA₁, hA₂, hA₃]
    exact width_le G K₀ K₁ hkw (NeZero.pos k) _
  have hws₁ : ws₁.length = (ℰ).nh + (ℰ).np + (G.lanes₀ + 1) := by
    rw [hA₁]
    exact length_stage₁ G K₀ K₁ _
  have hws₂ : ws₂.length = 2 := by
    rw [hA₂]
    rfl
  -- The view of `P'` is the view of the hashed prover.
  have hopen : openViewOf P' 𝔖ₖ = openViewOf 𝔓ₖ 𝔖ₖ := by
    funext ω b
    unfold openViewOf
    rw [hview]
  -- The draw: the prover's tape and the tapes of the oracle, then the pads.
  let θlaw : PMF (ProverTape (sorts Fp Fq2) (kind p) (schedule p) ×
      Tapes₃ Block ws₁.sum ws₂.sum ws₃.sum × Tapes₃ Block J₁ J₂ J₃) :=
    (tapes (ℰ).laws (schedule p)).prover.bind fun s =>
      (openTapes Block ws₁.sum ws₂.sum ws₃.sum).bind fun t =>
        (openTapes Block J₁ J₂ J₃).map fun u => (s, t, u)
  -- The closed columns and the bound of each, for fixed `θ`.
  let Cl : ProverTape (sorts Fp Fq2) (kind p) (schedule p) ×
      Tapes₃ Block ws₁.sum ws₂.sum ws₃.sum × Tapes₃ Block J₁ J₂ J₃ → Finset (Fin (2 ^ h₁)) :=
    fun θ => Finset.univ.filter fun j => ∀ a, posIdx (loopPos h₁ G.queries₀ K₀ hq₀
      (grpAt (groupsOf G (R₀.withPoints.nh + (ℰ).np)
        (𝔨 θ.2.1)) (G.lanes₀ + 2))) a ≠ j
  let δ : ProverTape (sorts Fp Fq2) (kind p) (schedule p) ×
      Tapes₃ Block ws₁.sum ws₂.sum ws₃.sum × Tapes₃ Block J₁ J₂ J₃ → Fin (2 ^ h₁) → ℝ≥0∞ :=
    fun θ j => ((Fintype.card F128 : ℝ≥0∞)⁻¹) ^ (2 ^ (G.lanes₀ - 1) -
      coinHits (𝔯 θ.2.1) k₀
        (bitsPoint Novel.beta128 j))
  have hmain := plainColumnGuess_of_view leaf₀ hleaf P' 𝔖ₖ 𝔤 𝔪 qK θlaw
    (uniform (S.PadIdx → F128))
    (fun θ pd => ((((θ.1, pd), default), default, default), mergeTapes₃ st₁ st₂ st₃ θ.2.1 θ.2.2))
    (fun θ pd => ((wideLayoutChk ℰ Why D piv Src Cm M₀ Sat).prover x w).view (θ.1, pd)
      (𝔨 θ.2.1))
    (fun θ r => ((forgetView (romGood₃ h₁ h₂) (stageView (blake2sStageView (h₁ := h₁) (h₂ := h₂)
        (optSer ser) (optSer serO) (sqOpened₁ ℰ 𝒦 ws₁ ws₂ x)
        (fun _ _ _ z => lastOpenedOf 𝒦 (firstLeaf h₁ h₂) z)
        (fun _ _ _ z => columnOfView (wideSlices ℰ Why D hK) z)) ws₁.sum ws₂.sum
        (Rounds.splitView ((wideLayoutChk ℰ Why D piv Src Cm M₀ Sat).halt x) (ws₁ ++ ws₂ ++ ws₃)
          r))).map (compressView (stop₂ G h₁) (stop₃ G K₀ K₁ h₂))).bind
        (weaveViewAt due₁ due₂ due₃ st₁ st₂ st₃ ws₁.sum ws₂.sum ws₃.sum
          (List.ofFn θ.2.2.1, List.ofFn θ.2.2.2.1, List.ofFn θ.2.2.2.2)))
    Cl δ ?hlaw ?hfac ?hcl ?hfib
  case hlaw =>
    intro f
    unfold openDraw
    simp only [θlaw, prodLaw, expect_bind, expect_map]
    refine expect_congr fun s _ => ?_
    calc _ = expect (uniform (S.PadIdx → F128)) (fun pd =>
          expect (openTapes Block ws₁.sum ws₂.sum ws₃.sum) fun t =>
            expect (openTapes Block J₁ J₂ J₃) fun u =>
              f ((((s, pd), default), default, default), mergeTapes₃ st₁ st₂ st₃ t u)) :=
          expect_congr fun pd _ => expect_openTapes_mergeTapes₃ st₁ st₂ st₃ _ _ _ _ _ _ _
      _ = _ := by
          rw [expect_comm]
          refine expect_congr fun t _ => ?_
          rw [expect_comm]
  case hfac =>
    intro θ pd
    rw [hopen]
    exact workProverAt₃_forget_view_chk ℰ Why D piv Src Cm M₀ Sat paths₁ paths₂ ser serO ws₁ ws₂
      ws₃ x w R st₁ st₂ st₃ due₁ due₂ due₃ hD₁ hD₂ hD₃ hK hpos hsq hq hk hws₁ hws₂ (stop₂ G h₁)
          (stop₃ G K₀ K₁ h₂)
      (θ.1, pd) default default default θ.2.1 θ.2.2
  case hcl =>
    intro θ pd j hg hj
    have hc := hC _ j hj
    rw [hopen] at hg hc
    have hv := workProverAt₃_opened₁_chk ℰ Why D piv Src Cm M₀ Sat paths₁ paths₂ ser serO ws₁ ws₂
      ws₃ x w R st₁ st₂ st₃ due₁ due₂ due₃ hD₁ hD₂ hD₃ hK hpos hsq hq hws₁ hws₂ (stop₂ G h₁)
      (stop₃ G K₀ K₁ h₂) (θ.1, pd) default default default θ.2.1 θ.2.2 _
      (by unfold forgetView; rw [ite_eq_left hg])
    rw [hv] at hc
    simp only [Cl, Finset.mem_filter, Finset.mem_univ, true_and]
    intro a ha
    apply hc
    unfold wideOpened₁ ColumnCode.opened₀
    refine Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ?_⟩
    rw [← ha]
    change Fin.castAdd (2 ^ h₂) (posIdx (loopPos h₁ G.queries₀ K₀ hq₀
      (grpAt (groupsOf G (R₀.withPoints.nh + (ℰ).np) _) (G.lanes₀ + 2))) a) = _
    rw [keyChallenges_grpAt_coded R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ ws₁ ws₂ ws₃ cnt dec hA₁ hA₂ θ.2.1]
  case hfib =>
    intro θ j hj r y
    rw [hrows]
    have hlen := length_keyChallenges_coded R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ ws₁ ws₂ ws₃ cnt dec hA₁ hA₂ hA₃
      θ.2.1
    let f : Fin ((ℰ).nh + (ℰ).np + G.groups) → Fin k → Block :=
      fun i => (𝔨 θ.2.1).getD i default
    have hf : List.ofFn f = 𝔨 θ.2.1 := by
      refine List.ext_getElem (by rw [List.length_ofFn, hlen]; rfl) fun i hi₁ hi₂ => ?_
      rw [List.getElem_ofFn]
      exact List.getD_eq_getElem _ _ hi₂
    have hx : ∀ a, (𝔯 θ.2.1).pos₀ a ≠
        bitsPoint Novel.beta128 j :=
      (rustRawAt_pos₀_ne_iff Novel.beta128 h₁ h₂ K₀ K₁ hq₀ hq₁ linearIndependent_beta128 hh₁ _ _
        j).mpr (Finset.mem_filter.mp hj).2
    have hκ : (ℰ).frame.coins ((game (tableModel P Cm Src M₀)
        (replay (Why := Why) P (withPointsHeader header G.pins)) (schedule p)).header x
          (((ℰ).rounds (Why := Why) (tableModel P Cm Src M₀)).headerCoins (List.ofFn f)))
        (groupsOf G ((ℰ).nh + (ℰ).np) (List.ofFn f)) =
        novelCoins Novel.beta128 (𝔯 θ.2.1) := by
      rw [hf]
      exact codedFrame_coins (Fp := Fp) R₀.withPoints Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ cnt
        dec p _ _
    have key := roundsProver_leaf_guess_prob_le
      (Γ := game (tableModel P Cm Src M₀) (replay (Why := Why) P (withPointsHeader header G.pins))
        (schedule p))
      (Pr := (ℰ).rounds (Why := Why) (tableModel P Cm Src M₀)) (D := D) (F := (ℰ).frame) piv
      (blindSq p P.witnessWords) ((ℰ).goodChk (Why := Why) D) Novel.beta128
      linearIndependent_beta128 L.cube_first k₀ hk₀ (L.room k₀ hk₀) L.size
      (groupFrame_inRounds _ _ _) 𝒦 (fun j => bitsPoint Novel.beta128 j)
      (rustCode_ev₀ Novel.beta128 h₁ h₂ K₀ K₁ hq₀ hq₁) x w θ.1 f
      (𝔯 θ.2.1) hκ j hx _ le_rfl (fun v => v = r)
      (fun _ => y)
    rw [hf] at key
    exact key
  refine fun Gc hG => (hmain Gc hG).trans ?_
  have hunif : θlaw.map (fun θ => hitCoins (𝔯 θ.2.1) k₀) =
      uniform (Fin (G.pins + G.deep₀ k₀) → F128) := by
    have hν : θlaw.map (fun θ => θ.2.1.1) = uniform (Fin ws₁.sum → Block) := by
      have hc : ∀ {β γ : Type} (q : PMF β) (b : γ), q.map (fun _ => b) = PMF.pure b :=
        fun q b => PMF.map_const q b
      have hb : ∀ {β γ : Type} (q : PMF β) (f : β → γ),
          q.bind (fun a => PMF.pure (f a)) = q.map f :=
        fun q f => PMF.bind_pure_comp f q
      simp only [θlaw, openTapes, PMF.map_bind, PMF.map_comp, Function.comp_def, hc,
        PMF.bind_const, hb]
      exact PMF.map_id _
    exact hitCoins_regroup_uniform R₀ Novel.beta128 h₁ h₂ K₀ K₁ hq₀ hq₁ (ℰ).np x k₀ hk₀ hkw
      (ws₁ ++ ws₂ ++ ws₃) (ws₂ ++ ws₃) (by rw [hA₁, List.append_assoc]) _
      List.length_ofFn.symm θlaw (le_of_eq (congrArg List.sum hA₁.symm)) (fun θ => θ.2.1.1) hν _
      (fun θ => List.ofFn (mixAt (cutLen (stop₂ G h₁) θ.2.1.2.1) θ.2.1.2.1 default) ++
        List.ofFn (mixAt (cutLen (stop₃ G K₀ K₁ h₂) θ.2.1.2.2) θ.2.1.2.2 default))
      (fun θ => List.append_assoc _ _ _)
  calc (qK ℓ : ℝ≥0∞) * expect θlaw (fun θ => ∑ j ∈ Cl θ, δ θ j)
      ≤ qK ℓ * expect θlaw (fun θ => ∑ j, δ θ j) :=
        mul_le_mul' le_rfl (expect_mono fun θ _ =>
          Finset.sum_le_sum_of_subset (Finset.subset_univ _))
    _ = qK ℓ * ∑ j, expect θlaw (fun θ => δ θ j) := by rw [expect_finset_sum]
    _ ≤ qK ℓ * ∑ _j : Fin (2 ^ h₁),
          2 ^ (G.pins + G.deep₀ k₀) * ((Fintype.card F128 : ℝ≥0∞)⁻¹) ^ 2 ^ (G.lanes₀ - 1) :=
        mul_le_mul' le_rfl (Finset.sum_le_sum fun j _ =>
          expect_coinHits_le θlaw (fun θ => 𝔯 θ.2.1) k₀
            hunif _ _)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

variable [chk : PublicCheck S] in
/-- **A closed plain column of the first tree is hard to guess from the view of the hashed
prover at a key opening, for any codes of the decoder and any due rounds.** The statement of
`key_plainColumnGuess_chk` for the decoder `codedDecoder cnt dec`, the prover
`workProverChkAt₃` that sends at rounds with the laws `DueLaws`, the rules `weaveRulesAt` and
the test `workGoodAt`: a cache drawn from a law that reads only the view, with at most `qK ℓ`
leaf entries on the views that pass, holds the leaf input of a plain column that the view
leaves closed with probability at most
`qK ℓ · 2 ^ h₁ · 2 ^ (pins + deep₀ 0) · |F128| ^ -(2 ^ (lanes₀ - 1))`. The bound does not
depend on the codes or on the rounds. `key_plainColumnGuess_chk` is the case `rustCnt`,
`rustDec`, `gateAt`. The hypotheses are those of `key_plainColumnGuess`, at this decoder.

Here the first stage is `stage₁Of G K₀ K₁ ws₀` for any widths `ws₀` of the rounds of the header
and of the step list, each with a squeeze and none with more than `k` (`hS`).
`key_plainColumnGuessAt_chk` is the case of rounds of one squeeze. -/
theorem key_plainColumnGuessAt_chk_of (hD₁ : DueLaws st₁ due₁) (hD₂ : DueLaws st₂ due₂)
    (hD₃ : DueLaws st₃ due₃) {ℓ : Blake2sOracle} {Salt Tr₁ Tr₂ R₁ R₂ Out : Type}
    {F' : FSFormat₃ blake2s .transcript ℓ Salt (List F128) (Blake2sView₃ h₁ h₂) Tr₁ Tr₂ R₁ R₂ Out
      (2 ^ h₁) (2 ^ h₂)}
    (P' : FSProver₃ F' (((ProverTape (sorts Fp Fq2) (kind p) (schedule p) ×
      (S.PadIdx → F128)) × (Fin (ws₁ ++ ws₂ ++ ws₃).length → Fin k → Block)) ×
        (Fin ws₂.sum → Block) × (Fin ws₃.sum → Block)))
    (hview : P'.view = (𝔓ₖ).view) (hrows : P'.rows₁ = (𝔓ₖ).rows₁)
    (hC : ∀ v j, j ∉ plainOpened F' v → Fin.castAdd (2 ^ h₂) j ∉ v.opened₁)
    (leaf₀ : List F128 → blake2s.domain ℓ) (hleaf : Function.Injective leaf₀)
    (L : LeafRoom G S) (hh₁ : h₁ ≤ 128) (k₀ : Fin G.lanes₀) (hk₀ : (k₀ : ℕ) = 0)
    (hkw : ∀ g, groupWidth G K₀ K₁ g ≤ k) (hq : 0 < G.queries₁)
    {ws₀ : List ℕ}
    (hS : Singles ws₀ (R₀.withPoints.nh + (ℰ).np) k) (hA₁ : ws₁ = stage₁Of G K₀ K₁ ws₀)
    (hA₂ : ws₂ = stage₂ G K₀)
    (hA₃ : ws₃ = stage₃ G K₀ K₁) (qK : Blake2sOracle → ℕ) :
    PlainColumnGuess leaf₀ P' 𝔖ₖ 𝔤 𝔪 qK (qK ℓ * ((2 ^ h₁ : ℕ) * (2 ^ (G.pins + G.deep₀ k₀) *
      ((Fintype.card F128 : ℝ≥0∞)⁻¹) ^ 2 ^ (G.lanes₀ - 1)))) := by
  classical
  have hK₀ : K₀ ≤ k := by
    have h := hkw (G.lanes₀ + 2)
    simpa [groupWidth] using h
  have hK := codedCode_reads (Hd := Hd × (Fin G.pins → F128)) (Fp := Fp) R₀.withPoints
    Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ cnt dec p
  have hpos := rustCode_earlyPos (Hd := Hd × (Fin G.pins → F128)) (G := G) Novel.beta128 k h₁
    h₂ K₀ K₁ hq₀ hq₁
  have hsq : SqueezePos ℰ 𝒦 ws₁ ws₂ := by
    rw [hA₁, hA₂]
    exact codedCode_squeezePos_of (Hd := Hd × (Fin G.pins → F128)) (Fp := Fp) R₀.withPoints
      Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ cnt dec p hK₀ hS.length
  have hk : ∀ w ∈ ws₁ ++ ws₂ ++ ws₃, w ≤ k := by
    rw [hA₁, hA₂, hA₃]
    exact width_le_of G K₀ K₁ hkw (NeZero.pos k) hS.le
  have hws₁ : ws₁.length = (ℰ).nh + (ℰ).np + (G.lanes₀ + 1) := by
    rw [hA₁, length_stage₁Of, hS.length]
    rfl
  have hws₂ : ws₂.length = 2 := by
    rw [hA₂]
    rfl
  -- The view of `P'` is the view of the hashed prover.
  have hopen : openViewOf P' 𝔖ₖ = openViewOf 𝔓ₖ 𝔖ₖ := by
    funext ω b
    unfold openViewOf
    rw [hview]
  -- The draw: the prover's tape and the tapes of the oracle, then the pads.
  let θlaw : PMF (ProverTape (sorts Fp Fq2) (kind p) (schedule p) ×
      Tapes₃ Block ws₁.sum ws₂.sum ws₃.sum × Tapes₃ Block J₁ J₂ J₃) :=
    (tapes (ℰ).laws (schedule p)).prover.bind fun s =>
      (openTapes Block ws₁.sum ws₂.sum ws₃.sum).bind fun t =>
        (openTapes Block J₁ J₂ J₃).map fun u => (s, t, u)
  -- The closed columns and the bound of each, for fixed `θ`.
  let Cl : ProverTape (sorts Fp Fq2) (kind p) (schedule p) ×
      Tapes₃ Block ws₁.sum ws₂.sum ws₃.sum × Tapes₃ Block J₁ J₂ J₃ → Finset (Fin (2 ^ h₁)) :=
    fun θ => Finset.univ.filter fun j => ∀ a, posIdx (loopPos h₁ G.queries₀ K₀ hq₀
      (grpAt (groupsOf G (R₀.withPoints.nh + (ℰ).np)
        (𝔨 θ.2.1)) (G.lanes₀ + 2))) a ≠ j
  let δ : ProverTape (sorts Fp Fq2) (kind p) (schedule p) ×
      Tapes₃ Block ws₁.sum ws₂.sum ws₃.sum × Tapes₃ Block J₁ J₂ J₃ → Fin (2 ^ h₁) → ℝ≥0∞ :=
    fun θ j => ((Fintype.card F128 : ℝ≥0∞)⁻¹) ^ (2 ^ (G.lanes₀ - 1) -
      coinHits (𝔯 θ.2.1) k₀
        (bitsPoint Novel.beta128 j))
  have hmain := plainColumnGuess_of_view leaf₀ hleaf P' 𝔖ₖ 𝔤 𝔪 qK θlaw
    (uniform (S.PadIdx → F128))
    (fun θ pd => ((((θ.1, pd), default), default, default), mergeTapes₃ st₁ st₂ st₃ θ.2.1 θ.2.2))
    (fun θ pd => ((wideLayoutChk ℰ Why D piv Src Cm M₀ Sat).prover x w).view (θ.1, pd)
      (𝔨 θ.2.1))
    (fun θ r => ((forgetView (romGood₃ h₁ h₂) (stageView (blake2sStageView (h₁ := h₁) (h₂ := h₂)
        (optSer ser) (optSer serO) (sqOpened₁ ℰ 𝒦 ws₁ ws₂ x)
        (fun _ _ _ z => lastOpenedOf 𝒦 (firstLeaf h₁ h₂) z)
        (fun _ _ _ z => columnOfView (wideSlices ℰ Why D hK) z)) ws₁.sum ws₂.sum
        (Rounds.splitView ((wideLayoutChk ℰ Why D piv Src Cm M₀ Sat).halt x) (ws₁ ++ ws₂ ++ ws₃)
          r))).map (compressView (stop₂ G h₁) (stop₃ G K₀ K₁ h₂))).bind
        (weaveViewAt due₁ due₂ due₃ st₁ st₂ st₃ ws₁.sum ws₂.sum ws₃.sum
          (List.ofFn θ.2.2.1, List.ofFn θ.2.2.2.1, List.ofFn θ.2.2.2.2)))
    Cl δ ?hlaw ?hfac ?hcl ?hfib
  case hlaw =>
    intro f
    unfold openDraw
    simp only [θlaw, prodLaw, expect_bind, expect_map]
    refine expect_congr fun s _ => ?_
    calc _ = expect (uniform (S.PadIdx → F128)) (fun pd =>
          expect (openTapes Block ws₁.sum ws₂.sum ws₃.sum) fun t =>
            expect (openTapes Block J₁ J₂ J₃) fun u =>
              f ((((s, pd), default), default, default), mergeTapes₃ st₁ st₂ st₃ t u)) :=
          expect_congr fun pd _ => expect_openTapes_mergeTapes₃ st₁ st₂ st₃ _ _ _ _ _ _ _
      _ = _ := by
          rw [expect_comm]
          refine expect_congr fun t _ => ?_
          rw [expect_comm]
  case hfac =>
    intro θ pd
    rw [hopen]
    exact workProverAt₃_forget_view_chk ℰ Why D piv Src Cm M₀ Sat paths₁ paths₂ ser serO ws₁ ws₂
      ws₃ x w R st₁ st₂ st₃ due₁ due₂ due₃ hD₁ hD₂ hD₃ hK hpos hsq hq hk hws₁ hws₂ (stop₂ G h₁)
          (stop₃ G K₀ K₁ h₂)
      (θ.1, pd) default default default θ.2.1 θ.2.2
  case hcl =>
    intro θ pd j hg hj
    have hc := hC _ j hj
    rw [hopen] at hg hc
    have hv := workProverAt₃_opened₁_chk ℰ Why D piv Src Cm M₀ Sat paths₁ paths₂ ser serO ws₁ ws₂
      ws₃ x w R st₁ st₂ st₃ due₁ due₂ due₃ hD₁ hD₂ hD₃ hK hpos hsq hq hws₁ hws₂ (stop₂ G h₁)
      (stop₃ G K₀ K₁ h₂) (θ.1, pd) default default default θ.2.1 θ.2.2 _
      (by unfold forgetView; rw [ite_eq_left hg])
    rw [hv] at hc
    simp only [Cl, Finset.mem_filter, Finset.mem_univ, true_and]
    intro a ha
    apply hc
    unfold wideOpened₁ ColumnCode.opened₀
    refine Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ?_⟩
    rw [← ha]
    change Fin.castAdd (2 ^ h₂) (posIdx (loopPos h₁ G.queries₀ K₀ hq₀
      (grpAt (groupsOf G (R₀.withPoints.nh + (ℰ).np) _) (G.lanes₀ + 2))) a) = _
    rw [keyChallenges_grpAt_coded_of R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ ws₁ ws₂ ws₃ cnt dec hS hA₁ hA₂ θ.2.1]
  case hfib =>
    intro θ j hj r y
    rw [hrows]
    have hlen := length_keyChallenges_coded_of R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ ws₁ ws₂ ws₃ cnt dec hS hA₁
      hA₂ hA₃
      θ.2.1
    let f : Fin ((ℰ).nh + (ℰ).np + G.groups) → Fin k → Block :=
      fun i => (𝔨 θ.2.1).getD i default
    have hf : List.ofFn f = 𝔨 θ.2.1 := by
      refine List.ext_getElem (by rw [List.length_ofFn, hlen]; rfl) fun i hi₁ hi₂ => ?_
      rw [List.getElem_ofFn]
      exact List.getD_eq_getElem _ _ hi₂
    have hx : ∀ a, (𝔯 θ.2.1).pos₀ a ≠
        bitsPoint Novel.beta128 j :=
      (rustRawAt_pos₀_ne_iff Novel.beta128 h₁ h₂ K₀ K₁ hq₀ hq₁ linearIndependent_beta128 hh₁ _ _
        j).mpr (Finset.mem_filter.mp hj).2
    have hκ : (ℰ).frame.coins ((game (tableModel P Cm Src M₀)
        (replay (Why := Why) P (withPointsHeader header G.pins)) (schedule p)).header x
          (((ℰ).rounds (Why := Why) (tableModel P Cm Src M₀)).headerCoins (List.ofFn f)))
        (groupsOf G ((ℰ).nh + (ℰ).np) (List.ofFn f)) =
        novelCoins Novel.beta128 (𝔯 θ.2.1) := by
      rw [hf]
      exact codedFrame_coins (Fp := Fp) R₀.withPoints Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ cnt
        dec p _ _
    have key := roundsProver_leaf_guess_prob_le
      (Γ := game (tableModel P Cm Src M₀) (replay (Why := Why) P (withPointsHeader header G.pins))
        (schedule p))
      (Pr := (ℰ).rounds (Why := Why) (tableModel P Cm Src M₀)) (D := D) (F := (ℰ).frame) piv
      (blindSq p P.witnessWords) ((ℰ).goodChk (Why := Why) D) Novel.beta128
      linearIndependent_beta128 L.cube_first k₀ hk₀ (L.room k₀ hk₀) L.size
      (groupFrame_inRounds _ _ _) 𝒦 (fun j => bitsPoint Novel.beta128 j)
      (rustCode_ev₀ Novel.beta128 h₁ h₂ K₀ K₁ hq₀ hq₁) x w θ.1 f
      (𝔯 θ.2.1) hκ j hx _ le_rfl (fun v => v = r)
      (fun _ => y)
    rw [hf] at key
    exact key
  refine fun Gc hG => (hmain Gc hG).trans ?_
  have hunif : θlaw.map (fun θ => hitCoins (𝔯 θ.2.1) k₀) =
      uniform (Fin (G.pins + G.deep₀ k₀) → F128) := by
    have hν : θlaw.map (fun θ => θ.2.1.1) = uniform (Fin ws₁.sum → Block) := by
      have hc : ∀ {β γ : Type} (q : PMF β) (b : γ), q.map (fun _ => b) = PMF.pure b :=
        fun q b => PMF.map_const q b
      have hb : ∀ {β γ : Type} (q : PMF β) (f : β → γ),
          q.bind (fun a => PMF.pure (f a)) = q.map f :=
        fun q f => PMF.bind_pure_comp f q
      simp only [θlaw, openTapes, PMF.map_bind, PMF.map_comp, Function.comp_def, hc,
        PMF.bind_const, hb]
      exact PMF.map_id _
    exact hitCoins_regroup_uniform_of R₀ Novel.beta128 h₁ h₂ K₀ K₁ hq₀ hq₁ (ℰ).np x k₀ hk₀ hkw hS
      (ws₁ ++ ws₂ ++ ws₃) (ws₂ ++ ws₃) (by rw [hA₁, List.append_assoc]) _
      List.length_ofFn.symm θlaw (le_of_eq (congrArg List.sum hA₁.symm)) (fun θ => θ.2.1.1) hν _
      (fun θ => List.ofFn (mixAt (cutLen (stop₂ G h₁) θ.2.1.2.1) θ.2.1.2.1 default) ++
        List.ofFn (mixAt (cutLen (stop₃ G K₀ K₁ h₂) θ.2.1.2.2) θ.2.1.2.2 default))
      (fun θ => List.append_assoc _ _ _)
  calc (qK ℓ : ℝ≥0∞) * expect θlaw (fun θ => ∑ j ∈ Cl θ, δ θ j)
      ≤ qK ℓ * expect θlaw (fun θ => ∑ j, δ θ j) :=
        mul_le_mul' le_rfl (expect_mono fun θ _ =>
          Finset.sum_le_sum_of_subset (Finset.subset_univ _))
    _ = qK ℓ * ∑ j, expect θlaw (fun θ => δ θ j) := by rw [expect_finset_sum]
    _ ≤ qK ℓ * ∑ _j : Fin (2 ^ h₁),
          2 ^ (G.pins + G.deep₀ k₀) * ((Fintype.card F128 : ℝ≥0∞)⁻¹) ^ 2 ^ (G.lanes₀ - 1) :=
        mul_le_mul' le_rfl (Finset.sum_le_sum fun j _ =>
          expect_coinHits_le θlaw (fun θ => 𝔯 θ.2.1) k₀
            hunif _ _)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end KeyAt

section Key

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd : Type} {p : Profile} {G : Geometry} {S : Placement G}
  {header : Stmt → HC → Hd} (R₀ : HeaderReading Stmt HC Hd header G) (fq2 : Block → Fq2)
  (k : ℕ) [NeZero k] (h₁ h₂ K₀ K₁ : ℕ) (hq₀ : G.queries₀ ≤ 2 ^ h₁)
  (hq₁ : G.queries₁ ≤ 2 ^ h₂) (Why : Type)
  {P : Compiled p Fp Fq2 Stmt (Hd × (Fin G.pins → F128)) (Fin G.pins → F128)}
  (D : LayoutS.DataLayout S (DataIdx p P.witnessWords)) (piv : Fin G.pins → S.PadIdx)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
  (ser serO : RoundMsg (Fin G.pins → F128) (Chunk (sorts Fp Fq2)) F128 → List UInt8)
  (Src : Source p Fp Fq2 Stmt (Hd × (Fin G.pins → F128)) (Fin G.pins → F128))
  (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
  (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin G.pins → F128))
    (Fin G.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
  (R : Rules₃) (st₁ st₂ st₃ : List (WStep Block)) (J₁ J₂ J₃ : ℕ) (x : Stmt) (w : Wit)
  (ws₁ ws₂ ws₃ : List ℕ)

/-- The decoder of the endpoints. -/
local notation "ℰ" =>
  rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ p

/-- The code of the endpoints. -/
local notation "𝒦" => rustCode (Hd := (Hd × (Fin G.pins → F128))) (G := G) Novel.beta128 k h₁
  h₂ K₀ K₁ hq₀ hq₁

/-- The field elements that the decoder of the endpoints reads at the challenges
`keyChallenges t`. -/
noncomputable def keyRaw (t : Tapes₃ Block ws₁.sum ws₂.sum ws₃.sum) : Raw F128 G :=
  rustRawAt Novel.beta128 h₁ h₂ K₀ K₁ hq₀ hq₁
    (R₀.withPoints.z (withPointsHeader header G.pins x
      (R₀.withPoints.decH fun i => blk ((keyChallenges (G := G) k h₁ h₂ K₀ K₁ ws₁ ws₂ ws₃ t).getD i
        default) 0)))
    (groupsOf G (R₀.withPoints.nh + (ℰ).np) (keyChallenges (G := G) k h₁ h₂ K₀ K₁ ws₁ ws₂ ws₃ t))

omit [Fintype Fp] [Fintype Fq2] in
/-- `keyRaw` is `keyRawCoded` at the codes `rustCnt`, `rustDec` of `rustDecoder`, by
definition. -/
theorem keyRaw_eq_coded (t : Tapes₃ Block ws₁.sum ws₂.sum ws₃.sum) :
    keyRaw (Fp := Fp) (p := p) R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ x ws₁ ws₂ ws₃ t =
      keyRawCoded (Fp := Fp) (p := p) R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ x ws₁ ws₂ ws₃ rustCnt (rustDec fq2)
        t :=
  rfl

set_option quotPrecheck false in
/-- The challenges of the endpoints at the tapes of the stages. -/
local notation "𝔨" => keyChallenges (G := G) k h₁ h₂ K₀ K₁ ws₁ ws₂ ws₃

set_option quotPrecheck false in
/-- The field elements that the decoder reads at the tapes of the stages. -/
local notation "𝔯" => keyRaw (Fp := Fp) (p := p) R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ x ws₁ ws₂ ws₃

omit [Fintype Fp] [Fintype Fq2] in
/-- The challenges of the endpoints are one wide challenge for each round of the three
stages, for the widths `stage₁`, `stage₂`, `stage₃` of the endpoints. `key_plainColumnGuess` uses
it to read the challenges as a function for `roundsProver_leaf_guess_prob_le`. -/
theorem length_keyChallenges (hA₁ : ws₁ = stage₁ G K₀ K₁ (R₀.withPoints.nh + (ℰ).np))
    (hA₂ : ws₂ = stage₂ G K₀) (hA₃ : ws₃ = stage₃ G K₀ K₁)
    (t : Tapes₃ Block ws₁.sum ws₂.sum ws₃.sum) :
    (𝔨 t).length =
      R₀.withPoints.nh + (ℰ).np + G.groups :=
  length_keyChallenges_coded R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ ws₁ ws₂ ws₃ rustCnt (rustDec fq2) hA₁ hA₂ hA₃
    t

omit [Fintype Fp] [Fintype Fq2] in
/-- **The wide challenges of the first two stages are the first of the challenges of the
endpoints**: the positions of level 0 read at the challenges of the first two stages with
default shadows are those read at `keyChallenges t`. `key_plainColumnGuess` uses it to match the
positions of `workProver₃_opened₁` with the closed columns that it bounds. -/
theorem keyChallenges_grpAt (hA₁ : ws₁ = stage₁ G K₀ K₁ (R₀.withPoints.nh + (ℰ).np))
    (hA₂ : ws₂ = stage₂ G K₀)
    (t : Tapes₃ Block ws₁.sum ws₂.sum ws₃.sum) :
    grpAt (groupsOf G (R₀.withPoints.nh + (ℰ).np) (Rounds.regroup (ws₁ ++ ws₂)
      (List.replicate (ws₁ ++ ws₂).length default)
      (List.ofFn t.1 ++ List.ofFn (mixAt (cutLen (stop₂ G h₁) t.2.1) t.2.1 default))))
      (G.lanes₀ + 2) =
    grpAt (groupsOf G (R₀.withPoints.nh + (ℰ).np) (𝔨 t))
      (G.lanes₀ + 2) :=
  keyChallenges_grpAt_coded R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ ws₁ ws₂ ws₃ rustCnt (rustDec fq2) hA₁ hA₂ t

/-- The prover with searches of the endpoints. -/
local notation "𝔓" => workProver₃ (P := P) ℰ Why D piv Src Cm M₀ Sat R paths₁ paths₂ ser serO 𝒦
  ws₁ ws₂ ws₃ st₁ st₂ st₃ x w

/-- The prover with searches of the endpoints, for the check of a `PublicCheck`. -/
local notation "𝔓ₖ" => workProverChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat R paths₁ paths₂ ser serO 𝒦
  ws₁ ws₂ ws₃ st₁ st₂ st₃ x w

/-- The rules of an attempt of the endpoints. -/
local notation "𝔖" => weaveRules st₁ st₂ st₃ (sqRules₃ (P := P) ℰ Why D piv Src Cm M₀ Sat ws₁
  ws₂ ws₃ x w (stop₂ G h₁) (stop₃ G K₀ K₁ h₂)) J₁ J₂ J₃

/-- The rules of an attempt of the endpoints, for the check of a `PublicCheck`. -/
local notation "𝔖ₖ" => weaveRules st₁ st₂ st₃ (sqRulesChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat ws₁
  ws₂ ws₃ x w (stop₂ G h₁) (stop₃ G K₀ K₁ h₂)) J₁ J₂ J₃

set_option quotPrecheck false in
/-- The public test of an attempt of the endpoints. -/
local notation "𝔤" => workGood st₁ st₂ st₃ ws₁.sum ws₂.sum ws₃.sum J₁ J₂ J₃
  (romGood₃ h₁ h₂)

set_option quotPrecheck false in
/-- The law of the state of an attempt of the endpoints. -/
local notation "𝔪" => (prodLaw (tapes (ℰ).laws (schedule p)).prover
  (uniform (S.PadIdx → F128))).map fun ω => ((ω, default), default, default)

variable [chk : PublicCheck S] in
/-- `key_plainColumnGuess` for the check of a `PublicCheck`: the same statement with
`Decoder.goodChk` in place of `Decoder.good`. `key_plainColumnGuess` is the case
`PublicCheck.pruned`. -/
theorem key_plainColumnGuess_chk {ℓ : Blake2sOracle} {Salt Tr₁ Tr₂ R₁ R₂ Out : Type}
    {F' : FSFormat₃ blake2s .transcript ℓ Salt (List F128) (Blake2sView₃ h₁ h₂) Tr₁ Tr₂ R₁ R₂ Out
      (2 ^ h₁) (2 ^ h₂)}
    (P' : FSProver₃ F' (((ProverTape (sorts Fp Fq2) (kind p) (schedule p) ×
      (S.PadIdx → F128)) × (Fin (ws₁ ++ ws₂ ++ ws₃).length → Fin k → Block)) ×
        (Fin ws₂.sum → Block) × (Fin ws₃.sum → Block)))
    (hview : P'.view = (𝔓ₖ).view) (hrows : P'.rows₁ = (𝔓ₖ).rows₁)
    (hC : ∀ v j, j ∉ plainOpened F' v → Fin.castAdd (2 ^ h₂) j ∉ v.opened₁)
    (leaf₀ : List F128 → blake2s.domain ℓ) (hleaf : Function.Injective leaf₀)
    (L : LeafRoom G S) (hh₁ : h₁ ≤ 128) (k₀ : Fin G.lanes₀) (hk₀ : (k₀ : ℕ) = 0)
    (hkw : ∀ g, groupWidth G K₀ K₁ g ≤ k) (hq : 0 < G.queries₁)
    (hA₁ : ws₁ = stage₁ G K₀ K₁ (R₀.withPoints.nh + (ℰ).np)) (hA₂ : ws₂ = stage₂ G K₀)
    (hA₃ : ws₃ = stage₃ G K₀ K₁) (qK : Blake2sOracle → ℕ) :
    PlainColumnGuess leaf₀ P' 𝔖ₖ 𝔤 𝔪 qK (qK ℓ * ((2 ^ h₁ : ℕ) * (2 ^ (G.pins + G.deep₀ k₀) *
      ((Fintype.card F128 : ℝ≥0∞)⁻¹) ^ 2 ^ (G.lanes₀ - 1)))) := by
  have key := key_plainColumnGuessAt_chk R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO
    Src Cm M₀ Sat R st₁ st₂ st₃ J₁ J₂ J₃ x w ws₁ ws₂ ws₃ rustCnt (rustDec fq2) (gateAt st₁)
    (gateAt st₂) (gateAt st₃) (gateAt_laws st₁) (gateAt_laws st₂) (gateAt_laws st₃) P'
    (by rw [workProverChkAt₃_gateAt]; exact hview) (by rw [workProverChkAt₃_gateAt]; exact hrows)
    hC leaf₀ hleaf L hh₁ k₀ hk₀ hkw hq hA₁ hA₂ hA₃ qK
  rwa [weaveRulesAt_gateAt, workGoodAt_gateAt] at key

/-- **A closed plain column of the first tree is hard to guess from the view of the hashed prover
at a key opening.** For the hashed prover with searches `workProver₃` at the arguments of the
endpoints of `KeyOpeningRomPlain.lean` (any geometry, placement, data layout, pivots, rules `R` and
step lists), seen through a prover `P'` of any format `F'` with its view and its columns of the
first tree (`hview`, `hrows`), the rules, the public test and the law of the state of
`keyPlainRealGame`: a cache drawn from a law that reads only the view, with at most `qK ℓ` leaf
entries on the views that pass, holds the leaf input of a plain column that the view leaves closed
with probability at most `qK ℓ · 2 ^ h₁ · 2 ^ (pins + deep₀ 0) · |F128| ^ -(2 ^ (lanes₀ - 1))`.

It is `plainColumnGuess_of_view` with the factorization of `PlainColumnWork.lean`, the leaf bound
`roundsProver_leaf_guess_prob_le` for each value of the prover's tape and the tapes of the
oracle, and the average over the hit coins (`hitCoins_regroup_uniform`, `expect_coinHits_le`).
Conditional on `hC` (a column that the format leaves closed is not opened by the view) and `hleaf`
(the leaf input determines the column), which are facts of the format, on `L`, `hh₁`, `hkw` and
`hq`, which hold at each key, and on `hA₁`, `hA₂`, `hA₃`: the widths are those of the
endpoints. -/
theorem key_plainColumnGuess {ℓ : Blake2sOracle} {Salt Tr₁ Tr₂ R₁ R₂ Out : Type}
    {F' : FSFormat₃ blake2s .transcript ℓ Salt (List F128) (Blake2sView₃ h₁ h₂) Tr₁ Tr₂ R₁ R₂ Out
      (2 ^ h₁) (2 ^ h₂)}
    (P' : FSProver₃ F' (((ProverTape (sorts Fp Fq2) (kind p) (schedule p) ×
      (S.PadIdx → F128)) × (Fin (ws₁ ++ ws₂ ++ ws₃).length → Fin k → Block)) ×
        (Fin ws₂.sum → Block) × (Fin ws₃.sum → Block)))
    (hview : P'.view = (𝔓).view) (hrows : P'.rows₁ = (𝔓).rows₁)
    (hC : ∀ v j, j ∉ plainOpened F' v → Fin.castAdd (2 ^ h₂) j ∉ v.opened₁)
    (leaf₀ : List F128 → blake2s.domain ℓ) (hleaf : Function.Injective leaf₀)
    (L : LeafRoom G S) (hh₁ : h₁ ≤ 128) (k₀ : Fin G.lanes₀) (hk₀ : (k₀ : ℕ) = 0)
    (hkw : ∀ g, groupWidth G K₀ K₁ g ≤ k) (hq : 0 < G.queries₁)
    (hA₁ : ws₁ = stage₁ G K₀ K₁ (R₀.withPoints.nh + (ℰ).np)) (hA₂ : ws₂ = stage₂ G K₀)
    (hA₃ : ws₃ = stage₃ G K₀ K₁) (qK : Blake2sOracle → ℕ) :
    PlainColumnGuess leaf₀ P' 𝔖 𝔤 𝔪 qK (qK ℓ * ((2 ^ h₁ : ℕ) * (2 ^ (G.pins + G.deep₀ k₀) *
      ((Fintype.card F128 : ℝ≥0∞)⁻¹) ^ 2 ^ (G.lanes₀ - 1)))) :=
  key_plainColumnGuess_chk (chk := PublicCheck.pruned S) R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv
    paths₁ paths₂ ser serO Src Cm M₀ Sat R st₁ st₂ st₃ J₁ J₂ J₃ x w ws₁ ws₂ ws₃ P' hview hrows hC
    leaf₀ hleaf L hh₁ k₀ hk₀ hkw hq hA₁ hA₂ hA₃ qK

end Key

end Recovery

end PQZcash.Hinoki.ZK
