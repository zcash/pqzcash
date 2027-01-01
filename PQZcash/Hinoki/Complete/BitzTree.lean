module

public import PQZcash.Hinoki.Complete.BitzIntegers

@[expose] public section

/-!
# Completeness of the BitZ reduction: the product tree

The BitZ reduction checks its products of leaves with a GKR protocol over a product tree of the
field with `2 ^ 128` elements (`Bitz.tree`, `Bitz.claim`). Each layer reduces a claim about a
table of products to a claim about the table below: rounds that send two masked fields each,
two masked children, a sacrifice that checks a triple of the masks against a second one, and a
challenge that joins the children. This file gives the honest layers as functions of the
challenges and proves that they make the claim of the reduction hold of the committed message.
It is the decoded level: the messages and the challenges are given, and how the transcript
gives the challenges is not here.

* `honestRounds`, `honestLayer`, `honestLayers`: the honest messages, from the leaves, the
  masks and the challenges. A round sends the endpoint and the leading coefficient of the
  polynomial `ProductTree.roundSum` of the two halves of the table below.
* `rounds_complete`, `layer_complete`, `layers_complete`, `tree_complete`: the converses of
  `ProductTree.rounds_sound`, `layer_sound`, `layers_sound` and `tree_sound`, with no
  challenge in a set: for honest messages every step holds.
* `root_honest`: the root that the verifier computes is the extension of the products of the
  lanes' leaves, when those products are what it takes them to be (`ProductTree.Products`,
  which `Complete.products_of_key` gives for the honest integers).
* `claim_complete`: the claim of `Bitz.claim` holds of the committed message
  (`ProductTree.Holds`), through `ProductTree.holds_iff_leaves`.

The masks must have right triples at the end of each layer (`Bitz.TriplesHold`), which an honest
prover puts there. The sacrifice challenge may be anything here; the verifier refuses zero,
which is a stopping state of the honest prover where the transcript gives the challenges.

## What is not proved here

The exchange: that the verifier's `Bitz.exchange` reads the honest layers for the challenges that
its transcript gives, and the stage.
-/

namespace PQZcash.Hinoki.Complete
open PQZcash.Hinoki.Bitz PQZcash.Hinoki.Bitz.ProductTree PQZcash.Fields
open _root_.Polynomial

/-- A polynomial of degree at most 2 is its three coefficients. -/
theorem quadratic_eq (q : F128[X]) (hq : q.natDegree ≤ 2) :
    q = C (q.coeff 2) * X ^ 2 + C (q.coeff 1) * X + C (q.coeff 0) := by
  ext n
  rcases n with _ | _ | _ | n
  · simp
  · simp
  · simp [coeff_X_pow]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

/-- **The endpoint that an honest round sends**, before its mask: the round polynomial's value
at 1 if the coordinate is zero, and at 0 if not. -/
def honestEndpoint (q : F128[X]) (y : F128) : F128 :=
  if y = 0 then q.eval 1 else q.eval 0

/-- **The verifier rebuilds the honest round polynomial** from the claim before the round, the
honest endpoint and the leading coefficient. -/
theorem roundPolynomial_honest (q : F128[X]) (hq : q.natDegree ≤ 2) (y : F128) :
    roundPolynomial ((1 + y) * q.eval 0 + y * q.eval 1) y (honestEndpoint q y) (q.coeff 2) = q := by
  have h2 : (2 : F128) = 0 := CharTwo.two_eq_zero
  conv_rhs => rw [quadratic_eq q hq]
  have e0 : q.eval 0 = q.coeff 0 := by rw [quadratic_eq q hq]; simp
  have e1 : q.eval 1 = q.coeff 2 + q.coeff 1 + q.coeff 0 := by rw [quadratic_eq q hq]; simp
  unfold roundPolynomial honestEndpoint
  split
  · rename_i hy
    subst hy
    have ha : (1 + 0) * eval 0 q + 0 * eval 1 q = q.coeff 0 := by rw [e0]; ring
    have hb : (1 + 0) * eval 0 q + 0 * eval 1 q + eval 1 q + q.coeff 2 = q.coeff 1 := by
      rw [e0, e1]
      linear_combination (q.coeff 0 + q.coeff 2) * h2
    rw [hb, ha]
  · rename_i hy
    have hinv : y * y⁻¹ = 1 := mul_inv_cancel₀ hy
    have hb : ((1 + y) * eval 0 q + y * eval 1 q + eval 0 q) * y⁻¹ + q.coeff 2 = q.coeff 1 := by
      rw [e0, e1]
      linear_combination (q.coeff 2 + q.coeff 1) * hinv
        + (q.coeff 2 + y⁻¹ * q.coeff 0 + y * y⁻¹ * q.coeff 0) * h2
    rw [hb, e0]

/-- **An honest round**, for the round polynomial `q`: its endpoint and its leading
coefficient, each masked by its word, and the challenge. -/
def honestRound (masks : ℕ → F128) (q : F128[X]) (y x : F128) (word : ℕ) : Round :=
  { endpoint := honestEndpoint q y + masks word, high := q.coeff 2 + masks (word + 1),
    challenge := x }

/-- **The claim after an honest round is the round polynomial at the challenge**, when the
claim before is the polynomial's sum with the weights of the coordinate. -/
theorem eval_roundClaim_honest {claim : Affine} {masks : ℕ → F128} {q : F128[X]}
    (hq : q.natDegree ≤ 2) {y : F128} (x : F128) (word : ℕ)
    (hclaim : claim.eval masks = (1 + y) * q.eval 0 + y * q.eval 1) :
    (roundClaim (· * ·) claim y (honestRound masks q y x word) word).eval masks = q.eval x := by
  rw [eval_roundClaim]
  have h1 : honestEndpoint q y + masks word + masks word = honestEndpoint q y := by
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have h2 : q.coeff 2 + masks (word + 1) + masks (word + 1) = q.coeff 2 := by
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  simp only [honestRound]
  rw [h1, h2, hclaim, roundPolynomial_honest q hq y]

/-- **The honest rounds of a layer**, for the two halves of the table below, the coordinates
of the point (the last first) and the challenges: each round's polynomial is `roundSum` of the
two halves with the coordinates of the rounds before bound to their challenges. -/
noncomputable def honestRounds (masks : ℕ → F128) :
    (ℕ → F128) → (ℕ → F128) → List F128 → List F128 → ℕ → List Round
  | left, right, y :: ys, x :: xs, word =>
    honestRound masks (roundSum left right ys) y x word
      :: honestRounds masks (bindTop x ys.length left) (bindTop x ys.length right) ys xs (word + 2)
  | _, _, _, _, _ => []

/-- The honest rounds have the challenges that they are given, a round for each coordinate. -/
theorem honestRounds_challenges (masks : ℕ → F128) :
    ∀ (left right : ℕ → F128) (ys xs : List F128) (word : ℕ), xs.length = ys.length →
      (honestRounds masks left right ys xs word).map (·.challenge) = xs
        ∧ (honestRounds masks left right ys xs word).length = ys.length
  | _, _, [], [], _, _ => ⟨rfl, rfl⟩
  | _, _, [], _ :: _, _, h => by simp at h
  | _, _, _ :: _, [], _, h => by simp at h
  | left, right, y :: ys, x :: xs, word, h => by
    obtain ⟨h1, h2⟩ := honestRounds_challenges masks (bindTop x ys.length left)
      (bindTop x ys.length right) ys xs (word + 2) (by simpa using h)
    simp only [honestRounds, List.map_cons, List.length_cons, h1, h2]
    exact ⟨rfl, trivial⟩

/-- **The rounds of a layer, for an honest prover.** If the claim before the rounds is the
weighted sum of the products of the two halves, the claim after the honest rounds is the product
of the halves' extensions at the challenges. The converse of `ProductTree.rounds_sound`. -/
theorem rounds_complete (masks : ℕ → F128) :
    ∀ (claim : Affine) (left right : ℕ → F128) (ys xs : List F128) (word : ℕ),
      xs.length = ys.length → claim.eval masks = weighted left right ys →
      (roundsClaim claim ys (honestRounds masks left right ys xs word) word).eval masks
        = extension left xs * extension right xs
  | claim, left, right, [], [], word, _, hclaim => by
    show claim.eval masks = _
    rw [hclaim]
    rfl
  | _, _, _, [], _ :: _, _, h, _ => by simp at h
  | _, _, _, _ :: _, [], _, h, _ => by simp at h
  | claim, left, right, y :: ys, x :: xs, word, h, hclaim => by
    have hlen : xs.length = ys.length := by simpa using h
    rw [honestRounds, roundsClaim]
    have hround := eval_roundClaim_honest (natDegree_roundSum_le left right ys) x word
      (claim := claim) (masks := masks) (by
        rw [hclaim, eval_roundSum_zero, eval_roundSum_one, weighted])
    rw [eval_roundSum] at hround
    rw [rounds_complete masks _ _ _ ys xs (word + 2) hlen hround, extension_cons,
      extension_cons, hlen]

/-- **An honest layer**, for the table below, the point, the challenges of the rounds, the
sacrifice challenge and the challenge that joins the children: the honest rounds, the two
children at the challenges masked by the first two words of the end, and the two differences of
the sacrifice. -/
noncomputable def honestLayer (masks : ℕ → F128) (below : ℕ → F128) (ys xs : List F128)
    (tau join : F128) (word start : ℕ) : Layer where
  rounds := honestRounds masks below (fun i => below (i + 2 ^ ys.length)) ys xs word
  left := extension below xs + masks start
  right := extension (fun i => below (i + 2 ^ ys.length)) xs + masks (start + 1)
  tau := tau
  first := masks start + tau * masks (start + 3)
  second := masks (start + 1) + masks (start + 4)
  join := join

/-- **A layer, for an honest prover.** If the claim before the layer is the extension of the
table of products of the table below, and the triples of its end are right, the four forms of
the end are zero and the claim after is the extension of the table below at the layer's point.
The converse of `ProductTree.layer_sound`. -/
theorem layer_complete {masks : ℕ → F128} {claim : Affine} {below : ℕ → F128}
    {ys xs : List F128} (tau join : F128) (word start : ℕ) (hlength : xs.length = ys.length)
    (hclaim : claim.eval masks = extension (fun i => below i * below (i + 2 ^ ys.length)) ys)
    (htriples : TriplesHold masks start) :
    let layer := honestLayer masks below ys xs tau join word start
    (layerChecks (· * ·) (roundsClaim claim ys layer.rounds word) start layer).product.eval masks
        = 0
      ∧ (layerChecks (· * ·) (roundsClaim claim ys layer.rounds word) start layer).first.eval
          masks = 0
      ∧ (layerChecks (· * ·) (roundsClaim claim ys layer.rounds word) start layer).second.eval
          masks = 0
      ∧ (layerChecks (· * ·) (roundsClaim claim ys layer.rounds word) start layer).third.eval
          masks = 0
      ∧ (joinClaim start layer).eval masks = extension below (layerPoint layer) := by
  intro layer
  have h2 : (2 : F128) = 0 := CharTwo.two_eq_zero
  have hw : claim.eval masks = weighted below (fun i => below (i + 2 ^ ys.length)) ys := by
    rw [hclaim]
    exact (weighted_eq_extension fun i _ => rfl).symm
  have hrounds := rounds_complete masks claim below (fun i => below (i + 2 ^ ys.length)) ys xs
    word hlength hw
  obtain ⟨hmap, -⟩ := honestRounds_challenges masks below (fun i => below (i + 2 ^ ys.length))
    ys xs word hlength
  obtain ⟨hc, hc'⟩ := htriples
  set R := roundsClaim claim ys layer.rounds word with hR
  have hReval : R.eval masks = extension below xs
      * extension (fun i => below (i + 2 ^ ys.length)) xs := hrounds
  set L := extension below xs with hL
  set L' := extension (fun i => below (i + 2 ^ ys.length)) xs with hL'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [layerChecks]
    rw [Affine.eval_addScaled, hReval]
    simp only [Affine.eval, layer, honestLayer, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, ← hL, ← hL']
    rw [hc]
    linear_combination (L * masks (start + 1) + L' * masks start
      + masks start * masks (start + 1) + masks start * masks (start + 1) + L * L') * h2
  · simp only [layerChecks, Affine.eval, layer, honestLayer, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, List.toList_toArray]
    linear_combination (masks start + tau * masks (start + 3)) * h2
  · simp only [layerChecks, Affine.eval, layer, honestLayer, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, List.toList_toArray]
    linear_combination (masks (start + 1) + masks (start + 4)) * h2
  · simp only [layerChecks, Affine.eval, layer, honestLayer, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, List.toList_toArray]
    rw [hc, hc']
    linear_combination (masks start * masks (start + 4)
      + tau * masks (start + 3) * masks (start + 1)
      + 2 * tau * masks (start + 3) * masks (start + 4) + masks start * masks (start + 1)) * h2
  · rw [eval_joinClaim]
    simp only [layerPoint, layer, honestLayer, hmap]
    rw [extension, hlength]
    linear_combination ((1 + join) * masks start + join * masks (start + 1)) * h2

/-- **The challenges of a layer of the product tree**: those of its rounds, the sacrifice's,
and the one that joins the children. -/
structure LayerChallenges where
  /-- The challenges of the layer's rounds. -/
  rounds : List F128
  /-- The challenge of the sacrifice. -/
  tau : F128
  /-- The challenge that joins the children. -/
  join : F128

/-- **The honest layers of the product tree**, for the masks, the leaves, the root point and the
challenges of each layer. -/
noncomputable def honestLayers (masks leaves : ℕ → F128) :
    List F128 → ℕ → ℕ → List LayerChallenges → List Layer
  | _, _, _, [] => []
  | ys, word, start, { rounds := xs, tau := tau, join := join } :: rest =>
    honestLayer masks (subtree leaves rest.length (ys.length + 1)) ys xs tau join word start
      :: honestLayers masks leaves (join :: xs) (word + 2 * xs.length) (start + 6) rest

/-- The challenges of the layers have a challenge for each coordinate of each layer's point:
the first layer `n` of them, and each next one one more. -/
def ChallengesShaped : ℕ → List LayerChallenges → Prop
  | _, [] => True
  | n, c :: rest => c.rounds.length = n ∧ ChallengesShaped (n + 1) rest

/-- The point after an honest layer is its join and its challenges. -/
theorem layerPoint_honestLayer (masks below : ℕ → F128) {ys xs : List F128} (tau join : F128)
    (word start : ℕ) (h : xs.length = ys.length) :
    layerPoint (honestLayer masks below ys xs tau join word start) = join :: xs := by
  rw [layerPoint]
  simp only [honestLayer, (honestRounds_challenges masks below _ ys xs word h).1]

/-- Honest layers have a round for each coordinate of their point. -/
theorem shaped_honestLayers (masks leaves : ℕ → F128) :
    ∀ (challenges : List LayerChallenges) (ys : List F128) (word start : ℕ),
      ChallengesShaped ys.length challenges →
      Shaped ys.length (honestLayers masks leaves ys word start challenges)
  | [], _, _, _, _ => trivial
  | { rounds := xs, tau := tau, join := join } :: rest, ys, word, start, ⟨hxs, hrest⟩ => by
    refine ⟨?_, ?_⟩
    · exact (honestRounds_challenges masks _ _ ys xs word hxs).2
    · have := shaped_honestLayers masks leaves rest (join :: xs) (word + 2 * xs.length)
        (start + 6) (by simpa [hxs] using hrest)
      simpa [hxs] using this

/-- **The layers, for an honest prover.** From a claim that is the extension of the nodes of
the product tree at the point, the honest layers end with the extension of the leaves at the
last point, and every form that they say is zero is zero. The converse of
`ProductTree.layers_sound`. -/
theorem layers_complete (masks leaves : ℕ → F128) :
    ∀ (challenges : List LayerChallenges) (claim : Affine) (ys : List F128)
      (word start : ℕ),
      ChallengesShaped ys.length challenges →
      claim.eval masks = extension (subtree leaves challenges.length ys.length) ys →
      (∀ k < challenges.length, TriplesHold masks (start + 6 * k)) →
      (lastClaim claim start (honestLayers masks leaves ys word start challenges)).eval masks
          = extension leaves (lastPoint ys (honestLayers masks leaves ys word start challenges))
        ∧ ∀ check ∈ layersChecks claim ys word start
            (honestLayers masks leaves ys word start challenges), check.eval masks = 0
  | [], claim, ys, word, start, _, hclaim, _ => by
    refine ⟨?_, fun check h => by simp [honestLayers, layersChecks] at h⟩
    rw [honestLayers, lastClaim, lastPoint, hclaim]
    rfl
  | { rounds := xs, tau := tau, join := join } :: rest, claim, ys, word, start, ⟨hxs, hrest⟩,
      hclaim, htriples => by
    have hlayer := layer_complete (masks := masks) (claim := claim)
      (below := subtree leaves rest.length (ys.length + 1)) tau join word start hxs
      (by rw [hclaim]; rfl) (by simpa using htriples 0 (by simp))
    obtain ⟨hp, hf, hs, ht, hjoin⟩ := hlayer
    have hpoint := layerPoint_honestLayer masks (subtree leaves rest.length (ys.length + 1)) tau
      join word start hxs
    have hrl : (honestLayer masks (subtree leaves rest.length (ys.length + 1)) ys xs tau join word
        start).rounds.length = xs.length := by
      show (honestRounds masks _ _ ys xs word).length = xs.length
      rw [(honestRounds_challenges masks _ _ ys xs word hxs).2, hxs]
    have ih := layers_complete masks leaves rest
      (joinClaim start (honestLayer masks (subtree leaves rest.length (ys.length + 1)) ys xs tau
        join word start)) (join :: xs) (word + 2 * xs.length) (start + 6)
      (by simpa [hxs] using hrest)
      (by rw [hjoin, hpoint]; simp [hxs])
      (fun k hk => by
        have := htriples (k + 1) (by simp; omega)
        rwa [show start + 6 * (k + 1) = start + 6 + 6 * k by ring] at this)
    obtain ⟨hlast, hchecks⟩ := ih
    refine ⟨?_, ?_⟩
    · rw [honestLayers, lastClaim, lastPoint, hpoint]
      exact hlast
    · intro check hmem
      rw [honestLayers, layersChecks, hpoint, hrl] at hmem
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | hmem
      · exact hp
      · exact hf
      · exact hs
      · exact ht
      · exact hchecks check hmem

/-- **The product tree, for an honest prover** (`Bitz.tree`): if the root is the extension of
the products of the lanes' leaves at the root point, the tree of the honest layers leaves a
value, with the masks, that is the extension of the leaves at its point. The converse of
`ProductTree.tree_sound`. -/
theorem tree_complete (grid : Grid) (root : F128) (m : Messages) (masks leaves : ℕ → F128)
    (challenges : List LayerChallenges)
    (hpoint : m.point.length = grid.logColumns + 2)
    (hchallenges : ChallengesShaped (grid.logColumns + 2) challenges) (hne : challenges ≠ [])
    (hlayers : m.layers = honestLayers (clip (maskWords grid) masks) leaves m.point.reverse 0
      (2 * (layerRounds grid).sum) challenges)
    (hroot : root
      = extension (subtree leaves challenges.length (grid.logColumns + 2)) m.point.reverse)
    (htriples : ∀ k < challenges.length,
      TriplesHold (clip (maskWords grid) masks) (2 * (layerRounds grid).sum + 6 * k)) :
    (tree (· * ·) grid root m).target
        + ∑ word ∈ Finset.range (maskWords grid),
          (tree (· * ·) grid root m).maskWeights.getD word 0 * masks word
      = extension leaves (treePoint grid (tree (· * ·) grid root m)) := by
  have hrevlen : m.point.reverse.length = grid.logColumns + 2 := by rw [List.length_reverse, hpoint]
  have hshaped : Shaped (grid.logColumns + 2) m.layers := by
    rw [hlayers, ← hrevlen]
    exact shaped_honestLayers _ leaves challenges _ _ _ (by rwa [hrevlen])
  have hlne : m.layers ≠ [] := by
    rw [hlayers]
    cases challenges with
    | nil => exact absurd rfl hne
    | cons c rest => cases c; simp [honestLayers]
  obtain ⟨hlast, hrev, hchecks⟩ := layersState_spec grid root m hpoint hshaped hlne
  have htree : treePoint grid (tree (· * ·) grid root m) = lastPoint m.point.reverse m.layers := by
    rw [treePoint, tree_eq]
    exact hrev
  rw [(tree_value grid root m masks).2, htree, hlast, hchecks]
  obtain ⟨hl, hc⟩ := layers_complete (clip (maskWords grid) masks) leaves challenges
    { announced := root, terms := #[] } m.point.reverse 0 (2 * (layerRounds grid).sum)
    (by rwa [hrevlen]) (by rw [hrevlen, ← hroot]; simp [Affine.eval]) htriples
  rw [hlayers, hl, batchSum_zeros]
  · ring
  · intro v hv
    obtain ⟨check, hcheck, rfl⟩ := List.mem_map.mp hv
    exact hc check hcheck

/-- The extension at a point depends only on the entries of the cube. -/
theorem extension_congr {t u : ℕ → F128} :
    ∀ ys : List F128, (∀ i < 2 ^ ys.length, t i = u i) → extension t ys = extension u ys
  | [], h => h 0 (by simp)
  | y :: ys, h => by
    rw [extension, extension,
      extension_congr ys fun i hi => h i (by rw [List.length_cons, pow_succ]; omega),
      extension_congr (t := fun i => t (i + 2 ^ ys.length))
        (u := fun i => u (i + 2 ^ ys.length)) ys
        fun i hi => h _ (by rw [List.length_cons, pow_succ]; omega)]

/-- The leaves of a lane of the folds' block that no fold is over are all 1. -/
theorem prod_leafTable_other (p : Powers) (layout : BitzLayout) (x : Inputs) (m : Messages)
    (bit : ℕ → Bool) {lane : ℕ} (hlane : lane < 2 * layout.grid.columns)
    (hcolumn : ¬ lane % layout.grid.columns < layout.activeColumns) (n : ℕ) :
    ∏ k ∈ Finset.range n, leafTable p layout x m bit (lane + 4 * layout.grid.columns * k) = 1 := by
  refine Finset.prod_eq_one fun k _ => ?_
  have hpos : 0 < 4 * layout.grid.columns := by
    have : 0 < layout.grid.columns := Nat.pos_of_ne_zero (by simp [Grid.columns])
    omega
  obtain ⟨hmod, hdiv⟩ := lane_add_mul (show lane < 4 * layout.grid.columns by omega) k
  unfold leafTable
  simp only [hmod, hdiv, hlane, ↓reduceIte, hcolumn]
  split
  · simp [witnessLeaf, hcolumn]
  · rfl

/-- **The root is the extension of the lanes' products** when the products of the leaves are
what the verifier takes them to be (`ProductTree.Products`). The converse of the first step of
`ProductTree.products_of_tree`. -/
theorem root_honest (layout : BitzLayout) (x : Inputs) (m : Messages) (bit : ℕ → Bool)
    (hproducts : Products (Powers.new (· * ·)) layout x m bit)
    (hfits : Fits (Powers.new (· * ·)) layout x m)
    (hpoint : m.point.length = layout.grid.logColumns + 2) :
    root (· * ·) (Powers.new (· * ·)) layout m
      = extension (subtree (leafTable (Powers.new (· * ·)) layout x m bit)
          (layout.grid.logRows + 1) (layout.grid.logColumns + 2)) m.point.reverse := by
  set p := Powers.new (· * ·)
  rw [root_eq]
  have hlanes : 2 ^ (layout.grid.logColumns + 2) = 4 * layout.grid.columns := by
    rw [Grid.columns, pow_add]
    omega
  have hrows : 2 ^ (layout.grid.logRows + 1) = 2 * layout.grid.rows := by
    rw [Grid.rows, pow_succ]
    omega
  have hcpos : 0 < layout.grid.columns := Nat.pos_of_ne_zero (by simp [Grid.columns])
  refine (extension_congr _ fun lane hlt => ?_).symm
  rw [List.length_reverse, hpoint, hlanes] at hlt
  rw [subtree_eq_prod, hlanes, hrows]
  by_cases hblock : lane < 2 * layout.grid.columns
  · have hfold : lane / layout.grid.columns < 2 := by
      rw [Nat.div_lt_iff_lt_mul hcpos]; omega
    have hsplit : lane / layout.grid.columns * layout.grid.columns + lane % layout.grid.columns
        = lane := Nat.div_add_mod' lane _
    by_cases hcolumn : lane % layout.grid.columns < layout.activeColumns
    · have hprod := prod_leafTable_fold p layout x m bit hfold hcolumn hfits.active hfits.foldBits
      rw [hsplit] at hprod
      rw [hprod]
      have hval := laneValue_fold p layout m hfold hcolumn hfits.active
      rw [hsplit] at hval
      rw [hval]
      have hindex : lane / layout.grid.columns * layout.activeColumns + lane % layout.grid.columns
          < m.folds.length := by
        rw [hfits.folds]
        have := Nat.mul_le_mul_right layout.activeColumns (Nat.le_of_lt_succ hfold)
        omega
      have h := hproducts.folds _ hindex
      have hmod : (lane / layout.grid.columns * layout.activeColumns
          + lane % layout.grid.columns) % layout.activeColumns = lane % layout.grid.columns := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hcolumn]
      have hdiv : (lane / layout.grid.columns * layout.activeColumns
          + lane % layout.grid.columns) / layout.activeColumns = lane / layout.grid.columns := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hcolumn,
          Nat.zero_add]
      rw [prod_witnessFactors p layout x bit (by rw [hmod]; exact hcolumn), hmod, hdiv] at h
      exact h
    · rw [prod_leafTable_other p layout x m bit hblock hcolumn]
      have : ¬ (lane / layout.grid.columns < 2
          ∧ lane % layout.grid.columns < layout.activeColumns) := fun h => hcolumn h.2
      rw [laneValue]
      split
      · contradiction
      · rfl
  · obtain ⟨index, rfl⟩ : ∃ index, lane = 2 * layout.grid.columns + index :=
      ⟨lane - 2 * layout.grid.columns, by omega⟩
    have hindex : index < 2 * layout.grid.columns := by omega
    by_cases hin : index < (congruences p layout x m).size
    · have hget : (congruences p layout x m).getD index #[]
          = (congruences p layout x m)[index] := by
        simp only [Array.getD, hin, ↓reduceDIte]
        rfl
      have hmem : (congruences p layout x m)[index] ∈ congruences p layout x m :=
        Array.getElem_mem hin
      rw [prod_leafTable_congruence p layout x m bit hindex
        (by rw [hget]; exact hfits.leaves _ hmem), laneValue_congruence, hget]
      exact hproducts.congruences _ hmem
    · have hget : (congruences p layout x m).getD index #[] = #[] := by
        simp only [Array.getD, hin, ↓reduceDIte]
      rw [prod_leafTable_congruence p layout x m bit hindex (by rw [hget]; simp),
        laneValue_congruence, hget]
      rfl

/-- There is an honest layer for each layer's challenges. -/
theorem length_honestLayers (masks leaves : ℕ → F128) :
    ∀ (challenges : List LayerChallenges) (ys : List F128) (word start : ℕ),
      (honestLayers masks leaves ys word start challenges).length = challenges.length
  | [], _, _, _ => rfl
  | { rounds := xs, tau := tau, join := join } :: rest, ys, word, start => by
    rw [honestLayers, List.length_cons, length_honestLayers masks leaves rest, List.length_cons]

/-- **The claim of the BitZ reduction holds of the message, for honest layers.** For messages
with the shape of an accepted exchange, a layout that the tree fits, products of the leaves that
are what the verifier takes them to be, honest layers for any challenges and right triples in
the masks, the claim that `Bitz.claim` leaves holds of the committed message
(`ProductTree.Holds`, through `ProductTree.holds_iff_leaves`). -/
theorem claim_complete (layout : BitzLayout) (x : Inputs) (m : Messages) (bit : ℕ → Bool)
    (masks : ℕ → F128) (challenges : List LayerChallenges)
    (hshape : Shape layout.grid m) (hfits : Fits (Powers.new (· * ·)) layout x m)
    (hproducts : Products (Powers.new (· * ·)) layout x m bit)
    (hchallenges : ChallengesShaped (layout.grid.logColumns + 2) challenges)
    (hlayers : m.layers = honestLayers (clip (maskWords layout.grid) masks)
      (leafTable (Powers.new (· * ·)) layout x m bit) m.point.reverse 0
      (2 * (layerRounds layout.grid).sum) challenges)
    (htriples : ∀ k < challenges.length, TriplesHold (clip (maskWords layout.grid) masks)
      (2 * (layerRounds layout.grid).sum + 6 * k)) :
    Holds (claim (· * ·) (Powers.new (· * ·)) layout x m) layout.grid.rows
      (layout.endWord * 128) bit masks := by
  have hlen : challenges.length = layout.grid.logRows + 1 := by
    have := hshape.length_layers
    rwa [hlayers, length_honestLayers] at this
  refine (holds_iff_leaves bit masks hshape hfits).mpr ?_
  refine tree_complete layout.grid _ m masks _ challenges hshape.point hchallenges ?_ hlayers ?_
    htriples
  · intro h
    rw [h] at hlen
    simp at hlen
  · rw [hlen]
    exact root_honest layout x m bit hproducts hfits hshape.point

end PQZcash.Hinoki.Complete
