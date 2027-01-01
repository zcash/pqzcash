module

public import PQZcash.Hinoki.Soundness.ProductTree.Extension
public import PQZcash.Hinoki.Soundness.ProductTree.Round

@[expose] public section

/-!
# The product tree: its layers, one after the other

A layer of the product tree takes a claim about a table at a point, and leaves a claim about
the table of the layer below at a point of one coordinate more: an entry of the table above is
the product of two entries of the table below, which are `2 ^ n` places apart for a table above
of `2 ^ n` entries. A point is a list with its last coordinate first, as in
`PQZcash/Hinoki/Soundness/ProductTree/Extension.lean`.

* `layer_sound`: if the claim that a layer leaves is the extension of the table below at the
  layer's point, and the four forms of the layer's end are zero, then the claim that the layer
  took is the extension of the table above at the point before, or a challenge of the layer is
  in its set (`layerSets`): the challenge of a round, the sacrifice challenge, or the challenge
  that joins the two children.
* `layers_sound`: the same for the layers one after the other, by induction over them. The
  table below the last layer is a table of leaves, and the table above a layer is the table of
  the nodes of the product tree over those leaves (`subtree`).

The challenges of the layers are listed with their sets in the order of the transcript
(`layersSets`), and each set has at most two elements (`ncard_roundBad_le`, `ncard_joinBad_le`,
`RingSwitch.Gates.card_sacrificeSet_le`). The set of a challenge is of the masks, of the
leaves, of what the prover sent before the challenge, and of the challenges before it.
-/

namespace PQZcash.Hinoki.Bitz.ProductTree

open _root_.Polynomial PQZcash.Fields

/-! ## Challenges with their sets -/

/-- **A challenge is in its set**, for a list of challenges, each with its set. -/
def Hit (sets : List (F128 × Set F128)) : Prop := ∃ pair ∈ sets, pair.1 ∈ pair.2

/-- A challenge of two lists is in its set exactly if one of either list is. -/
theorem hit_append {a b : List (F128 × Set F128)} : Hit (a ++ b) ↔ Hit a ∨ Hit b := by
  unfold Hit
  constructor
  · rintro ⟨pair, hmem, hin⟩
    rcases List.mem_append.mp hmem with h | h
    · exact Or.inl ⟨pair, h, hin⟩
    · exact Or.inr ⟨pair, h, hin⟩
  · rintro (⟨pair, hmem, hin⟩ | ⟨pair, hmem, hin⟩)
    · exact ⟨pair, List.mem_append_left _ hmem, hin⟩
    · exact ⟨pair, List.mem_append_right _ hmem, hin⟩

/-- A challenge of a list is in its set exactly if the first is, or one of the others. -/
theorem hit_cons {pair : F128 × Set F128} {sets : List (F128 × Set F128)} :
    Hit (pair :: sets) ↔ pair.1 ∈ pair.2 ∨ Hit sets := by
  unfold Hit
  simp

/-! ## The rounds of a layer -/

/-- **The claim after the rounds of a layer**, for the claim before them and the coordinates of
the point, the last one first: a round for each coordinate, the first of which has its two
masked fields at the words `word` and `word + 1` of the masks. -/
def roundsClaim : Affine → List F128 → List Round → ℕ → Affine
  | claim, y :: ys, head :: rounds, word =>
    roundsClaim (roundClaim (· * ·) claim y head word) ys rounds (word + 2)
  | claim, _, _, _ => claim

/-- **The challenges of the rounds of a layer, each with its set**, for two tables whose
products, entry by entry, are the table that the claim before the rounds is about. The set of a
round is for the polynomial of the round (`roundSum`) for the two tables with the coordinates of
the rounds before it bound to their challenges. -/
def roundSets (masks : ℕ → F128) :
    Affine → (ℕ → F128) → (ℕ → F128) → List F128 → List Round → ℕ → List (F128 × Set F128)
  | claim, left, right, y :: ys, head :: rounds, word =>
    (head.challenge, roundBad (claim.eval masks) y (head.endpoint + masks word)
        (head.high + masks (word + 1)) (roundSum left right ys))
      :: roundSets masks (roundClaim (· * ·) claim y head word)
        (bindTop head.challenge ys.length left) (bindTop head.challenge ys.length right)
        ys rounds (word + 2)
  | _, _, _, _, _, _ => []

/-- **The rounds of a layer.** Let the claim after the rounds be the product of the extensions
of two tables at the challenges of the rounds. Then *either* the claim before the rounds is the
weighted sum of the products of the two tables at the point, *or* the challenge of a round is in
its set. -/
theorem rounds_sound (masks : ℕ → F128) :
    ∀ (claim : Affine) (left right : ℕ → F128) (ys : List F128) (rounds : List Round) (word : ℕ),
      rounds.length = ys.length →
      (roundsClaim claim ys rounds word).eval masks
        = extension left (rounds.map (·.challenge)) * extension right (rounds.map (·.challenge)) →
      claim.eval masks = weighted left right ys
        ∨ Hit (roundSets masks claim left right ys rounds word)
  | claim, left, right, [], [], word, _, hafter => Or.inl hafter
  | _, _, _, [], _ :: _, _, h, _ => by simp at h
  | _, _, _, _ :: _, [], _, h, _ => by simp at h
  | claim, left, right, y :: ys, head :: rounds, word, hlength, hafter => by
    have hrest : rounds.length = ys.length := by simpa using hlength
    have hmap : (rounds.map (·.challenge)).length = ys.length := by rw [List.length_map, hrest]
    rw [roundsClaim, List.map_cons, extension_cons, extension_cons, hmap] at hafter
    rw [roundSets, hit_cons]
    rcases rounds_sound masks _ _ _ ys rounds _ hrest hafter with hround | hhit
    · rw [← eval_roundSum] at hround
      rcases round_sound hround with hbefore | hbad
      · left
        rw [hbefore, eval_roundSum_zero, eval_roundSum_one, weighted]
      · exact Or.inr (Or.inl hbad)
    · exact Or.inr (Or.inr hhit)

/-! ## A layer -/

/-- **The challenges of a layer, each with its set**, in the order of the transcript, for the
table `below` of the layer below: the challenges of the rounds, the sacrifice challenge, and the
challenge that joins the two children. The two children have to be the extensions, at the
challenges of the rounds, of the two halves of the table below. -/
def layerSets (masks : ℕ → F128) (claim : Affine) (ys : List F128) (layer : Layer)
    (word start : ℕ) (below : ℕ → F128) : List (F128 × Set F128) :=
  roundSets masks claim below (fun i => below (i + 2 ^ ys.length)) ys layer.rounds word
    ++ [(layer.tau, (RingSwitch.Gates.sacrificeSet masks start : Set F128)),
      (layer.join, joinBad (layer.left + masks start) (layer.right + masks (start + 1))
        (extension below (layer.rounds.map (·.challenge)))
        (extension (fun i => below (i + 2 ^ ys.length)) (layer.rounds.map (·.challenge))))]

/-- **A layer.** Let the claim that a layer leaves be the extension of the table below at the
layer's point, and let the four forms of the layer's end be zero. Then *either* the claim that
the layer took is the extension, at the point before, of the table of the products of the
entries of the table below that are `2 ^ n` places apart, *or* a challenge of the layer is in
its set. -/
theorem layer_sound {masks : ℕ → F128} {claim : Affine} {ys : List F128} {layer : Layer}
    {word start : ℕ} {below : ℕ → F128} (hlength : layer.rounds.length = ys.length)
    (hbelow : (joinClaim start layer).eval masks
      = extension below (layer.join :: layer.rounds.map (·.challenge)))
    (hproduct : (layerChecks (· * ·) (roundsClaim claim ys layer.rounds word) start
      layer).product.eval masks = 0)
    (hfirst : (layerChecks (· * ·) (roundsClaim claim ys layer.rounds word) start
      layer).first.eval masks = 0)
    (hsecond : (layerChecks (· * ·) (roundsClaim claim ys layer.rounds word) start
      layer).second.eval masks = 0)
    (hthird : (layerChecks (· * ·) (roundsClaim claim ys layer.rounds word) start
      layer).third.eval masks = 0) :
    claim.eval masks = extension (fun i => below i * below (i + 2 ^ ys.length)) ys
      ∨ Hit (layerSets masks claim ys layer word start below) := by
  have hmap : (layer.rounds.map (·.challenge)).length = ys.length := by
    rw [List.length_map, hlength]
  rw [extension, hmap] at hbelow
  unfold layerSets
  rw [hit_append, hit_cons, hit_cons]
  rcases children_of_join hbelow with ⟨hleft, hright⟩ | hjoin
  · rcases RingSwitch.Gates.claim_of_layerChecks hproduct hfirst hsecond hthird with hclaim | htau
    · rw [hleft, hright] at hclaim
      rcases rounds_sound masks claim below (fun i => below (i + 2 ^ ys.length)) ys layer.rounds
        word hlength hclaim with hbefore | hhit
      · exact Or.inl (hbefore.trans (weighted_eq_extension fun i _ => rfl))
      · exact Or.inr (Or.inl hhit)
    · exact Or.inr (Or.inr (Or.inl (Finset.mem_coe.mpr htau)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hjoin)))

/-! ## The layers -/

/-- Whether each layer of a list has a round for each coordinate of its point: the first has
`n` rounds, and each next one a round more. -/
def Shaped : ℕ → List Layer → Prop
  | _, [] => True
  | n, layer :: layers => layer.rounds.length = n ∧ Shaped (n + 1) layers

/-- The point after a layer: the challenge that joined its two children, and then the
challenges of its rounds. It is a point with its last coordinate first. -/
def layerPoint (layer : Layer) : List F128 := layer.join :: layer.rounds.map (·.challenge)

/-- The claim after the layers, for the claim before them: the two children of the last layer,
joined. The end of the first layer has its masks at the six words from `start` on, and each next
one at the six words after. -/
def lastClaim : Affine → ℕ → List Layer → Affine
  | claim, _, [] => claim
  | _, start, layer :: layers => lastClaim (joinClaim start layer) (start + 6) layers

/-- The point after the layers, for the point before them: that of the last layer. -/
def lastPoint : List F128 → List Layer → List F128
  | ys, [] => ys
  | _, layer :: layers => lastPoint (layerPoint layer) layers

/-- **The forms that the layers say are zero**, four for each layer, for the claim and the point
before the layers. The rounds of the first layer have their masks from the word `word` on, and
its end has them at the six words from `start` on. -/
def layersChecks : Affine → List F128 → ℕ → ℕ → List Layer → List Affine
  | _, _, _, _, [] => []
  | claim, ys, word, start, layer :: layers =>
    (layerChecks (· * ·) (roundsClaim claim ys layer.rounds word) start layer).product
      :: (layerChecks (· * ·) (roundsClaim claim ys layer.rounds word) start layer).first
      :: (layerChecks (· * ·) (roundsClaim claim ys layer.rounds word) start layer).second
      :: (layerChecks (· * ·) (roundsClaim claim ys layer.rounds word) start layer).third
      :: layersChecks (joinClaim start layer) (layerPoint layer)
        (word + 2 * layer.rounds.length) (start + 6) layers

/-- There are four forms for each layer. -/
theorem length_layersChecks :
    ∀ (claim : Affine) (ys : List F128) (word start : ℕ) (layers : List Layer),
      (layersChecks claim ys word start layers).length = 4 * layers.length
  | _, _, _, _, [] => rfl
  | claim, ys, word, start, layer :: layers => by
    rw [layersChecks, List.length_cons, List.length_cons, List.length_cons, List.length_cons,
      length_layersChecks, List.length_cons]
    ring

/-- **The challenges of the layers, each with its set**, in the order of the transcript, for a
table of leaves. The table below a layer is that of the nodes of the product tree over the
leaves, with as many layers below them as there are layers after this one. -/
def layersSets (masks : ℕ → F128) (leaves : ℕ → F128) :
    Affine → List F128 → ℕ → ℕ → List Layer → List (F128 × Set F128)
  | _, _, _, _, [] => []
  | claim, ys, word, start, layer :: layers =>
    layerSets masks claim ys layer word start (subtree leaves layers.length (ys.length + 1))
      ++ layersSets masks leaves (joinClaim start layer) (layerPoint layer)
        (word + 2 * layer.rounds.length) (start + 6) layers

/-- **The layers of the product tree.** Let the claim after the layers be the extension of a
table of leaves at the point after them, and let every form that the layers say is zero be zero.
Then *either* the claim before the layers is the extension, at the point before them, of the
table of the nodes of the product tree over the leaves, *or* a challenge of a layer is in its
set. -/
theorem layers_sound (masks : ℕ → F128) (leaves : ℕ → F128) :
    ∀ (layers : List Layer) (claim : Affine) (ys : List F128) (word start : ℕ),
      Shaped ys.length layers →
      (lastClaim claim start layers).eval masks = extension leaves (lastPoint ys layers) →
      (∀ check ∈ layersChecks claim ys word start layers, check.eval masks = 0) →
      claim.eval masks = extension (subtree leaves layers.length ys.length) ys
        ∨ Hit (layersSets masks leaves claim ys word start layers)
  | [], claim, ys, word, start, _, hlast, _ => Or.inl hlast
  | layer :: layers, claim, ys, word, start, hshaped, hlast, hchecks => by
    have hrest : Shaped (layerPoint layer).length layers := by
      simpa [layerPoint, hshaped.1] using hshaped.2
    have hpoint : (layerPoint layer).length = ys.length + 1 := by
      simp [layerPoint, hshaped.1]
    rw [layersSets, hit_append]
    rw [layersChecks] at hchecks
    have hproduct := hchecks _ List.mem_cons_self
    have hfirst := hchecks _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hsecond := hchecks _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hthird := hchecks _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)))
    rcases layers_sound masks leaves layers (joinClaim start layer) (layerPoint layer)
        (word + 2 * layer.rounds.length) (start + 6) hrest hlast
        (fun check hmem => hchecks check (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem))))) with hbelow | hhit
    · rw [hpoint] at hbelow
      rcases layer_sound hshaped.1 hbelow hproduct hfirst hsecond hthird with hclaim | hhit
      · exact Or.inl hclaim
      · exact Or.inr (Or.inl hhit)
    · exact Or.inr (Or.inr hhit)

end PQZcash.Hinoki.Bitz.ProductTree
