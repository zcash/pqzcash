module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.Bitz.Data

@[expose] public section

/-!
# The data of a state of the product tree, read back from its history

The sets of the product tree's challenges are written by the data that give the state
(`TreeData`, `dataSet`): there are data of a shape whose history is the state's, and the
challenge is in the set of those data. Data of one shape are fixed by the history
(`TreeData.eq_of_history`). This file reads them back, so that the sets can be tested.

* `treeData? points counts rounds tail h` cuts the history `h` from its end: the nonce of the
  challenge, `tail` steps, the rounds of its layer, the layers before, the samples and the nonce
  of the root point, and what is left is the history at the start of the tree. It returns the
  data only if they have the shape and give `h` back.
* `treeData?_eq_some_iff`: it returns `d` exactly if `d` has the shape and its history is `h`.
* `dataSetTest`: the test of a set `dataSet shape S s`, for a shape that is a `Shaped` and a
  property with a test, and a set `S d` with a test. `dataSetTest_iff` is its lemma.

Everything here is a plain function over lists of entries.
-/

namespace PQZcash.Hinoki.Composition.BitzTie

open PQZcash.Fields

/-! ## Reading pieces from the front of a list of entries -/

/-- The bytes of `k` samples at the front of the entries, and the entries after them. -/
def takeSampled : ℕ → List Transcript.Entry → Option (List (List UInt8) × List Transcript.Entry)
  | 0, rest => some ([], rest)
  | k + 1, .sampled bytes :: rest => (takeSampled k rest).map fun p => (bytes :: p.1, p.2)
  | _ + 1, _ => none

/-- `takeSampled` reads back samples that are at the front. -/
theorem takeSampled_map : ∀ (bytes : List (List UInt8)) (rest : List Transcript.Entry),
    takeSampled bytes.length (bytes.map .sampled ++ rest) = some (bytes, rest)
  | [], _ => rfl
  | b :: bytes, rest => by
    simp only [List.length_cons, List.map_cons, List.cons_append, takeSampled,
      takeSampled_map bytes rest, Option.map_some]

/-- The round at the front of the entries, and the entries after it. -/
def parseRound : List Transcript.Entry → Option (RawRound × List Transcript.Entry)
  | .absorbed e :: .absorbed g :: .absorbed n :: .sampled c :: rest => some (⟨e, g, n, c⟩, rest)
  | _ => none

/-- `parseRound` reads back a round that is at the front. -/
theorem parseRound_entries (r : RawRound) (rest : List Transcript.Entry) :
    parseRound (r.entries ++ rest) = some (r, rest) := rfl

/-- The `k` rounds at the front of the entries, and the entries after them. -/
def parseRounds : ℕ → List Transcript.Entry → Option (List RawRound × List Transcript.Entry)
  | 0, rest => some ([], rest)
  | k + 1, h =>
    match parseRound h with
    | some (r, h') => (parseRounds k h').map fun p => (r :: p.1, p.2)
    | none => none

/-- `parseRounds` reads back rounds that are at the front. -/
theorem parseRounds_entries : ∀ (rs : List RawRound) (rest : List Transcript.Entry),
    parseRounds rs.length (rs.flatMap RawRound.entries ++ rest) = some (rs, rest)
  | [], _ => rfl
  | r :: rs, rest => by
    rw [List.length_cons, List.flatMap_cons, List.append_assoc, parseRounds,
      parseRound_entries]
    simp only [parseRounds_entries rs rest, Option.map_some]

/-- The layer with `count` rounds at the front of the entries, and the entries after it. -/
def parseLayer (count : ℕ) (h : List Transcript.Entry) :
    Option (RawLayer × List Transcript.Entry) :=
  match parseRounds count h with
  | some (rs, .absorbed a :: .absorbed b :: .absorbed c :: .sampled d :: .absorbed e
      :: .absorbed f :: .absorbed g :: .sampled i :: rest) => some (⟨rs, a, b, c, d, e, f, g, i⟩, rest)
  | _ => none

/-- `parseLayer` reads back a layer that is at the front. -/
theorem parseLayer_entries (l : RawLayer) (rest : List Transcript.Entry) :
    parseLayer l.rounds.length (l.entries ++ rest) = some (l, rest) := by
  rw [parseLayer, RawLayer.entries, List.append_assoc, parseRounds_entries]
  rfl

/-- The layers with the numbers of rounds `counts` at the front of the entries, and the entries
after them. -/
def parseLayers : List ℕ → List Transcript.Entry → Option (List RawLayer × List Transcript.Entry)
  | [], rest => some ([], rest)
  | count :: counts, h =>
    match parseLayer count h with
    | some (l, h') => (parseLayers counts h').map fun p => (l :: p.1, p.2)
    | none => none

/-- `parseLayers` reads back layers that are at the front. -/
theorem parseLayers_entries : ∀ (ls : List RawLayer) (rest : List Transcript.Entry),
    parseLayers (ls.map (·.rounds.length)) (ls.flatMap RawLayer.entries ++ rest)
      = some (ls, rest)
  | [], _ => rfl
  | l :: ls, rest => by
    rw [List.map_cons, List.flatMap_cons, List.append_assoc, parseLayers, parseLayer_entries]
    simp only [parseLayers_entries ls rest, Option.map_some]

/-! ## The data of a history -/

/-- The number of entries that data of a shape add after the history at the start of the tree:
the nonce and the samples of the root point, the layers, the rounds, the steps after them and
the nonce of the challenge. -/
def treeLength (points : ℕ) (counts : List ℕ) (rounds tail : ℕ) : ℕ :=
  points + 4 * counts.sum + 8 * counts.length + 4 * rounds + tail + 2

/-- The data that the end of a history spells for a shape, if it has the entries for them. -/
def treeCandidate (points : ℕ) (counts : List ℕ) (rounds tail : ℕ)
    (h : List Transcript.Entry) : Option TreeData :=
  if treeLength points counts rounds tail ≤ h.length then
    match h.drop (h.length - treeLength points counts rounds tail) with
    | .absorbed pointNonce :: rest =>
      match takeSampled points rest with
      | some (point, rest) =>
        match parseLayers counts rest with
        | some (layers, rest) =>
          match parseRounds rounds rest with
          | some (rs, rest) =>
            match rest.drop tail with
            | [.absorbed nonce] =>
              some ⟨h.take (h.length - treeLength points counts rounds tail), pointNonce, point,
                layers, rs, rest.take tail, nonce⟩
            | _ => none
          | none => none
        | none => none
      | none => none
    | _ => none
  else none

/-- Whether data have a shape, as a `Bool`. -/
def TreeData.shapedTest (d : TreeData) (points : ℕ) (counts : List ℕ) (rounds tail : ℕ) : Bool :=
  d.point.length == points && d.layers.map (·.rounds.length) == counts
    && d.rounds.length == rounds && d.tail.length == tail

/-- `shapedTest` decides `Shaped`. -/
theorem TreeData.shapedTest_iff (d : TreeData) (points : ℕ) (counts : List ℕ) (rounds tail : ℕ) :
    d.shapedTest points counts rounds tail = true ↔ d.Shaped points counts rounds tail := by
  simp only [TreeData.shapedTest, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩

/-- **The data of a shape that a history spells**: the candidate that its end gives, if it has
the shape and gives the history back. -/
def treeData? (points : ℕ) (counts : List ℕ) (rounds tail : ℕ) (h : List Transcript.Entry) :
    Option TreeData :=
  (treeCandidate points counts rounds tail h).filter fun d =>
    d.shapedTest points counts rounds tail && d.history == h

/-- The end of the history of data of a shape spells them. -/
theorem treeCandidate_history {d : TreeData} {points : ℕ} {counts : List ℕ} {rounds tail : ℕ}
    (hd : d.Shaped points counts rounds tail) :
    treeCandidate points counts rounds tail d.history = some d := by
  obtain ⟨pre, pointNonce, point, layers, rs, tl, nonce⟩ := d
  obtain ⟨hpoint, hlayers, hrounds, htail⟩ := hd
  dsimp only at hpoint hlayers hrounds htail
  subst hpoint hlayers hrounds htail
  have hsplit : (TreeData.history ⟨pre, pointNonce, point, layers, rs, tl, nonce⟩)
      = pre ++ (.absorbed pointNonce :: (point.map .sampled ++ (layers.flatMap RawLayer.entries
        ++ (rs.flatMap RawRound.entries ++ (tl ++ [.absorbed nonce]))))) := by
    simp [TreeData.history]
  have hlen : (TreeData.history ⟨pre, pointNonce, point, layers, rs, tl, nonce⟩).length
      = pre.length + treeLength point.length (layers.map (·.rounds.length)) rs.length
        tl.length := by
    rw [hsplit]
    simp only [List.length_append, List.length_cons, List.length_map, length_flatMap_rounds,
      length_flatMap_layers_eq, List.length_nil, treeLength]
    omega
  have hsub : (TreeData.history ⟨pre, pointNonce, point, layers, rs, tl, nonce⟩).length
      - treeLength point.length (layers.map (·.rounds.length)) rs.length tl.length
      = pre.length := by omega
  unfold treeCandidate
  have hle : treeLength point.length (layers.map (·.rounds.length)) rs.length tl.length
      ≤ (TreeData.history ⟨pre, pointNonce, point, layers, rs, tl, nonce⟩).length := by omega
  simp only [hle, ↓reduceIte]
  rw [hsub, hsplit, List.drop_left, List.take_left]
  dsimp only
  rw [takeSampled_map]
  dsimp only
  rw [parseLayers_entries]
  dsimp only
  rw [parseRounds_entries]
  dsimp only
  rw [List.drop_left, List.take_left]

/-- **The data of a shape that a history spells are the data of that shape that give it.** -/
theorem treeData?_eq_some_iff {points : ℕ} {counts : List ℕ} {rounds tail : ℕ}
    {h : List Transcript.Entry} {d : TreeData} :
    treeData? points counts rounds tail h = some d
      ↔ d.Shaped points counts rounds tail ∧ d.history = h := by
  unfold treeData?
  rw [Option.filter_eq_some_iff]
  constructor
  · rintro ⟨-, hcheck⟩
    rw [Bool.and_eq_true, TreeData.shapedTest_iff, beq_iff_eq] at hcheck
    exact hcheck
  · rintro ⟨hd, rfl⟩
    refine ⟨treeCandidate_history hd, ?_⟩
    rw [Bool.and_eq_true, TreeData.shapedTest_iff, beq_iff_eq]
    exact ⟨hd, rfl⟩

/-! ## The test of a set by the data of a state -/

/-- **The test of a set by the data of a state**: read the data of the shape from the state's
history, and test the property `extra` and the set at them. -/
def dataSetTest (points : ℕ) (counts : List ℕ) (rounds tail : ℕ) (extra : TreeData → Bool)
    (test : TreeData → F128 → Bool) (s : Transcript) (c : F128) : Bool :=
  match treeData? points counts rounds tail s.history with
  | some d => extra d && test d c
  | none => false

/-- **`dataSetTest` decides `dataSet`**, for a shape that is a `Shaped` and a property that
`extra` decides, and a set that `test` decides. -/
theorem dataSetTest_iff {points : ℕ} {counts : List ℕ} {rounds tail : ℕ}
    {extra : TreeData → Bool} {test : TreeData → F128 → Bool} {shape : TreeData → Prop}
    {S : TreeData → Set F128}
    (hshape : ∀ d, shape d ↔ d.Shaped points counts rounds tail ∧ extra d = true)
    (htest : ∀ d c, test d c = true ↔ c ∈ S d) (s : Transcript) (c : F128) :
    dataSetTest points counts rounds tail extra test s c = true ↔ c ∈ dataSet shape S s := by
  unfold dataSetTest dataSet
  show _ ↔ ∃ d : TreeData, (shape d ∧ d.history = s.history) ∧ c ∈ S d
  cases hd : treeData? points counts rounds tail s.history with
  | none =>
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro d hboth _
    have := treeData?_eq_some_iff.mpr ⟨((hshape d).mp hboth.1).1, hboth.2⟩
    rw [hd] at this
    exact absurd this (by simp)
  | some d =>
    obtain ⟨hshaped, hhistory⟩ := treeData?_eq_some_iff.mp hd
    rw [Bool.and_eq_true, htest]
    constructor
    · rintro ⟨hextra, hc⟩
      exact ⟨d, ⟨(hshape d).mpr ⟨hshaped, hextra⟩, hhistory⟩, hc⟩
    · rintro ⟨d', ⟨hshape', hhistory'⟩, hc⟩
      obtain ⟨hshaped', hextra'⟩ := (hshape d').mp hshape'
      have hsame := TreeData.eq_of_history hshaped' hshaped (hhistory'.trans hhistory.symm)
      subst hsame
      exact ⟨hextra', hc⟩

/-- Whether the data start the product tree where the layout has it, as a `Bool`. -/
def TreeData.placedTest (d : TreeData) (compact : Bool) (layout : BitzLayout) : Bool :=
  (absorbedOf (d.pre.drop (headerLength compact))).length == layout.folds + 9

/-- `placedTest` decides `Placed`. -/
theorem TreeData.placedTest_iff (d : TreeData) (compact : Bool) (layout : BitzLayout) :
    d.placedTest compact layout = true ↔ d.Placed compact layout := by
  rw [TreeData.placedTest, beq_iff_eq]
  rfl

end PQZcash.Hinoki.Composition.BitzTie
